"""Lightweight source, dependency and statement contract checks."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import tomllib
from lean_lex import spans, token_hash, tokens, self_test

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def load(name):
    return json.loads((ROOT / name).read_text())


def validate():
    if not __debug__:
        raise SystemExit('Use Python without optimization.')
    self_test()
    expected = {}
    for line in (ROOT / 'verification/files.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = ROOT / name
        assert path.resolve().is_relative_to(ROOT) and not path.is_symlink(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        expected[name] = digest
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
              if p.is_file() and not any(x in {'.git', '.lake', '__pycache__'}
                                       for x in p.relative_to(ROOT).parts)}
    assert actual == set(expected) | {'verification/files.sha256'}, actual ^ set(expected)
    assert not (ROOT / '.github').exists()
    ledger = load('verification/statements.json')['statements']
    assert len(ledger) == 34 and len({s['declaration'] for s in ledger}) == 34
    for item in ledger:
        challenge = (ROOT / item['context_module']).read_text()
        local = item['declaration'].rsplit('.', 1)[1]
        start = re.search(r'(?m)^theorem ' + re.escape(local) + r'\b', challenge).start()
        finish = challenge.index(':= by', start)
        signature = challenge[start:finish].rstrip()
        assert token_hash(signature) == item['signature_token_sha256'], local
        solution = (ROOT / item['context_module'].replace('Challenge.lean', 'Solution.lean')).read_text()
        begin = re.search(r'(?m)^theorem ' + re.escape(local) + r'\b', solution).start()
        assert tokens(signature) == tokens(solution[begin:])[:len(tokens(signature))], local
    holes = []
    sources = load('verification/lean-sources.json')
    for rel, info in sources.items():
        text = (ROOT / rel).read_text()
        assert token_hash(text) == info['executable_token_sha256'], rel
        for kind, value in spans(text):
            if kind == 'identifier' and value in {'sorry', 'admit', 'sorryAx', 'axiom'}:
                holes.append((rel, value))
    assert len(holes) == 34 and all(p.endswith('/Challenge.lean') and t == 'sorry' for p, t in holes), holes
    root_lock = load('lake-manifest.json')
    public = {p['name']: p['rev'] for p in root_lock['packages'] if p['type'] == 'git'}
    source = load('verification/source.json')
    assert public == {p['name']: p['rev'] for p in source['external_packages']}
    for manifest in [ROOT / 'lake-manifest.json', *ROOT.glob('vendor/*/lake-manifest.json')]:
        lock = json.loads(manifest.read_text())
        for package in lock['packages']:
            if package['type'] == 'git':
                assert package['rev'] == public[package['name']], (manifest, package)
                assert re.fullmatch('[0-9a-f]{40}', package['rev'])
                assert package['url'].split('/')[3] in {'leanprover', 'leanprover-community'}
            else:
                assert package['type'] == 'path'
                target = (manifest.parent / package['dir']).resolve()
                assert target.is_relative_to(ROOT / 'vendor') and target.is_dir(), package
        config = tomllib.loads(manifest.with_name('lakefile.toml').read_text())
        for package in config.get('require', []):
            name = package['name']
            if 'path' in package:
                assert (manifest.parent / package['path']).resolve().is_relative_to(ROOT / 'vendor')
            else:
                assert package['rev'] == public[name], (manifest, package)
    configured = []
    for config in ROOT.glob('comparators/config/*.json'):
        cfg = json.loads(config.read_text())
        assert set(cfg['permitted_axioms']) == ALLOWED
        assert not cfg.get('definition_names', [])
        configured.extend(cfg['theorem_names'])
    assert sorted(configured) == sorted(s['declaration'] for s in ledger)
    for path in ROOT.glob('*.md'):
        for link in re.findall(r'\]\(([^)]+)\)', path.read_text()):
            if '://' not in link:
                assert (path.parent / link.split('#')[0]).exists(), (path.name, link)
    print(f'PASS — {len(expected)} payload hashes, {len(sources)} Lean token contracts, 34 statement contracts.')
    print('PASS — five local companions, exact public pins, documentation links, isolated challenge placeholders.')


def axiom_log(path):
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", Path(path).read_text(), re.S)
    expected = {s['declaration'] for s in load('verification/statements.json')['statements']}
    found = set()
    for name, raw in reports:
        assert {x.strip() for x in raw.split(',') if x.strip()} <= ALLOWED, (name, raw)
        found.add(name)
    assert expected <= found, expected - found
    print('PASS — axiom log covers all 34 targets within the standard whitelist.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--axiom-log')
    args = parser.parse_args()
    if args.axiom_log:
        axiom_log(args.axiom_log)
    else:
        validate()
