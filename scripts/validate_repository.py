"""Check the public source inventory and publication boundaries (not Lean proofs)."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {'.tex', '.pdf', '.bib', '.zip', '.gz', '.tar', '.png', '.jpg', '.jpeg',
            '.svg', '.sqlite', '.db', '.olean', '.ilean', '.ir', '.log'}
DIRS = {'CannasHarness', 'extensions', 'source-history', 'data', 'docs', 'scripts', '.github'}
TOP = {'README.md', 'NOTICE.md', 'LICENSE', '.gitignore', '.gitattributes',
       'CannasHarness.lean', 'AuditFiber.lean', 'lean-toolchain', 'lakefile.toml',
       'lake-manifest.json', 'SOURCE-SHA256SUMS'}
SECRET = re.compile(r'-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----|\b(?:gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{30,})\b')

def fail(message):
    raise SystemExit(message)

files = [p for p in ROOT.rglob('*') if p.is_file() and '.git' not in p.relative_to(ROOT).parts
         and '.lake' not in p.relative_to(ROOT).parts and '__pycache__' not in p.relative_to(ROOT).parts]
for p in files:
    rel = p.relative_to(ROOT)
    if p.suffix.lower() in EXCLUDED:
        fail(f'Excluded file type: {rel}')
    if len(rel.parts) == 1 and rel.as_posix() not in TOP or len(rel.parts) > 1 and rel.parts[0] not in DIRS:
        fail(f'Unlisted public path: {rel}')
    text = p.read_text(encoding='utf-8-sig')
    if SECRET.search(text):
        fail(f'Credential-shaped content: {rel}')
    if re.search(r'C:[\\/]Users[\\/]', text, re.I):
        fail(f'Private local path: {rel}')

sources = json.loads((ROOT / 'data/sources.json').read_text(encoding='utf-8'))
hashes = set()
modules = {}
for x in sources:
    p = ROOT / x['path']
    if not p.is_relative_to(ROOT) or not p.is_file():
        fail(f'Missing source: {x["path"]}')
    actual = hashlib.sha256(p.read_bytes()).hexdigest()
    if actual != x['sha256']:
        fail(f'Source hash mismatch: {x["path"]}')
    if actual in hashes:
        fail(f'Duplicate recovered Lean content: {x["path"]}')
    hashes.add(actual)
    if x['kind'] == 'library':
        modules[x['module']] = x['path']

for name, path in modules.items():
    source = (ROOT / path).read_text(encoding='utf-8-sig').replace('\r', '')
    for imported in re.findall(r'^import\s+(CannasHarness[^\s]*)', source, re.M):
        if imported not in modules:
            fail(f'Missing local import: {name} -> {imported}')

relations = json.loads((ROOT / 'data/statement-relations.json').read_text(encoding='utf-8'))
for x in relations:
    if x.get('source_path') and x['module'] not in modules:
        fail(f'Unresolved relation: {x["module"]}')
    if x.get('matches_index_sha256') is False:
        fail(f'Relation hash mismatch: {x.get("key", x.get("item"))}')

def check_fields(value):
    if isinstance(value, dict):
        for k, v in value.items():
            if k.lower() in {'tex', 'text', 'body', 'excerpt', 'transcript', 'original_text', 'proof_text'}:
                fail(f'Original-text field in relation metadata: {k}')
            check_fields(v)
    elif isinstance(value, list):
        for v in value:
            check_fields(v)

check_fields(relations)
summary = json.loads((ROOT / 'data/publication-summary.json').read_text(encoding='utf-8'))
if len(sources) != summary['unique_existing_lean_contents']:
    fail('Inventory total disagrees with publication summary')
if len(modules) != summary['library_modules']:
    fail('Library module total disagrees with publication summary')
print(f'PASS: {len(sources)} unique recovered Lean contents; {len(modules)} library modules; '
      f'{len(relations)} relation records; public file boundary and hashes checked.')
print('This check does not run Lean or establish whole-book proof completion.')
