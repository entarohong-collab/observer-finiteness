"""Check the archive, request only the Mathlib cache entries used by the paper, and run Lake."""
from pathlib import Path
import os, re, subprocess, sys

from assemble import TOP, check, digest
from check_package import verify_package


def main(cached):
    home = Path(__file__).resolve().parent
    verify_package(home)
    lines = (home / (TOP + '.lean')).read_text('utf8').splitlines()
    imports = [line[7:] for line in lines if line.startswith('import Mathlib.')]
    check(len(set(imports)) == len(imports) == 24 and
          all(re.fullmatch(r'Mathlib[.][A-Za-z0-9_.]+', s) for s in imports), 'unexpected imports')
    pins = [home / f for f in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json')]
    before = [digest(p) for p in pins]
    env = os.environ.copy()
    for k in ('LEAN_PATH', 'LEAN_SRC_PATH'):
        env.pop(k, None)
    def call(*args):
        subprocess.run(['lake', *args], cwd=home, env=env, check=True)
        check(before == [digest(p) for p in pins], 'Lake modified a pinned input')
    if cached:
        lib = home / '.lake' / 'packages' / 'mathlib' / '.lake' / 'build' / 'lib' / 'lean'
        check(all(lib.joinpath(*m.split('.')).with_suffix('.olean').is_file() for m in imports),
              'Direct imports missing. Run python -B reproduce.py without --cached.')
        print('Using the existing Mathlib cache.', flush=True)
    else:
        print('Requesting the Mathlib cache for', len(imports), 'direct imports and their dependencies.', flush=True)
        call('exe', 'cache', 'get', *imports)
    call('build')
    out = home / '.lake' / 'build' / 'lib' / 'lean'
    for module in (TOP, 'PaperStatements', 'ScopeCheck'):
        file = out / (module + '.olean')
        check(file.is_file() and file.stat().st_size > 0, 'missing ' + file.name)
        print(file.name, digest(file))
    print('Lake build complete. External proof checking is a separate step.')


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['--cached']):
        raise SystemExit('Usage: python -B reproduce.py [--cached]')
    main(bool(sys.argv[1:]))
