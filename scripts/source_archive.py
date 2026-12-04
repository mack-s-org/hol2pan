#!/usr/bin/env python3
"""Build a source archive from an explicit local release tag and verify each member."""
import argparse
import gzip
import hashlib
import io
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile


ROOT = Path(__file__).resolve().parents[1]
REQUIRED = {
    'LICENSE', 'NOTICE', 'README.md', 'Makefile', 'Dockerfile', '.dockerignore', 'CITATION.cff',
    '.github/workflows/verify.yml', 'docs/LICENSING.md', 'third_party/upstream.lock',
    'third_party/CakeML-LICENSE', 'third_party/HOL-COPYRIGHT', 'third_party/PolyML-COPYING',
    'scripts/source_archive.py', 'scripts/verify.py', 'scripts/bootstrap.sh', 'scripts/pancake.holmake',
    'theories/Holmakefile', 'theories/hol2panCoreScript.sml', 'theories/hol2panLoopScript.sml',
    'theories/hol2panV2CoreScript.sml', 'theories/hol2panArenaScript.sml', 'src/Holmakefile',
    'src/hol2panCheck.sml', 'src/hol2panTransLib.sml', 'examples/Holmakefile',
    'examples/releaseExamplesScript.sml', 'examples/packetHeaderScript.sml',
    'examples/certificates.txt', 'examples/packet-header.txt', 'examples/backend/Holmakefile',
    'examples/backend/releaseBackendScript.sml', 'examples/backend/finalBackendAuditScript.sml',
    'examples/backend/expected.txt', 'tests/Holmakefile', 'tests/closureAuditLib.sml',
    'tests/releaseAuditScript.sml', 'tests/finalAuditScript.sml', 'tests/mutate_translation.py',
    'tests/test_source_archive.py', 'tests/toolchain_inputs.py',
}


def git(*args):
    return subprocess.check_output(['git', '-C', str(ROOT), *args])


def release_tree(tag):
    if Path(os.fsdecode(git('rev-parse', '--show-toplevel')).strip()).resolve() != ROOT:
        raise ValueError('Run the packager from a HOL2Pan Git checkout.')
    if not re.fullmatch(r'v\d+\.\d+\.\d+(?:-rc\.\d+)?', tag):
        raise ValueError('Expected a release tag such as v0.1.0-rc.2.')
    commit = git('rev-parse', '--verify', f'refs/tags/{tag}^{{commit}}').decode().strip()
    files = {}
    for entry in git('ls-tree', '-rz', commit).split(b'\0'):
        if not entry:
            continue
        meta, raw_path = entry.split(b'\t', 1)
        mode, kind, oid = meta.split()
        if kind != b'blob' or mode not in (b'100644', b'100755'):
            raise ValueError(f'Unsupported entry {raw_path!r}')
        files[os.fsdecode(raw_path)] = (int(mode, 8) & 0o777, oid.decode())
    required = REQUIRED
    if tag == 'v0.1.0-rc.1':
        required = REQUIRED - {'tests/closureAuditLib.sml', 'tests/finalAuditScript.sml',
                               'examples/backend/finalBackendAuditScript.sml', 'tests/test_source_archive.py'}
    missing = required.difference(files)
    if missing:
        raise ValueError('Release tree is missing ' + ', '.join(sorted(missing)))
    version = tag[1:]
    citation = git('cat-file', 'blob', files['CITATION.cff'][1]).decode()
    if f'version: "{version}"' not in citation.splitlines():
        raise ValueError('Release tag disagrees with CITATION.cff.')
    return commit, files


def verify_archive(path, prefix, files):
    seen = set()
    with tarfile.open(path, 'r:gz') as archive:
        for member in archive:
            directory, _, name = member.name.partition('/')
            if directory != prefix or name not in files or name in seen or not member.isfile():
                raise ValueError(f'Unexpected archive member: {member.name}')
            mode, oid = files[name]
            if member.mode != mode or archive.extractfile(member).read() != git('cat-file', 'blob', oid):
                raise ValueError(f'Archive differs from Git: {name}')
            seen.add(name)
    if seen != files.keys():
        raise ValueError('Archive is missing tagged files.')


def archive(tag, output=None):
    commit, files = release_tree(tag)
    prefix = 'hol2pan-' + tag[1:]
    output = output or ROOT / 'build' / (prefix + '.tar.gz')
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=output.parent, delete=False) as raw:
        temp = Path(raw.name)
    try:
        with temp.open('wb') as raw, gzip.GzipFile(filename='', mode='wb', fileobj=raw,
                                                   mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode='w|', format=tarfile.USTAR_FORMAT) as tar:
                for name, (mode, oid) in files.items():
                    data = git('cat-file', 'blob', oid)
                    info = tarfile.TarInfo(f'{prefix}/{name}')
                    info.size = len(data)
                    info.mode = mode
                    tar.addfile(info, io.BytesIO(data))
        verify_archive(temp, prefix, files)
        os.replace(temp, output)
    finally:
        temp.unlink(missing_ok=True)
    print(f'{commit}  {tag} ({len(files)} verified files)')
    print(f'{hashlib.sha256(output.read_bytes()).hexdigest()}  {output}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tag', required=True)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    try:
        archive(args.tag, args.out)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f'Packaging failed: {error}\n')
