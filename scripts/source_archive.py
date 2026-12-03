#!/usr/bin/env python3
"""Archive one committed Git tree as a deterministic, source-only tar.gz."""
import argparse
import gzip
import hashlib
import io
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile


ROOT = Path(__file__).resolve().parents[1]
PREFIX = 'hol2pan-0.1.0-rc.1'


def git(*args):
    return subprocess.check_output(['git', '-C', str(ROOT), *args])


def archive(output):
    commit = git('rev-parse', '--verify', 'HEAD^{commit}').decode().strip()
    entries = git('ls-tree', '-rz', commit).split(b'\0')
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=output.parent, delete=False) as raw:
        temp = Path(raw.name)
    try:
        with temp.open('wb') as raw, gzip.GzipFile(filename='', mode='wb', fileobj=raw,
                                                   mtime=0) as compressed:
            with tarfile.open(fileobj=compressed, mode='w|', format=tarfile.USTAR_FORMAT) as tar:
                for entry in filter(None, entries):
                    meta, path = entry.split(b'\t', 1)
                    mode, kind, oid = meta.split()
                    if kind != b'blob' or mode not in (b'100644', b'100755'):
                        raise ValueError(f'Unsupported entry {path!r}')
                    data = git('cat-file', 'blob', oid.decode())
                    info = tarfile.TarInfo(f'{PREFIX}/{path.decode("utf-8")}')
                    info.size = len(data)
                    info.mode = 0o755 if mode == b'100755' else 0o644
                    tar.addfile(info, io.BytesIO(data))
        os.replace(temp, output)
    finally:
        temp.unlink(missing_ok=True)
    print(f'{commit}  source commit')
    print(f'{hashlib.sha256(output.read_bytes()).hexdigest()}  {output}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=ROOT / 'build' / (PREFIX + '.tar.gz'))
    archive(parser.parse_args().out)
