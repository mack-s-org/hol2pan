#!/usr/bin/env python3
"""Measure a fresh proof replay. Refuse to reuse a previous result directory."""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import runpy
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parents[1]


def source_digests():
    # Record the files the selected runner can actually compile.
    stages = runpy.run_path(str(ROOT / 'scripts/verify.py'))['STAGES']
    inputs = {}
    for directory, _, filenames in stages:
        for filename in (*filenames, 'Holmakefile'):
            path = ROOT / directory / filename
            inputs[str(path.relative_to(ROOT))] = hashlib.sha256(path.read_bytes()).hexdigest()
    for filename in ('scripts/verify.py', 'scripts/pancake.holmake', 'third_party/upstream.lock'):
        inputs[filename] = hashlib.sha256((ROOT / filename).read_bytes()).hexdigest()
    return inputs


def measure(outdir):
    outdir = outdir.resolve()
    outdir.mkdir(parents=True, exist_ok=False)
    inputs = source_digests()
    started = time.monotonic()
    with (outdir / 'replay.log').open('w') as log:
        proc = subprocess.run([sys.executable, 'scripts/verify.py', '--output-dir', str(outdir)],
                              cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
    metadata = {'system': platform.system(), 'arch': platform.machine(),
                'python': platform.python_version(), 'elapsed_seconds': time.monotonic() - started,
                'exit_code': proc.returncode, 'source_sha256': inputs}
    (outdir / 'run.json').write_text(json.dumps(metadata, indent=2) + '\n')
    if proc.returncode:
        sys.exit(proc.returncode)
    if inputs != source_digests():
        sys.exit('Source files changed during the measurement.')
    print(outdir)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('outdir', type=Path)
    measure(parser.parse_args().outdir)
