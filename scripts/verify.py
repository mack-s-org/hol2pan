#!/usr/bin/env python3
"""Rebuild each project theory from source and print the flagship certificate."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
STAGES = (
    ('theories', 'hol2panArenaTheory.uo', ('hol2panCoreScript.sml', 'hol2panLoopScript.sml',
                                         'hol2panV2CoreScript.sml', 'hol2panArenaScript.sml')),
    ('src', 'hol2panTransLib.uo', ('hol2panCheck.sml', 'hol2panTransLib.sml')),
    ('examples', 'packetHeaderTheory.uo', ('releaseExamplesScript.sml', 'packetHeaderScript.sml')),
    ('tests', 'finalAuditTheory.uo', ('releaseAuditScript.sml', 'closureAuditLib.sml', 'finalAuditScript.sml')),
)
BACKEND = ('examples/backend', 'finalBackendAuditTheory.uo', ('releaseBackendScript.sml', 'finalBackendAuditScript.sml'))


def require_checkout(name, pin):
    location = os.environ.get(name)
    if not location:
        raise ValueError(f'Set {name} to the built upstream checkout (see docs/INSTALL.md).')
    directory = Path(location).resolve(strict=True)
    git = ['git', '-C', str(directory)]
    revision = subprocess.check_output(git + ['rev-parse', 'HEAD'], text=True).strip()
    if revision != pin:
        raise ValueError(f'{name} has revision {revision}, expected {pin}.')
    subprocess.run(git + ['diff', '--quiet', 'HEAD', '--'], check=True)
    return directory


def check_audit_roots(ancestry, backend):
    required = {'releaseAudit', 'packetHeader'}
    if backend:
        required.add('releaseBackend')
    missing = required.difference(ancestry.splitlines())
    if missing:
        raise ValueError('Missing audited proof roots: ' + ', '.join(sorted(missing)))


def replay(demo, backend, build):
    pins = dict(line.split('=', 1) for line in (ROOT / 'third_party/upstream.lock')
                .read_text().splitlines() if line and not line.startswith('#'))
    hol = require_checkout('HOLDIR', pins['HOL4_REV'])
    cake = require_checkout('CAKEMLDIR', pins['CAKEML_REV'])
    timeout = shutil.which('gtimeout') or shutil.which('timeout')
    if not timeout:
        raise ValueError('Install GNU coreutils for timeout or gtimeout.')
    build.mkdir(parents=True, exist_ok=True)
    # Only source files enter this directory. In particular no project theorem,
    # .uo file, heap or dependency file survives between replays.
    with tempfile.TemporaryDirectory(prefix='hol2pan-replay-') as tmp:
        scratch = Path(tmp)
        targets = STAGES + (BACKEND,) if backend else STAGES
        paths = [Path('scripts/pancake.holmake')]
        for directory, _, sources in targets:
            paths.extend(Path(directory) / name for name in ('Holmakefile', *sources))
        snapshot = {path: (ROOT / path).read_bytes() for path in paths}
        hashes = []
        for path, data in snapshot.items():
            if data != (ROOT / path).read_bytes():
                raise ValueError(f'Source changed while taking snapshot: {path}')
            dest = scratch / path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            hashes.append(f'{hashlib.sha256(data).hexdigest()}  {path.as_posix()}')
        output = scratch / 'demo.txt'
        timings = scratch / 'timings.csv'
        packet = scratch / 'packet-header.txt'
        backend_output = scratch / 'backend.txt'
        ancestry = scratch / 'ancestry.txt'
        env = dict(os.environ, HOLDIR=str(hol), CAKEMLDIR=str(cake),
                   HOL2PAN_DEMO_OUT=str(output), HOL2PAN_TIMINGS_OUT=str(timings),
                   HOL2PAN_BACKEND_OUT=str(backend_output), HOL2PAN_ANCESTRY_OUT=str(ancestry),
                   HOL2PAN_PACKET_OUT=str(packet))
        env['PATH'] = str(hol / 'bin') + os.pathsep + env['PATH']
        stages = []
        for directory, target, _ in targets:
            work = scratch / directory
            # The first target replays four complete theories in sequence.
            seconds = '3600' if directory == 'theories' else '900'
            cmd = [timeout, seconds, str(hol / 'bin/Holmake'), '--qof', '-j', '1',
                   '--no_prereqs', '--no_preexecs', '--no-cache', target]
            print(f'Replaying {directory}/{target}', flush=True)
            start = time.monotonic()
            subprocess.run(cmd, cwd=work, env=env, check=True)
            stages.append({'stage': directory, 'target': target, 'elapsed_seconds': time.monotonic() - start})
            if not (work / '.hol' / 'objs' / target).is_file():
                raise ValueError(f'Holmake exited without building {target}')
        check_audit_roots(ancestry.read_text(), backend)
        report = output.read_text()
        if not report.strip():
            raise ValueError('Example replay produced an empty demonstration.')
        # Publish only outputs from a successful run. Use unique temp names on
        # the same filesystem so concurrent source replays cannot truncate them.
        results = [('demo.txt', report), ('timings.csv', timings.read_text()),
                   ('ancestry.txt', ancestry.read_text()), ('packet-header.txt', packet.read_text()),
                   ('inputs.sha256', '\n'.join(hashes) + '\n'),
                   ('replay.json', json.dumps(stages, indent=2) + '\n')]
        if backend:
            results.append(('backend.txt', backend_output.read_text()))
        for name, result in results:
            with tempfile.NamedTemporaryFile(mode='w', dir=build, delete=False) as handle:
                handle.write(result)
            os.replace(handle.name, build / name)
        if demo:
            print(report)
        if backend:
            print(backend_output.read_text())
        print('HOL2PAN_REPLAY_OK')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--demo', action='store_true', help='print the generated example output')
    parser.add_argument('--backend', action='store_true', help='also replay the Pancake-to-wordLang example')
    parser.add_argument('--output-dir', type=Path, default=ROOT / 'build',
                        help='directory for successful proof and timing outputs')
    args = parser.parse_args()
    try:
        replay(args.demo, args.backend, args.output_dir)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f'Replay failed: {error}')
