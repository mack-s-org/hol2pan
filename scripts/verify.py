#!/usr/bin/env python3
"""Rebuild each project theory from source and print the flagship certificate."""

import argparse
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
    ('tests', 'releaseAuditTheory.uo', ('releaseAuditScript.sml',)),
)
BACKEND = ('examples/backend', 'releaseBackendTheory.uo', ('releaseBackendScript.sml',))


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
        (scratch / 'scripts').mkdir()
        shutil.copyfile(ROOT / 'scripts/pancake.holmake', scratch / 'scripts/pancake.holmake')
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
        targets = STAGES + (BACKEND,) if backend else STAGES
        for directory, target, sources in targets:
            work = scratch / directory
            work.mkdir()
            shutil.copyfile(ROOT / directory / 'Holmakefile', work / 'Holmakefile')
            for source in sources:
                shutil.copyfile(ROOT / directory / source, work / source)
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
        report = output.read_text()
        if not report.strip():
            raise ValueError('Example replay produced an empty demonstration.')
        # Publish only outputs from a successful run. Use unique temp names on
        # the same filesystem so concurrent source replays cannot truncate them.
        results = [('demo.txt', report), ('timings.csv', timings.read_text()), ('ancestry.txt', ancestry.read_text()),
                   ('packet-header.txt', packet.read_text()), ('replay.json', json.dumps(stages, indent=2) + '\n')]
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
