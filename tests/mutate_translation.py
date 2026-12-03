#!/usr/bin/env python3
"""Replay a deliberately broken producer. A setup failure never counts as rejection."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
ORIGINAL = 'mk_eq (mk_var (body_name, ``:panLang$prog``), raw_body_tm)'
MUTANT = 'mk_eq (mk_var (body_name, ``:panLang$prog``), ``panLang$Return (panLang$Const 1)``)'
DIAGNOSTIC = 'certificate does not identify the emitted body and source: bump8'


def main():
    with tempfile.TemporaryDirectory(prefix='hol2pan-mutant-') as name:
        work = Path(name)
        for directory in ('scripts', 'theories', 'src', 'examples', 'tests', 'third_party'):
            shutil.copytree(ROOT / directory, work / directory,
                            ignore=shutil.ignore_patterns('.hol', '__pycache__', 'build'))
        producer = work / 'src/hol2panTransLib.sml'
        source = producer.read_text()
        if source.count(ORIGINAL) != 1:
            raise RuntimeError('Mutation site does not match the reviewed producer.')
        producer.write_text(source.replace(ORIGINAL, MUTANT))
        proc = subprocess.run([sys.executable, 'scripts/verify.py'], cwd=work, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode == 0 or DIAGNOSTIC not in proc.stdout:
            print(proc.stdout, file=sys.stderr)
            raise RuntimeError('Expected rejection at the certificate check.')
        print('REJECTED_WRONG_EMITTED_BODY')
        print(DIAGNOSTIC)


if __name__ == '__main__':
    main()
