#!/usr/bin/env python3
"""Exercise the two Git provenance checks without a prover installation."""

import os
from pathlib import Path
import runpy
import subprocess
import tempfile
from unittest.mock import patch


driver = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'scripts/verify.py'))
require_checkout = driver['require_checkout']
core_roots = 'packetHeader\nreleaseAudit\n'
driver['check_audit_roots'](core_roots, False)
try:
    driver['check_audit_roots'](core_roots, True)
except ValueError as error:
    assert 'releaseBackend' in str(error)
else:
    raise AssertionError('Accepted a backend audit missing its final root')

with tempfile.TemporaryDirectory() as tmp:
    repo = Path(tmp).resolve()
    git = ['git', '-C', str(repo), '-c', 'user.name=Test', '-c', 'user.email=test@example.invalid',
           '-c', 'commit.gpgsign=false']
    subprocess.run(git + ['init', '-q'], check=True)
    source = repo / 'theory.sml'
    source.write_text('reviewed\n')
    subprocess.run(git + ['add', 'theory.sml'], check=True)
    subprocess.run(git + ['commit', '-qm', 'reference'], check=True)
    rev = subprocess.check_output(git + ['rev-parse', 'HEAD'], text=True).strip()
    with patch.dict(os.environ, {'HOLDIR': str(repo)}):
        assert require_checkout('HOLDIR', rev) == repo
        try:
            require_checkout('HOLDIR', '0' * len(rev))
        except ValueError:
            pass
        else:
            raise AssertionError('Accepted the wrong upstream revision')
        source.write_text('modified\n')
        try:
            require_checkout('HOLDIR', rev)
        except subprocess.CalledProcessError as e:
            if e.returncode != 1:
                raise
        else:
            raise AssertionError('Accepted modified tracked source at the pinned revision')
print('TOOLCHAIN_INPUT_CONTROLS_OK')
