"""Regression controls for packaging a tag from an extracted source tree."""
from pathlib import Path
import shutil
import subprocess
import sys
import runpy
import tarfile
import tempfile


def git(root, *args):
    return subprocess.run(['git', '-C', str(root), '-c', 'user.name=Test',
                           '-c', 'user.email=test@example.invalid', '-c', 'commit.gpgsign=false',
                           '-c', 'tag.gpgsign=false', *args], check=True, capture_output=True)


with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    git(root, 'init', '-q')
    git(root, 'commit', '--allow-empty', '-qm', 'empty parent')
    tag = 'v0.1.0-rc.2'
    git(root, 'tag', tag)
    unpacked = root / 'unpacked'
    script = unpacked / 'scripts/source_archive.py'
    script.parent.mkdir(parents=True)
    shutil.copyfile(Path(__file__).resolve().parents[1] / 'scripts/source_archive.py', script)
    archive = root / 'release.tar.gz'

    def rejects(reason):
        run = subprocess.run([sys.executable, str(script), '--tag', tag, '--out', str(archive)],
                             capture_output=True, text=True)
        assert run.returncode != 0 and reason in run.stderr, run
        assert not archive.exists()

    rejects('HOL2Pan Git checkout')
    git(unpacked, 'init', '-q')
    git(unpacked, 'add', 'scripts')
    git(unpacked, 'commit', '-qm', 'partial checkout')
    rejects('refs/tags/')
    git(unpacked, 'tag', tag)
    rejects('missing')
    # Tag a complete release fixture and advance HEAD. Only the tag is packaged.
    tag = 'v1.0.0-rc.1'
    packager = runpy.run_path(str(script))
    for name in sorted(packager['REQUIRED'] - {'scripts/source_archive.py'}):
        member = unpacked / name
        member.parent.mkdir(parents=True, exist_ok=True)
        member.write_text('fixture')
    (unpacked / 'CITATION.cff').write_text('version: "1.0.0-rc.1"\n')
    git(unpacked, 'add', '.')
    git(unpacked, 'commit', '-qm', 'complete fixture')
    git(unpacked, 'tag', tag)
    (unpacked / 'extra').write_text('later commit')
    git(unpacked, 'add', 'extra')
    git(unpacked, 'commit', '-qm', 'advance HEAD')
    packager['archive'](tag, archive)
    prefix = 'hol2pan-1.0.0-rc.1'
    with tarfile.open(archive) as tar:
        assert set(tar.getnames()) == {prefix + '/' + name for name in packager['REQUIRED']}
    with tarfile.open(archive, 'w:gz'):
        pass
    _, files = packager['release_tree'](tag)
    try:
        packager['verify_archive'](archive, prefix, files)
    except ValueError as err:
        assert 'missing tagged files' in str(err)
    else:
        raise AssertionError('Accepted empty output')
print('PACKAGING_CONTROLS_OK')
