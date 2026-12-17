"""Run a local Python computation with isolated interpreter settings."""

from pathlib import Path
import runpy
import sys


def python_command(script, *arguments):
    """Build an isolated command for a Python computation and its sibling imports."""
    launcher = Path(__file__).resolve()
    return [sys.executable, '-I', '-B', str(launcher), str(script), *arguments]


if __name__ == '__main__':
    script = Path(sys.argv[1]).resolve()
    sys.argv = sys.argv[1:]
    sys.path.insert(0, str(script.parent))
    runpy.run_path(str(script), run_name='__main__')
