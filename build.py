#!/usr/bin/env python3
"""Build both manuscripts, including their reciprocal equation references."""
from pathlib import Path
import re
import shutil
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    manuscript = root / "manuscript"
    for command in ("pdflatex", "bibtex"):
        if shutil.which(command) is None:
            raise SystemExit(f"{command} is required; install a TeX distribution and add it to PATH.")

    latex = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
             "-file-line-error", "-no-shell-escape"]
    # The first passes establish the two .aux files. Later passes resolve xr
    # references in both directions and stabilize the final main manuscript.
    steps = [latex + ["main.tex"], ["bibtex", "main"],
             latex + ["main.tex"], latex + ["supplementary.tex"],
             latex + ["main.tex"], latex + ["supplementary.tex"],
             latex + ["main.tex"]]
    logs = root / "build_logs"
    logs.mkdir(exist_ok=True)
    for index, command in enumerate(steps, 1):
        log = logs / f"{index:02d}_{Path(command[0]).name}_{Path(command[-1]).stem}.txt"
        print(f"[{index}/{len(steps)}] {' '.join(command)}", flush=True)
        result = subprocess.run(command, cwd=manuscript, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, errors="replace")
        log.write_text(result.stdout, encoding="utf-8")
        if result.returncode:
            print(result.stdout[-10000:], file=sys.stderr)
            raise SystemExit(f"Build failed; see {log}")

    failures = []
    for name in ("main", "supplementary"):
        text = (manuscript / f"{name}.log").read_text(encoding="utf-8", errors="replace")
        patterns = [r"There were undefined references", r"Citation .+ undefined",
                    r"Reference .+ undefined", r"multiply defined", r"Overfull \\[hv]box"]
        for pattern in patterns:
            if re.search(pattern, text):
                failures.append(f"{name}: {pattern}")
        print(f"Created {manuscript / (name + '.pdf')}", flush=True)
    if failures:
        raise SystemExit("Please inspect the final LaTeX logs:\n" + "\n".join(failures))
    print("Both PDFs built with resolved references and no overfull boxes.")


if __name__ == "__main__":
    main()
