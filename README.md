# Differential flatness of four-input aerial rigid bodies

## Manuscripts

- [main PDF](manuscript/main.pdf) and [TeX source](manuscript/main.tex)
- [supplementary PDF](manuscript/supplementary.pdf) and [TeX source](manuscript/supplementary.tex)

## Reproduction

Run `python build.py` with pdfLaTeX and BibTeX. Install `reproduction/requirements.txt` for the rotor calculations. From `reproduction/`, run `python figures/draw_fixed_allocations.py --output reproduced/figures`, `python verification/check_orders.py`, `python verification/check_rotors.py`, and `python verification/reproduce_plots.py reproduced`. From `formal/`, run `lake exe cache get` and `lake build`. The Lean source follows the same theorem statements in the preceding manuscript layout.

[License scope](LICENSE-SCOPE.md)
