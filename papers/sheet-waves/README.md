# Exact gravitational waves in Regge calculus on a lattice with null hyperplanes

Clifford James Heenan. DOI [10.5281/zenodo.25554145](https://doi.org/10.5281/zenodo.25554145), always the newest version; version 1 is [10.5281/zenodo.25554146](https://doi.org/10.5281/zenodo.25554146). Not peer reviewed, and not yet read by a person who works in the field.

**This is version 1, kept as it was. Version 3, `version-3/paper.pdf`, is the newest.** Version 1 is wrong on one point: M. van de Meent's wave front of 2011 does solve the Regge equations at finite spacing (version 2, section 4.3).

`paper.pdf` is the paper; `paper-macmillan.pdf` is the same text set as a book of the 1870s. The text's source is `paper-macmillan.tex`, from which `plain.py` makes `paper.tex`. `paper.json` holds the title, author and abstract; `references-checked.md` says how much of each reference was read.

## Running the checks

Python 3.9 or later with numpy and sympy. Run each script from this folder; the output of each run is in `runs/` and `attack/`.

| Script | Checks | Arithmetic |
|---|---|---|
| `blocks.py` | the full Regge equations from the edge lengths; the other scripts use it | floating point |
| `sheets.py rule`, `sheets.py any`, `sheets.py rule 0.4` | Theorem 1: all fifteen equations, strong waves; random functions; the same lengths at kappa = 0.4 | floating point |
| `size.py` | Theorem 3, random shapes | floating point |
| `check_printed.py` | Corollary 5, Table 2, Lemma 6 | exact |
| `check_closure.py` | equation (15) on all fifteen edges, and the sum in Lemma 6 | exact |
| `attack/attack1.py`; `attack/attack2.py F 0.4` (also `0.6`, `1/3`); `attack/attack3.py` | attempts to break single steps, with controls that should fail (`review/sheet-waves-attack.md` at the repository's root) | mixed |

The PDFs are built with `sh build.sh` (Tectonic).

Made with Claude, Anthropic's AI model, under the author's direction; the paper's disclosure section says for what. The same assistant wrote the proofs and the programs.
