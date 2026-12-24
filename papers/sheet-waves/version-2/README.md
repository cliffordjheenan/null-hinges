# Version 2: Exact gravitational waves in Regge calculus from the finite-element Laplace equation

Clifford James Heenan. DOI [10.5281/zenodo.25584375](https://doi.org/10.5281/zenodo.25584375); for all versions, [10.5281/zenodo.25554145](https://doi.org/10.5281/zenodo.25554145). `paper.pdf` is the paper, `paper.tex` its source (`tectonic -X compile paper.tex`). `paper-macmillan.pdf` is the same text set as a book of the 1870s: `python3 macmillan.py`, then `tectonic -X compile paper-macmillan.tex -Z search-path=..`. Version 1 is in the folder above. Version 2 corrects it on van de Meent's front, which does solve the Regge equations at finite spacing (section 4.3). Not peer reviewed, and not yet read by a person who works in the field.

**This is version 2, kept as it was. Version 3, `../version-3/paper.pdf`, replaces it.** The programs here are those of version 3 too, apart from its sections 3.5 and 3.6.

Made with Claude, Anthropic's AI model, under the author's direction; the paper's Acknowledgements say for what. The same model wrote the proofs and the programs.

## Running the programs

Python 3.9 or later with numpy, scipy, sympy and mpmath. Run each program from its own folder; the slowest took two and a half minutes with nine others running. `../blocks.py` and `../../null-hinges/code/shake-stable.py` are needed. Each program's header says what it tests and what would count against it, where that was written before the run.

| In the paper | Folder | Commands | Stored output |
|---|---|---|---|
| Lemma 1 | `math/` | `test-null-hinge.py beta 2` (also 3, 4, 6); `test-null-hinge.py action null` (also cross, long) | `runs/n-beta-*`, `runs/n-act-*` |
| Theorem 2, section 3.3 | `math/` | `test-sheets.py five 1` (also eight 1, obtuse 1, obtuse 2, six 2); `test-sheets-2.py D five 2` (also D obtuse 3, D six 1, K x 1); `test-sheets-3.py`; `test-sheets-4.py`; `check-small.py` | `runs/s1-*`, `s2-*`, `s3`, `s4`, `check-small` |
| Theorem 3, exact | `dimensions/` | `test-n.py 3 2 1`; `4 6 1`; `5 7 1`; `5 9 2`; `5 10 3`; `6 7 1 short`; with `fold` added, the count of folded simplices (`4 7 1 fold` for the second net in dimension 4) | `runs/n*`, `runs/fold-*` |
| Theorem 3 without Lemma 1 | `dimensions/` | `test-n-angles.py 5 9 2` (also `4 6 1`, `5 7 1 random`, `5 10 3 random`, `6 7 1 random`) | `runs/angles-*` |
| Section 4.3 | here | `van-de-meent-grid.py` | `van-de-meent-grid.txt` |
| Section 5, exact | `math/` | `test-theorem7.py P012`; `P3 1/3` (also 5/16, 13/36); `P4`; `F` | `runs/t7-*` |
| Section 5, the speeds measured | `growth/` | `split.py 5/4 13/9 4/3` (the argument is 4 kappa) | `two-speeds.txt` |
| Section 7, growth | `growth/` | `far.py axis pair face generic random0 random1 random2 random3`; `growth-scalar-against-gravity.py` | `gravity-pair.txt`, `growth-scalar-against-gravity.txt`; also `../../null-hinges/runs/growth.txt`, `shake-stable.txt` |
| Section 7, moved vertices | `growth/` | `expC.py zone 0.2625 1` (also `0.2625 2`, `0.275 1`, `0.33333333333 1`); `expC.py box 1` (and 2); `expD.py cross 1` (and 2); `expD.py time 0.2625 1` (also `0.2625 2`, `0.275 1`) | `nudge.txt`, `nudge-time.txt` |

`regge.py`, `regge_n.py`, `common.py`, `nudge.py` and `clean.py` are used by the others. Outputs named `first-*` and `second-*` are runs made before a criterion or a program was corrected; they are kept as they were. The programs that use `shake-stable.py` print two more lines at the top than the stored outputs have.

The proofs in full: `math/null-hinge-lemma.md`, `math/sheet-theorem.md`, `math/theorem7-inputs.md`, `dimensions/sheet-theorem-n.md`; attempts to break the first three, `math/attack.md`.

Text under CC BY 4.0, programs under MIT.
