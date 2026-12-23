# Null hinges and the vanishing of leading-order graviton birefringence in Regge calculus

Clifford James Heenan. A draft: not peer reviewed, and not yet read by a person who works in the field.

`paper.tex` and `paper.pdf` are the paper; `paper.json` its title, author and abstract; `references-checked.md` says how much of each reference was read.

## Running the checks

Python 3.9 or later, nothing else to install. Each script runs from any folder and uses only `code/`; the output of each run is in `runs/`.

| Script | Checks | Arithmetic |
|---|---|---|
| `check.py` | the printed hinge responses against the lattice Hessian; Proposition 2 and Table 2 on the one wave; the common speed coefficient in twelve directions | exact |
| `thirdorder.py` | the order-3 responses and all fifteen order-2 equations on the wave | exact |
| `real-angles.py` | the quadratic action against the dihedral angles at seven values of kappa | floating point |
| `growth.py` | the growing solutions at shorter wavelengths (about a minute) | floating point |

The PDF is built with `sh build.sh` (Tectonic).

The scripts use plain words: "ruler" is the flat background metric, "bend" the deficit angle, "blocks" the simplices, "walls" the null hyperplanes; `c` in some of them is 4 kappa.

Made with Claude, Anthropic's AI model, under the author's direction; the paper's disclosure section says for what.

`independent/` holds a second program, written without the code of the first, and the output of its runs; it needs Python with mpmath. The same assistant wrote both.
