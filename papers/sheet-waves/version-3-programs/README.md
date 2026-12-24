# Programs and Lean files for version 3 of the second paper

For "Exact gravitational waves in Regge calculus from the finite-element Laplace equation", version 3, sections 3.5 and 3.6 and a part of Lemma 1. The paper goes to [10.5281/zenodo.25554145](https://doi.org/10.5281/zenodo.25554145), which always leads to its newest version. The programs for the rest of the paper are in `../version-2/`.

Made with Claude, Anthropic's AI model, under the author's direction. The same model wrote the proofs, the programs and the Lean files; no one else has checked them. Not peer reviewed.

## Focusing (`focusing/`)

Python 3.9 or later with numpy; a few seconds each.

| In the paper | Command | Stored output |
|---|---|---|
| Proposition 4, one sheet | `python3 focus.py` | `focus.txt` |
| Theorem 5, many sheets | `python3 many.py` | `many.txt` |

What each test would count as a failure is at the head of each program and was written before the run. `many-first-run.txt` is a run that failed: the equations seemed to have a solution with tr Q = 0.3, where the theorem says there is none (its first line, second number). The program mixed up two copies of a corner at the edge of the repeating cell. It was mended.

## Lean (`lean/`)

Lean 4.36.0 with Mathlib v4.36.0: `sh check.sh <folder of a Lake project that has Mathlib built>`.

| File | Step in the proof of Lemma 1 | Main statement | Output |
|---|---|---|---|
| `Wall.lean` | one wall: exactly one transport keeps orientation, null walls included, and it is analytic | `one_wall`, `transport_analytic` | `wall.txt` |
| `ZeroArea.lean` | a null hinge; across zero area; part (d) | `null_unique`, `hinge_analytic`, `null_hinge_counts` | `zero-area.txt` |
| `NoFlip.lean` | part (b) near a null hinge, with the second sign excluded | `beta_analytic` | `no-flip.txt` |

No `sorry`; the axioms are Lean's usual three (propext, Classical.choice, Quot.sound). The files `*control.txt` are the messages Lean gives when one sign in the hypotheses or formulas is changed on purpose: the proofs then stop.

**Not covered:** that two metrics which agree on a wall differ in the form assumed; that the holonomy is the product of the walls' transports (part (a)); that beta is the deficit angle over 16 times the area where the hinge is not null; part (c); any theorem of the paper. That the Lean statements say what the paper means was read by eye only, by the model that wrote them. The paper rests on its written proofs, not on these files.

Text under CC BY 4.0, programs and Lean files under MIT.
