# Attack on the three pieces

2026-12-23. By the session that wrote them, so it shares their blind spots: every line points at a run or a written argument. Theorem 7 and Lemma 6 are numbered as in version 1. Files: `null-hinge-lemma.md` (1), `sheet-theorem.md` (2), `theorem7-inputs.md` (3); outputs in `runs/`.

## Targets and reasons

1. **Lemma.** The Regge equations are analytic through null hinges. Reason: the holonomy is analytic, and it fixes eps/|A|, which is all the equations use.
2. **Theorem.** On sheets whose tetrahedra all have a null edge, Regge's equations are the finite-element Laplace equation. Reason: only hinges containing a null edge bend, and such a hinge enters one equation.
3. **Inputs of Theorem 7.** The splitting is [chit psit]^4 F(chi), F a constant times one form with simple zeros. Reason: displacements and the tetrahedral group leave nothing else.

## Survived

| Check | What it showed | Output |
|---|---|---|
| (1) two routes to beta, both sides of 1/3 | agree to 1e-25; same limit, reached at the rate t | `n-beta-*` |
| (1) effect removed: null hinges left out | equation off by 0.108, from both sides | `n-beta-*` |
| (1) condition H3 removed | transport diverges as 1/d, as derived | `check-small` |
| (2) seven irregular nets, exact fractions, steps up to 178 | 47 to 81 other equations exactly 0; null edge exactly 1/2 of the cotangent sum | `s1-*`, `s4` |
| (2) angle 177.7 degrees, weight -23.75 | same | `s4` |
| (2) corners moved from sheet to sheet | same, with each sheet's own weights | `s2-D-*` |
| (2) wrong rule put in (plain mean; neighbour sheet's weights) | null edges not zero | `s1-*`, `s2-D-*`, `s4` |
| (2) hypothesis S2 removed | fails, by the predicted amount, ratio 0.500000000000 | `s3` |
| (2) hypothesis "phi constant along null lines" removed | 10 to 16 other equations fail | `s1-*` |
| (3) degrees 8, 4, 4 and the form, at 5/16 and 13/36 | exact polynomial identity | `t7-P3-5_16`, `t7-P3-13_36` |
| (3) splitting at 1/3 | exactly the zero polynomial; its two halves have 177 terms each | `t7-P3-1_3` |
| (3) kernel, evenness, Einstein form | exact | `t7-P012` |

## Failed (statements of mine that were wrong; each corrected once, first run kept)

- (1) "One simplex's angle diverges at a null hinge": it is the angle over the area that diverges.
- (2) "Moving a corner of one sheet breaks the other equations": it does not. The theorem became stronger.
- (2) "The constant is 1/2 whatever the heights": it is 1/(2 x spacing).
- (2) "The obtuse nets reach nearly 180 degrees": they reached 149. A new net reaches 177.7.
- (3) Controls of Lemma 6 that could not fail: replaced.
- (3) "The rank of Phi_0 drops without the null hinges": it does not; the matrix stops being symmetric.

## Untested

- (2) Two or more tetrahedra without a null edge that share edges. Plane triangulations that differ in their connections from sheet to sheet (covered by the proof, not run).
- (3) The perturbation argument (section C) is a written argument; no program solved the dispersion relation when this was written; `../growth/two-speeds.txt` does since. C(kappa) for all kappa is computed at four values, not proved.
- A second session of the same model has read the proofs since; no person has. Nothing here is in Lean.

## Void

- The first P4 controls (`first-t7-P4`), and the count of terms in the first P3 run (`second-t7-P3`): they measured nothing.

## Labels

Against the criteria in the scripts' headers, as corrected: (1) pass. (2) pass, with S1 to S3 as hypotheses. (3) pass for D, E and the zero at 1/3; C is argued only.
