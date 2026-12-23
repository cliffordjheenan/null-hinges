# Attack on "Null hinges and the vanishing of leading-order graviton birefringence in Regge calculus", 2026-12-22

The attacker is the same assistant that wrote the paper; this is not an independent review.

## 1. Target
Claim (Theorem 3): on the background kappa = 1/3, with the quadratic Regge action taken as a limit, both polarizations have the same speed at relative order (k lambda)^2 in every direction.
Reason given: Lemma 1 makes the limit exist; symmetry reduces the splitting to one number (section 4); the number is zero on one wave (section 5). The paper gives no reason for that zero.

## 2-4. Predictions, written before the run of papers/null-hinges/independent/null-hinges-attack.py
The program shares no code with the paper. It builds each hinge's loop of simplices, takes the bend from the holonomy, and finds the two frequencies as roots of the full determinant, not from the long-wave expansion.
- P1. The Hessian is Hermitian at every kappa tried, 0.30, 1/3, 0.36, 0.6. FAILS IF not: a wrong sign or weight on a class of hinges.
- P2. At 1/3 the difference of the two speeds over |q|^2 falls by about 4 when |q| is halved. FAILS IF it settles at a value that is not zero.
- P3. Effect removed: at 0.30, 0.36, 0.6 it settles at values that are not zero, in ratio to s = kappa(3kappa-1)(5kappa-1)/(6(2kappa-1)), one constant per direction. FAILS IF zero there too: the program would measure nothing.
- P4. At 1/3 the common coefficient agrees with equation (19) in random directions, which the paper's twelve were not. FAILS IF it differs by more than order |q|^2.
- P5. With class B left out at 1/3 (a null hinge contributing nothing), the Hessian is no longer Hermitian. FAILS IF still Hermitian: class B would not matter, against section 3.

Added after the first run, before the second:
- P6. Proposition 2 on true solutions of the full equations at 1/3: the bends of class C over those of class A fall by about 4 when |q| is halved. At 0.36 they do not fall. FAILS IF they do not fall at 1/3, or fall at 0.36 too.
- P7. At kappa = 0.6 the ratios to s, which still moved between |q| = 0.08 and 0.04, reach those of 0.30 and 0.36 at |q| = 0.01.
- P8. Equation (19) matched with the axis reversed in all four directions. The program's wave is exp i(q.x + omega t), which travels along -q; if that is the reason, the sign of the last term must follow the direction of travel in every direction, never mixed.

After the second run: P6 as first tested gave factors 4.006, 4.005 and 1.851 at 1/3. The last is not the predicted 4. The two solutions there nearly coincide and the solver returned an arbitrary mixture, different at each |q| (class B over A
changed too, 1.537 to 1.308). Test replaced by one that has no mixture to choose: the largest ratio, over the whole two-dimensional space of near solutions, of the size of the class C bends to that of the class A bends. Same prediction, same way to fail; new directions.

## 5. What came back (papers/null-hinges/independent/null-hinges-attack-1.txt, -2.txt, -3.txt)
- P1 held: Hermitian to 1e-50 at all four kappa. P5 held: without class B, off by 0.49 of the largest entry at 1/3.
- P2 held: at 1/3 the difference falls by 4.00 on halving |q| in four directions. P3 held: at 0.30, 0.36 and 0.6 it does not fall, and over s it is one constant per direction (1.4556, 1.4567, and 1.4544 at |q| = 0.01, in the first; the drift with |q| accounts for the rest).
- P4 held in four new directions, to order |q|^2. P8: the program's n is minus the direction of travel, always; the paper's check.py uses the direction of travel. The paper did not say which, nor name its axes.
- P6 failed as first tested in one direction of three; the test was at fault (above). Replaced by a worst case over both waves: factors 4.005 and 4.001 in five new directions at 1/3, 1.00 at 0.30 and 0.36.

## 6. Verdict
**Survived**: Theorem 3, equation (19), Proposition 2, the finite limit, the claim that class B matters at second order.
**Failed**: the wording of Lemma 1. It excluded null hinges only; a null tetrahedron with a hinge that is not null (class A in x4 = 0 at 1/3) has infinite dihedral angles, so the deficit angle is not defined there. Repair: exclude null tetrahedra too. Nothing downstream changes: the lemma is used only at kappa not 1/3.
**Unstated premise, now stated**: section 4 counts degrees, which needs the order-k^2 lengths to be polynomials in k and m; they are, by section 5.
**Untested**: the degree argument that takes equation (19) from twelve directions to all is Washburn and Allahyarov's (their section 3.4), read, not re-derived; the theorem does not rest on it. Section 4's symmetry argument was re-read line by line, not checked by a machine. Whether the limit is the right meaning of the action at exactly 1/3 is a definition, not a result. Novelty: a search, not a proof.
**Void**: none.
**Label: pass**, for the paper as repaired. By the program's author, who is also the paper's: a specialist's reading is still needed.
