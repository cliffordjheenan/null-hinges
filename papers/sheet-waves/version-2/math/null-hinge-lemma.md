# The null hinge lemma

2026-12-23. Lemma 1 of `../paper.tex`; claim C13. Status: derived (written proof below; read again by a second session of the same model, not by a person) and tested (`test-null-hinge.py`, outputs `runs/n-*.txt`).
Notation: a hinge with edge vectors U, V, third side V - U or U + V; D = 16 A^2 = 2pq + 2qr + 2rp - p^2 - q^2 - r^2 for squared sides p, q, r, so D > 0 space-like, D < 0 time-like, D = 0 null; deficit angle eps; beta = eps/(16|A|).

## Statement

Let N simplices close up round a hinge. Take squared lengths near values at which (H1) every simplex is non-degenerate and Lorentzian; (H2) U and V are linearly independent; (H3) at each wall (common tetrahedron) that is null,
the isometry carrying one simplex's metric to the next, fixing the wall, exists and keeps orientation. The hinge and any of its walls may be null.

1. The holonomy H round the hinge is a real analytic function of the squared lengths, also where the hinge or its walls are null.
2. At a null hinge H = exp(t *(U^V)) for exactly one real t. Near it, t is analytic in the lengths, and off D = 0 it is 8 beta, with beta = eps/(16|A|). So eps -> 0 and A -> 0 while eps/|A| -> 2t.
3. The left side of the Regge equation of an edge e, sum over hinges of beta dD/ds_e, and the action S = sum of beta D, are analytic there. dS/ds_e = (1/2) sum beta dD/ds_e holds on null hinges too.
4. A null hinge adds nothing to the value of S. It adds beta dD/ds_e to the equations of its edges. With squared sides p, p, 0 this is 4 p beta for the null edge and 0 for the other two; with three sides that are not null it enters all three equations.

H3 holds near any flat background, and whenever the simplices come from gluing regions of Minkowski space along the wall.

## Proof

**Step 1, one wall.** Use linear coordinates in which the wall is n = 0, with n a covector, and let g, h be the metrics on its two sides, written in one linear chart. They agree on the wall, so g - h = n q + q n for one covector q (it is unique).
Look for T = 1 + y n (T x = x + n(x) y) with h(Tx, Tx) = g(x, x). Expanding, this is h(y, .) + (1/2) h(y, y) n = q, so y = h^-1 q - c h^-1 n with c = h(y, y)/2. Put a = h^-1(q,q), b = h^-1(n,q), nu = h^-1(n,n). Then
c^2 nu - 2c(1 + b) + a = 0. Also det T = 1 + n(y) = 1 + b - c nu, and (det T)^2 = det g/det h. Orientation is kept when det T = mu = +sqrt(det g/det h), which gives
    c = a/(1 + b + mu).
There is no division by nu, so T is analytic in g and h wherever 1 + b + mu is not 0, null walls included. On a null wall mu = |1 + b|. If 1 + b > 0 this is regular. If 1 + b < 0 the only solution has det T = 1 + b < 0: no orientation-keeping
isometry exists, and the transport diverges on approach. That is what H3 excludes. On a flat background q = 0 and b = 0, so H3 holds near it.

**Step 2, H.** H is the product of the N maps T and the linear changes of chart, which do not depend on the lengths. This is 1. H is an isometry of the first simplex's metric g, has determinant 1, and fixes U and V.

**Step 3, a null hinge.** Let the plane of U, V be null, with null direction l and u a space-like vector in it. A linear isometry of determinant 1 fixing l is a null rotation followed by a rotation of the quotient l-perp/l. Fixing u as well leaves the quotient
rotation trivial (the reflection has determinant -1) and restricts the null rotation to the one-parameter group whose vector is orthogonal to u. That group is exp(t B), B = *(U^V), and t -> exp(tB) is injective since B is nilpotent and not 0. So t exists and is unique.

**Step 4, across D = 0.** For every D, B^3 = (D/4) B: the area form of U^V has size 2|A|, so B has eigenvalues 0, 0, +-2A, real for a space-like hinge and imaginary for a time-like one. So for H = exp(tB),
    (H - H^-1)/2 = sinh(tB) = m B,  m = t f(t^2 D/4),  f(z^2) = sinh(z)/z,
with f entire. B is analytic in the lengths and never 0, so m is analytic by Step 2. The function (t, D) -> t f(t^2 D/4) has t-derivative cosh(t sqrt(D)/2), which is 1 at D = 0, for every t. By the implicit function theorem t is an analytic function of m and D
near any point with D = 0, however large m is, and t = m at D = 0. Off D = 0, H is a boost or rotation by eps in the plane normal to the hinge, with t . 2|A| = eps. So t = eps/(2|A|) = 8 beta. For D < 0 the angle is fixed only up to 2 pi; the branch meant is the one that tends to 0 with D. This is 2.

**Step 5, the equations.** dD/ds_e is a polynomial in the lengths, so the left sides and S are analytic. Off D = 0, |A| d|A| = +-dD/32 (upper sign space-like), so eps d|A| = +-(1/2) beta dD and |A| eps = +-beta D. With the relative minus sign for
space-like hinges, Schlaefli's identity in each simplex says that the terms with d eps cancel, so dS/ds_e = (1/2) sum beta dD/ds_e wherever nothing is null. Those points are dense, and both sides are analytic, so it holds everywhere. This is 3.

**Step 6, the count.** Half of dD/dp, dD/dq, dD/dr is q + r - p, p + r - q, p + q - r. With sides p, p, 0 these are 0, 0, 2p. If no side is null, a null plane has sides a^2, b^2, (a + b)^2 up to order, and the three numbers are 2b(a + b), 2a(a + b), -2ab, none of them 0. This is 4. QED

## Answer to Sorkin and to Brewin

- Sorkin (arXiv:1908.10022, section on the Regge action): a null hinge "does not contribute", and its defect angle "must vanish". Both are right for the **value** of the action: beta D = 0. The equation is a **derivative** of the action, and it contains
  beta dD/ds_e, in which neither factor need be zero. Leaving the null hinges out of the equations gives equations that are not the limit of Regge's from either side (control c1 below).
- Brewin (arXiv:gr-qc/9502043v2, section 4): the defect angle at a null bone is undefined. That is right for the angle: the plane normal to a null hinge contains the null direction of the hinge, and there is no rotation angle in it. The holonomy is still defined: a null rotation, with one
  real parameter t. The equations use t and not the angle.
- Where separate terms diverge, that is also true. One simplex's angle divided by the area grows without bound as the hinge becomes null, and one simplex's angle grows at a space-like hinge between null walls. Only the sum round the hinge is regular.

## Test

`test-null-hinge.py`: strong waves (phi up to 0.4) on the Kuhn grid, 40 digits, beta from the holonomy against dihedral angles computed separately with arccos, at kappa = 1/3 + t.

| t | largest difference, two routes to beta | change of beta from t = 0 | Regge's left sides against those at 1/3 | c1: null hinges left out |
|---|---|---|---|---|
| +1e-3 | 6.7e-26 | 6.8e-4 | 3.2e-3 | 0.107 |
| -1e-3 | 7.1e-26 | 7.0e-4 | 3.3e-3 | 0.108 |
| +1e-6 | 6.9e-26 | 6.9e-7 | 3.2e-6 | 0.108 |
| -1e-6 | 6.9e-26 | 6.9e-7 | 3.2e-6 | 0.108 |

- Both sides reach the same limit, at the rate t. The control c1 stays 0.108 away.
- c2: one simplex's angle over 16 times the area: 2.6, 8.1, 80 at t = 1e-3, 1e-4, 1e-6. It diverges as t^(-1/2).
- The second and third differences of the left side across zero area settle as the step shrinks (`runs/n-act-*.txt`). dS/ds_e and half the left side differ by 8e-12, 3e-11, 5e-11 at step 1e-5, the size of the step's own error (step^2 times the third difference). Dropping the null hinges gives an error of 0.054.

## What went wrong on the way, and what is not covered

- The first wording of c2 said that a single angle at a null hinge grows without bound. It does not (it stays near 3.4); the angle over the area does. Corrected once, first run kept in `runs/first-n-beta-*.txt`. That run also counted as null 54 hinges that the wave had opened.
- The two routes to beta share the lengths and nothing else. The angle route uses a small imaginary part of kappa to choose branches.
- H3 is needed: with b = -2 the isometry's coefficient c grows as 1/d when the wall is tilted by d from null (-200, -2000, -20000), and with b = 0.5 it stays 0.03 (`check-small.py`).
- Not covered: null hinges where H3 fails (the time direction folds back at a null wall), and degenerate triangles (U parallel to V).
- For small changes on a flat background the lemma gives Lemma 1 of the first paper, with no limit needed.
