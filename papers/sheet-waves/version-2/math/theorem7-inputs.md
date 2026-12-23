# What the theorem on equal speeds needs, with proofs

2026-12-23. Claims C5 and C12. Theorem 7, Lemma 6 and equation (12) are numbered here as in version 1 (`../../paper.tex`); in version 2 (`../paper.tex`) they are Theorem 8, Lemma 7 and equation (29). Theorem 7: at kappa = 1/3 the two polarizations of a weak long wave have equal speeds at relative order (k lambda)^2 in every direction. It cites the first paper (`../../../null-hinges/paper.tex`) for five things, brought here with proofs (A to F). G is the theorem again. H is a second, independent proof by exact algebra.
Status: derived, except where a line says "exact computation". Tests: `test-theorem7.py`, outputs `runs/t7-*.txt`.

**Notation.** Kuhn grid; background g = I - kappa 11^T; s_S the change of squared length of the edge e_S, a wave s_S exp(i k.(midpoint)); k_S = sum of k_a over S; Phi(k) the 15 x 15 matrix of the quadratic action; Phi = Phi_0 + Phi_2 + Phi_4 + ... by degree in k.

## A. The quadratic action exists at 1/3 and beta does not contain the metric

In a simplex the changes s are a symmetric tensor h, h(e,e) = s_e. Across a wall with covector n, h' - h = w n + n w, and the transport is, to first order, 1 - g^-1 w n (null hinge lemma, Step 1, at first order; null walls allowed). Round a hinge with edges P, Q the differences add to zero, so Omega = sum of w n is antisymmetric. Every n vanishes on the hinge,
so Omega = rho nu with nu_ab = eps_abcd P^c Q^d. **g has not been used**, so rho is a linear function of the changes that is the same for every g, and beta = rho/(8 sqrt|det g|). The quadratic action is the sum over hinges of delta(D/2) beta, up to a constant, and is regular at 1/3 by the null hinge lemma. No limit is needed.

**Identity at an edge** (used in Lemma 6): the sum over the hinges at e of beta *(e^V) is 0, so sum beta V = 0 modulo e. Proof: a wall that contains e has exactly two hinges containing e, and its term w n occurs in their two loops with opposite signs; so the Omega add to zero. It holds for every kappa. (Regge 1961, p. 565, in another form.)

## B. Phi is symmetric and even; its kernel at k = 0

The map x -> -x carries the triangulation to itself and midpoints to midpoints, so Phi(k) = Phi(-k). A quadratic action has Phi(k)^T = Phi(-k). So Phi is symmetric and even: Phi_1 = Phi_3 = 0. (Exact computation agrees, P1.)

A constant metric change h leaves space flat, so s_S = h(e_S, e_S) is in the kernel of Phi_0: ten dimensions. There are no more. The one- and two-step edges fix h, so subtract it and let only s_T (three steps) and s_1234 be non-zero. At k = 0 the first paper's (3) to (5) are 4/3 beta_(i|j) = s_1234 - s_ija - s_ijb, 4/3 beta_(i|T) = s_T, 8/3 beta_(P|Q) = s_1234 - sum of the s_T.
The equations of the edges of one, two and four steps give beta_(i|T) = 0 (first paper, Proposition 2, at order 0), so s_T = 0, and then the sum of beta over the three pairings is 0, so s_1234 = 0. So Phi_0 has rank 5, and since it is symmetric with this kernel, its block on the five long edges is invertible. (Exact computation: rank 5, determinant 2048/81.)

## C. The speeds

**Reduction.** Write a change as h (ten numbers, from the one- and two-step edges) plus x on the five long edges. For small k the long block is invertible; making the action stationary in x leaves a form on h, Q(k; h) = Q_2 + Q_4 + O(k^6), with
    Q_2 = s_h^T Phi_2 s_h,   Q_4 = s_h^T Phi_4 s_h - (Phi_2 s_h)^T (Phi_0)^-1_long (Phi_2 s_h).
So Q_4 is a **polynomial**, of degree 4 in k and 2 in h. Nothing has to be assumed about the corrections x. Exact computation (P2): Q_2 = (2/3) [k^2 h:h - k^2 (tr h)^2 - 2 |hk|^2 + 2 tr h h(k,k)], the linearized Einstein action, as a polynomial identity.

**Displacements.** Moving the vertices changes nothing, and to lowest order adds k xi + xi k to h, with corrections of relative order k^2. If k is null and h solves Q_2's equations, those corrections and the cross terms meet Q_2 only through its equations, which vanish; so Q_4(k; h) does not change when k xi + xi k is added.

**First-order perturbation.** For k null, the kernel of Q_2 is the displacements (4) and the two polarizations. Off the cone by k^2 = delta, the form on the polarizations is (2/3) delta h:h + Q_4(k; h), up to higher order. So the two shifts of k^2, and hence c_+ and c_-, are the eigenvalues of Q_4 relative to h:h, up to one common factor.
Take the basis mm^T, m'm'^T of the circular polarizations. There h:h is purely off-diagonal, because m.m = 0. With E = Q_4(k; mm^T), E' = Q_4(k; m'm'^T) and X the mixed entry, the eigenvalues are proportional to X +- sqrt(E E'). For real k, m' is the conjugate of m, Q_4 has real coefficients, and E' is the conjugate of E. **So c_+ = c_- exactly when E = 0.**

## D. E = [chit psit]^4 F(chi), F of degree 8

Take complex k and m null and orthogonal, m not a multiple of k. They span a totally null plane; for one of the two families, k = chi chit and m = chi psit in two-component spinors. E is a polynomial of degree 4 in k and 4 in m, so of degree 8 in chi, 4 in chit, 4 in psit. Replacing psit by psit + a chit replaces m by m + a k, a displacement, so E does not change (C).
A form of degree 4 in psit that is unchanged by this is a multiple of [chit psit]^4, and the multiple has degree 0 in chit. So E = [chit psit]^4 F(chi).

## E. F is a number times one fixed form with eight simple zeros

Permuting the four axes keeps the triangulation and g. The even permutations keep orientation and the time direction (1,1,1,1), so they act on space as the rotation group of the tetrahedron, on chi and chit through matrices of determinant 1. E and [chit psit] are unchanged, so **F(g chi) = F(chi)**, with no sign or cube root left over.
Let chi_0 be an eigenvector of a rotation by 120 degrees, that is, a spinor of a threefold axis. Its eigenvalue is exp(+-i pi/3), so F(chi_0) = exp(+-8 i pi/3) F(chi_0), and F(chi_0) = 0. Four axes with two directions each give eight different points. F has degree 8, so F is a constant times the product of the eight linear factors, and each zero is simple. In suitable coordinates the product is chi_1^8 + 14 chi_1^4 chi_2^4 + chi_2^8.
**So F = 0 if its derivative at one of the eight points is zero.** This replaces the count of invariants in the first paper. An odd permutation reverses orientation and exchanges the two families, so one family is enough.

## F. The trial changes

Let k = k_0 + eps d and m = m(eps), both along the family of D with chit fixed. The wave s of equation (12) solves the equations exactly for every q; its part of order 0 is mm^T with m = (1, w^2, w, 0). Put s(eps) = s + [mm^T + x](eps) - [mm^T + x](0), with x the corrections of order k^2. For each eps, s(eps) agrees through order k^2 with a stationary change, up to constant metrics of order k^2,
which do not matter because mm^T solves the equations of order 2. An error y of order k^4 enters first as 2 y^T Phi_0 mm^T = 0, so not before order k^6. So s(eps)^T Phi s(eps) = E(eps) + O(k^6).

## G. Theorem 7

The derivative of s(eps)^T Phi(k_0 + eps d) s(eps) at eps = 0 is 2 s'^T Phi(k_0) s + s^T Phi'(k_0)[d] s. The first term is zero because s is a wave, the second by Lemma 6, for every q. So the term of order q^4, dE/d eps, is zero. At eps = 0 F is zero, so dE/d eps = [chit psit]^4 F'(chi_0), and the bracket is not zero. So F'(chi_0) = 0, F = 0 by E, and c_+ = c_- by C. QED

## H. A second proof, by exact algebra

With the null vectors written as polynomials in six unknowns (and a cube root of unity), Q_4(k; mm^T) at kappa = 1/3 was expanded in exact fractions. The two terms of Q_4 have 177 terms each and **cancel identically**. This is a computer-algebra proof for one family, and the odd permutations give the other. It uses neither Lemma 6 nor D and E.

Controls, same code: at kappa = 5/16 and 13/36 the result is not zero. It is exactly C [chit psit]^4 (chi_1^8 + 14 chi_1^4 chi_2^4 + chi_2^8), with C = 5/256 and -377/3645. This is the first test by program of the degrees in D and of the form in E, which until now had only been re-read.

**Computed, not proved, for all kappa:** C = (8/3) kappa (5 kappa - 1)(3 kappa - 1)(4 kappa - 1)/(2 kappa - 1). The formula was guessed from floating-point values at 0.4 and 0.6 and predicted both exact values above before they were run. Zeros at 0, 1/5 and 1/3 only, 1/4 being the degenerate metric. Its factors agree with the published splitting.

## What went wrong on the way

- Lemma 6: my first controls could not fail (the threefold symmetry makes them zero). New controls, w with its cosine changed or its two-step edges doubled, give 1.6 to 10.8 where the wave gives 1e-15.
- s^T Phi'(k_0)[d] s is zero at kappa = 0.4 too, for the same s. So the zero in Lemma 6 is a property of the pattern s; **what 1/3 supplies is that s solves the wave equations** (their left sides are 0.4 to 3 at kappa = 0.4). The paper's last sentence of section 5 says the special value enters in two places, the wave and the coefficients of Table 1. The second needs care:
  the lemma's proof uses the table, its result does not single out 1/3.
- Dropping the null hinges leaves the rank of Phi_0 at 5, so that control did not fail; it makes Phi_0 unsymmetric, so there is then no action at all.
