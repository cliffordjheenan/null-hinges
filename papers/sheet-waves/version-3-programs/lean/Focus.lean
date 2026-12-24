import Mathlib

/-!
Proposition 4 of "Exact gravitational waves in Regge calculus from the finite-element Laplace equation" (version 3), section 3.5, and equation (10)
(the label eq:tri) in the proof of Theorem 2.

A corner sits at the origin of the plane. Its neighbours are `c j`, `j` in `ZMod m`, in cyclic order, and `α j` is the gradient of the shift in the
triangle `0, c j, c (j+1)`. The cotangent of an angle at a point is written as (scalar product) / (cross product) of the two edges there.
-/

open Finset

namespace Focus

/-- The plane. -/
abbrev V := ℝ × ℝ
/-- Scalar product. -/
def dot (a b : V) : ℝ := a.1 * b.1 + a.2 * b.2
/-- Cross product: twice the signed area of the triangle `0, a, b`. -/
def cr (a b : V) : ℝ := a.1 * b.2 - a.2 * b.1
/-- Cotangent of the angle at `p` in the triangle `p, a, b`, positively oriented. -/
noncomputable def cot (p a b : V) : ℝ := dot (a - p) (b - p) / cr (a - p) (b - p)

/-- Equation (10), one triangle `0, a, b` with the shift `y ↦ g · y`: the side opposite the corner, turned by a right angle, times the gradient is
`cot` at `b` times the value at `a` plus `cot` at `a` times the value at `b`. -/
theorem triangle_identity (a b g : V) (h : cr a b ≠ 0) :
    cr (a - b) g = cot b 0 a * dot g a + cot a b 0 * dot g b := by
  have h1 : cr (0 - b) (a - b) = cr a b := by simp [cr]; ring
  have h2 : cr (b - a) (0 - a) = cr a b := by simp [cr]; ring
  rw [cot, cot, h1, h2]
  field_simp
  simp only [cr, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
  ring

variable {m : ℕ} [NeZero m]

/-- Signed area of the closed polygon through `c j + u α (j-1)` and `c j + u α j`, for `j` in cyclic order: the rim of the patch. -/
noncomputable def rim (c α : ZMod m → V) (u : ℝ) : ℝ :=
  (1 / 2) * ∑ j, (cr (c j + u • α (j - 1)) (c j + u • α j) + cr (c j + u • α j) (c (j + 1) + u • α j))

/-- Signed area of the closed polygon through the `p j`. -/
noncomputable def area (p : ZMod m → V) : ℝ := (1 / 2) * ∑ j, cr (p j) (p (j + 1))

/-- The two cotangents opposite the edge to the neighbour `j`. -/
noncomputable def weight (c : ZMod m → V) (j : ZMod m) : ℝ := cot (c (j + 1)) 0 (c j) + cot (c (j - 1)) (c j) 0

/-- Proposition 4 (a). Let no triangle at the corner have zero area, and let `f j` be the value of the shift at the neighbour `j` less its value at the
corner, so that `α j` is the gradient in the triangle `j` when it takes the values `f j` and `f (j+1)` there. Then the signed area of the rim is
`area c + u ∑ weight j * f j + u² area α`. The number `m` of neighbours is any positive one, and convexity is not used. -/
theorem patch_area (c α : ZMod m → V) (f : ZMod m → ℝ) (hc : ∀ j, cr (c j) (c (j + 1)) ≠ 0)
    (h1 : ∀ j, dot (α j) (c j) = f j) (h2 : ∀ j, dot (α j) (c (j + 1)) = f (j + 1)) (u : ℝ) :
    rim c α u = area c + u * ∑ j, weight c j * f j + u ^ 2 * area α := by
  have shift : ∀ F : ZMod m → ℝ, ∑ j, F (j + 1) = ∑ j, F j := fun F => Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) F
  have t : ∀ j, cr (c j - c (j + 1)) (α j) = cot (c (j + 1)) 0 (c j) * f j + cot (c j) (c (j + 1)) 0 * f (j + 1) := fun j => by
    rw [triangle_identity _ _ _ (hc j), h1, h2]
  have w : ∑ j, weight c j * f j = ∑ j, cr (c j - c (j + 1)) (α j) := by
    simp only [t, weight, add_mul, sum_add_distrib]
    congr 1
    rw [← shift fun j => cot (c (j - 1)) (c j) 0 * f j]
    simp
  have s1 := shift fun j => cr (α (j - 1)) (α j)
  have s2 := shift fun j => cr (α (j - 1)) (c j)
  simp only [add_sub_cancel_right] at s1 s2
  have e : ∀ j, cr (c j + u • α (j - 1)) (c j + u • α j) + cr (c j + u • α j) (c (j + 1) + u • α j)
      = cr (c j) (c (j + 1)) + u * (2 * cr (c j - c (j + 1)) (α j) + (cr (α (j - 1)) (c j) - cr (α j) (c (j + 1))))
        + u ^ 2 * cr (α (j - 1)) (α j) := fun j => by
    simp only [cr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  rw [rim, area, area, w]
  simp only [e, sum_add_distrib, ← mul_sum, sum_sub_distrib, s1, s2]
  ring

/-- So the corner's equation holds exactly when the area of the patch does not change at first order. -/
theorem equation_iff (c α : ZMod m → V) (f : ZMod m → ℝ) (hc : ∀ j, cr (c j) (c (j + 1)) ≠ 0)
    (h1 : ∀ j, dot (α j) (c j) = f j) (h2 : ∀ j, dot (α j) (c (j + 1)) = f (j + 1)) :
    ∑ j, weight c j * f j = 0 ↔ deriv (rim c α) 0 = 0 := by
  have e : rim c α = fun u => area c + u * ∑ j, weight c j * f j + u ^ 2 * area α := funext (patch_area c α f hc h1 h2)
  have d : HasDerivAt (rim c α) (∑ j, weight c j * f j) 0 := by
    rw [e]
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (∑ j, weight c j * f j)).const_add (area c)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (area α))
    exact this.congr_deriv (by simp)
  rw [d.deriv]

/-- Proposition 4 (b), the last step only. The signature is a hypothesis: in some linear coordinates `e` the form `B` is one square less the sum of the
others. If `B ψ ψ > 0` and `φ` is orthogonal to `ψ`, then `B φ φ < 0` unless `φ = 0`. In the paper `E` is the space of functions on the star modulo
affine ones, `ψ` is the squared distance from the corner, and `B ψ ψ = 4 C`. That the area form has this signature is not proved here. -/
theorem negative_of_orthogonal {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (e : E ≃ₗ[ℝ] ℝ × (Fin n → ℝ)) (sig : ∀ x y, B x y = (e x).1 * (e y).1 - ∑ i, (e x).2 i * (e y).2 i)
    {φ ψ : E} (hψ : 0 < B ψ ψ) (h : B φ ψ = 0) (hφ : φ ≠ 0) : B φ φ < 0 := by
  rw [sig] at hψ h ⊢
  have cs := sum_mul_sq_le_sq_mul_sq univ (e φ).2 (e ψ).2
  have n0 : 0 ≤ ∑ i, (e φ).2 i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  simp only [← sq] at hψ ⊢
  by_contra hcon
  push Not at hcon
  have hs : ∑ i, (e φ).2 i * (e ψ).2 i = (e φ).1 * (e ψ).1 := by linarith
  rw [hs, mul_pow] at cs
  have n1 : 0 ≤ ∑ i, (e ψ).2 i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have z : ∑ i, (e φ).2 i ^ 2 = 0 := by nlinarith [sq_nonneg (e φ).1]
  have z1 : (e φ).1 = 0 := by
    rw [z, zero_mul] at cs
    have : 0 < (e ψ).1 ^ 2 := by linarith
    have : (e φ).1 ^ 2 = 0 := by nlinarith [sq_nonneg (e φ).1]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  apply hφ
  apply e.injective
  rw [map_zero]
  ext i
  · exact z1
  · have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ((e φ).2 i)).mp z i (mem_univ i)
    simpa using this

end Focus

#print axioms Focus.triangle_identity
#print axioms Focus.patch_area
#print axioms Focus.equation_iff
#print axioms Focus.negative_of_orthogonal
