import Mathlib

/-!
One wall of Lemma 1 of "Exact gravitational waves in Regge calculus from the finite-element Laplace equation" (version 3), the sentence before
equation (4): "They agree on the wall, so g - h = n ⊗ q + q ⊗ n for one covector q." `Wall.lean` assumes this form; here it is derived.
Metrics are symmetric matrices in one linear chart; any finite dimension, any signature.
-/

open Matrix

namespace WallForm

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Two symmetric matrices `g`, `h` give every vector of the wall `n · x = 0` the same squared length, and `n` is not zero. Then there is exactly one
`q` with `g - h = n qᵀ + q nᵀ`. -/
theorem metrics_differ {n : m → ℝ} (hn : n ≠ 0) {g h : Matrix m m ℝ} (hg : gᵀ = g) (hh : hᵀ = h)
    (H : ∀ x, n ⬝ᵥ x = 0 → x ⬝ᵥ g *ᵥ x = x ⬝ᵥ h *ᵥ x) :
    ∃! q : m → ℝ, g - h = vecMulVec n q + vecMulVec q n := by
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := Function.ne_iff.mp hn
  set k := g - h with hk
  have ks : ∀ a b, k a b = k b a := fun a b => by
    have h1 := congrFun (congrFun hg b) a
    have h2 := congrFun (congrFun hh b) a
    simp only [transpose_apply] at h1 h2
    simp [hk, h1, h2]
  -- the quadratic form of `k` on `n i • e_a - n a • e_i + t • (n i • e_b - n b • e_i)`
  have K0 : ∀ x, n ⬝ᵥ x = 0 → x ⬝ᵥ k *ᵥ x = 0 := fun x hx => by
    rw [hk, sub_mulVec, dotProduct_sub, H x hx, sub_self]
  have kd : ∀ x y : m → ℝ, x ⬝ᵥ k *ᵥ y = y ⬝ᵥ k *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    congr 2; ext a b; exact ks b a
  have P : ∀ x y, n ⬝ᵥ x = 0 → n ⬝ᵥ y = 0 → x ⬝ᵥ k *ᵥ y = 0 := fun x y hx hy => by
    have h1 := K0 (x + y) (by rw [dotProduct_add, hx, hy, add_zero])
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, K0 x hx, K0 y hy, kd y x] at h1
    linarith
  have E : ∀ a b, n i ^ 2 * k a b = n i * n b * k a i + n i * n a * k i b - n a * n b * k i i := fun a b => by
    have w : ∀ a, n ⬝ᵥ (n i • Pi.single a 1 - n a • Pi.single i 1) = 0 := fun a => by
      simp [dotProduct_sub, dotProduct_smul, mul_comm]
    have h1 := P _ _ (w a) (w b)
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      mulVec_single_one, single_one_dotProduct, col_apply] at h1
    linarith
  refine ⟨fun b => k i b / n i - k i i * n b / (2 * n i ^ 2), ?_, ?_⟩
  · ext a b
    have e := E a b
    rw [ks a i] at e
    simp only [Matrix.add_apply, vecMulVec_apply]
    field_simp
    linarith
  · intro q hq
    have e : ∀ a b, k a b = n a * q b + q a * n b := fun a b => by
      rw [hq]; simp [Matrix.add_apply, vecMulVec_apply]
    funext b
    have e1 := e i i
    have e2 := e i b
    field_simp
    rw [e1, e2]
    ring

/-- Not empty: the metric `dy² - 2 du dv` in the coordinates (y, u, v), the null wall `u = 0`, and `q = (1, 0, 0)`. -/
example : ∃! q : Fin 3 → ℝ, (!![1, 1, 0; 1, 0, -1; 0, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ) - !![1, 0, 0; 0, 0, -1; 0, -1, 0]
    = vecMulVec ![0, 1, 0] q + vecMulVec q ![0, 1, 0] := by
  apply metrics_differ
  · intro h; simpa using congrFun h 1
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have : x 1 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hx
    simp [dotProduct, mulVec, Fin.sum_univ_three, this]

end WallForm

#print axioms WallForm.metrics_differ
