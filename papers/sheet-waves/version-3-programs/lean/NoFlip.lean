import ZeroArea

/-!
Lemma 1 (b) near a null hinge, from the paper's own hypotheses: no form `exp (t B)` and no continuous branch are assumed.
The holonomy `H` is only an analytic family of isometries that fix the hinge, of determinant 1 where the hinge is null.
-/

open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.Operator Nat

namespace ZeroArea

/-- The metric as a matrix. -/
def Eta : Matrix (Fin 4) (Fin 4) ℝ := !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- `Eta` is the metric `eta` of `ZeroArea.lean`. -/
theorem Eta_eta (x y : Fin 4 → ℝ) : x ⬝ᵥ Eta *ᵥ y = eta x y := by
  simp [Eta, eta, mulVec, dotProduct, Fin.sum_univ_four]

theorem Eta_sq : Eta * Eta = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Eta, Matrix.mul_apply, Fin.sum_univ_four]

theorem Eta_tr : Etaᵀ = Eta := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Eta]

theorem six {U V : Fin 4 → ℝ} {x0 x1 x2 x3 x4 x5 : ℝ} (hn : gen U V ≠ 0)
    (hU0 : (-1) * x0 * U 1 + (1) * x1 * U 2 + (-1) * x2 * U 3 = 0) (hU1 : (-1) * x0 * U 0 + (1) * x3 * U 2 + (-1) * x4 * U 3 = 0) (hU2 : (1) * x1 * U 0 + (-1) * x3 * U 1 + (1) * x5 * U 3 = 0) (hU3 : (-1) * x2 * U 0 + (1) * x4 * U 1 + (-1) * x5 * U 2 = 0) (hV0 : (-1) * x0 * V 1 + (1) * x1 * V 2 + (-1) * x2 * V 3 = 0) (hV1 : (-1) * x0 * V 0 + (1) * x3 * V 2 + (-1) * x4 * V 3 = 0) (hV2 : (1) * x1 * V 0 + (-1) * x3 * V 1 + (1) * x5 * V 3 = 0) (hV3 : (-1) * x2 * V 0 + (1) * x4 * V 1 + (-1) * x5 * V 2 = 0) :
    ∃ m, x0 = m * (U 2 * V 3 - U 3 * V 2) ∧ x1 = m * (U 1 * V 3 - U 3 * V 1) ∧ x2 = m * (U 1 * V 2 - U 2 * V 1) ∧ x3 = m * (U 0 * V 3 - U 3 * V 0) ∧ x4 = m * (U 0 * V 2 - U 2 * V 0) ∧ x5 = m * (U 0 * V 1 - U 1 * V 0) := by
  have r01 : x0 * (U 1 * V 3 - U 3 * V 1) = x1 * (U 2 * V 3 - U 3 * V 2) := by
    linear_combination (-1) * V 3 * hU0 + (1) * U 3 * hV0
  have r02 : x0 * (U 1 * V 2 - U 2 * V 1) = x2 * (U 2 * V 3 - U 3 * V 2) := by
    linear_combination (-1) * V 2 * hU0 + (1) * U 2 * hV0
  have r03 : x0 * (U 0 * V 3 - U 3 * V 0) = x3 * (U 2 * V 3 - U 3 * V 2) := by
    linear_combination (-1) * V 3 * hU1 + (1) * U 3 * hV1
  have r04 : x0 * (U 0 * V 2 - U 2 * V 0) = x4 * (U 2 * V 3 - U 3 * V 2) := by
    linear_combination (-1) * V 2 * hU1 + (1) * U 2 * hV1
  have r05 : x0 * (U 0 * V 1 - U 1 * V 0) = x5 * (U 2 * V 3 - U 3 * V 2) := by
    linear_combination (-1) * U 0 * hV0 + (1) * U 1 * hV1 + (1) * V 2 * hU2 + (1) * V 3 * hU3
  have r12 : x1 * (U 1 * V 2 - U 2 * V 1) = x2 * (U 1 * V 3 - U 3 * V 1) := by
    linear_combination (-1) * V 1 * hU0 + (1) * U 1 * hV0
  have r13 : x1 * (U 0 * V 3 - U 3 * V 0) = x3 * (U 1 * V 3 - U 3 * V 1) := by
    linear_combination (1) * V 3 * hU2 + (-1) * U 3 * hV2
  have r14 : x1 * (U 0 * V 2 - U 2 * V 0) = x4 * (U 1 * V 3 - U 3 * V 1) := by
    linear_combination (1) * U 0 * hV0 + (-1) * V 1 * hU1 + (-1) * U 2 * hV2 + (-1) * V 3 * hU3
  have r15 : x1 * (U 0 * V 1 - U 1 * V 0) = x5 * (U 1 * V 3 - U 3 * V 1) := by
    linear_combination (1) * V 1 * hU2 + (-1) * U 1 * hV2
  have r23 : x2 * (U 0 * V 3 - U 3 * V 0) = x3 * (U 1 * V 2 - U 2 * V 1) := by
    linear_combination (1) * V 0 * hU0 + (-1) * U 1 * hV1 + (-1) * U 2 * hV2 + (-1) * V 3 * hU3
  have r24 : x2 * (U 0 * V 2 - U 2 * V 0) = x4 * (U 1 * V 2 - U 2 * V 1) := by
    linear_combination (-1) * V 2 * hU3 + (1) * U 2 * hV3
  have r25 : x2 * (U 0 * V 1 - U 1 * V 0) = x5 * (U 1 * V 2 - U 2 * V 1) := by
    linear_combination (-1) * V 1 * hU3 + (1) * U 1 * hV3
  have r34 : x3 * (U 0 * V 2 - U 2 * V 0) = x4 * (U 0 * V 3 - U 3 * V 0) := by
    linear_combination (-1) * V 0 * hU1 + (1) * U 0 * hV1
  have r35 : x3 * (U 0 * V 1 - U 1 * V 0) = x5 * (U 0 * V 3 - U 3 * V 0) := by
    linear_combination (1) * V 0 * hU2 + (-1) * U 0 * hV2
  have r45 : x4 * (U 0 * V 1 - U 1 * V 0) = x5 * (U 0 * V 2 - U 2 * V 0) := by
    linear_combination (-1) * V 0 * hU3 + (1) * U 0 * hV3
  by_cases c0 : U 2 * V 3 - U 3 * V 2 = 0
  swap
  · exact ⟨x0 / (U 2 * V 3 - U 3 * V 2), by field_simp, by field_simp; linear_combination (-1 : ℝ) * r01, by field_simp; linear_combination (-1 : ℝ) * r02, by field_simp; linear_combination (-1 : ℝ) * r03, by field_simp; linear_combination (-1 : ℝ) * r04, by field_simp; linear_combination (-1 : ℝ) * r05⟩
  by_cases c1 : U 1 * V 3 - U 3 * V 1 = 0
  swap
  · exact ⟨x1 / (U 1 * V 3 - U 3 * V 1), by field_simp; linear_combination (1 : ℝ) * r01, by field_simp, by field_simp; linear_combination (-1 : ℝ) * r12, by field_simp; linear_combination (-1 : ℝ) * r13, by field_simp; linear_combination (-1 : ℝ) * r14, by field_simp; linear_combination (-1 : ℝ) * r15⟩
  by_cases c2 : U 1 * V 2 - U 2 * V 1 = 0
  swap
  · exact ⟨x2 / (U 1 * V 2 - U 2 * V 1), by field_simp; linear_combination (1 : ℝ) * r02, by field_simp; linear_combination (1 : ℝ) * r12, by field_simp, by field_simp; linear_combination (-1 : ℝ) * r23, by field_simp; linear_combination (-1 : ℝ) * r24, by field_simp; linear_combination (-1 : ℝ) * r25⟩
  by_cases c3 : U 0 * V 3 - U 3 * V 0 = 0
  swap
  · exact ⟨x3 / (U 0 * V 3 - U 3 * V 0), by field_simp; linear_combination (1 : ℝ) * r03, by field_simp; linear_combination (1 : ℝ) * r13, by field_simp; linear_combination (1 : ℝ) * r23, by field_simp, by field_simp; linear_combination (-1 : ℝ) * r34, by field_simp; linear_combination (-1 : ℝ) * r35⟩
  by_cases c4 : U 0 * V 2 - U 2 * V 0 = 0
  swap
  · exact ⟨x4 / (U 0 * V 2 - U 2 * V 0), by field_simp; linear_combination (1 : ℝ) * r04, by field_simp; linear_combination (1 : ℝ) * r14, by field_simp; linear_combination (1 : ℝ) * r24, by field_simp; linear_combination (1 : ℝ) * r34, by field_simp, by field_simp; linear_combination (-1 : ℝ) * r45⟩
  by_cases c5 : U 0 * V 1 - U 1 * V 0 = 0
  swap
  · exact ⟨x5 / (U 0 * V 1 - U 1 * V 0), by field_simp; linear_combination (1 : ℝ) * r05, by field_simp; linear_combination (1 : ℝ) * r15, by field_simp; linear_combination (1 : ℝ) * r25, by field_simp; linear_combination (1 : ℝ) * r35, by field_simp; linear_combination (1 : ℝ) * r45, by field_simp⟩
  exact absurd (by ext i j; fin_cases i <;> fin_cases j <;> simp [gen, p, c0, c1, c2, c3, c4, c5]) hn

/-- A Lorentz generator that leaves two independent vectors where they are is a multiple of `gen U V`. -/
theorem killed {U V : Fin 4 → ℝ} {A : Matrix (Fin 4) (Fin 4) ℝ} (hn : gen U V ≠ 0) (hA : Aᵀ * Eta + Eta * A = 0)
    (hU : A *ᵥ U = 0) (hV : A *ᵥ V = 0) : ∃ m : ℝ, A = m • gen U V := by
  have E : ∀ i j, (Aᵀ * Eta + Eta * A) i j = 0 := fun i j => by rw [hA]; rfl
  have e00 := E 0 0; have e11 := E 1 1; have e22 := E 2 2; have e33 := E 3 3
  have e01 := E 0 1; have e02 := E 0 2; have e03 := E 0 3; have e12 := E 1 2; have e13 := E 1 3; have e23 := E 2 3
  simp [Eta, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_four, vecMul, dotProduct] at e00 e11 e22 e33 e01 e02 e03 e12 e13 e23
  have u0 := congrFun hU 0; have u1 := congrFun hU 1; have u2 := congrFun hU 2; have u3 := congrFun hU 3
  have v0 := congrFun hV 0; have v1 := congrFun hV 1; have v2 := congrFun hV 2; have v3 := congrFun hV 3
  simp only [mulVec, dotProduct, Fin.sum_univ_four, Pi.zero_apply] at u0 u1 u2 u3 v0 v1 v2 v3
  have d0 : A 0 0 = 0 := by linarith
  have d1 : A 1 1 = 0 := by linarith
  have d2 : A 2 2 = 0 := by linarith
  have d3 : A 3 3 = 0 := by linarith
  have s1 : A 1 0 = A 0 1 := by linarith
  have s2 : A 2 0 = A 0 2 := by linarith
  have s3 : A 3 0 = A 0 3 := by linarith
  have s4 : A 2 1 = -A 1 2 := by linarith
  have s5 : A 3 1 = -A 1 3 := by linarith
  have s6 : A 3 2 = -A 2 3 := by linarith
  rw [d0] at u0 v0; rw [s1, d1] at u1 v1; rw [s2, s4, d2] at u2 v2; rw [s3, s5, s6, d3] at u3 v3
  obtain ⟨m, m0, m1, m2, m3, m4, m5⟩ := six (x0 := -A 0 1) (x1 := A 0 2) (x2 := -A 0 3) (x3 := A 1 2) (x4 := -A 1 3) (x5 := A 2 3) hn
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨m, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gen, p, d0, d1, d2, d3, s1, s2, s3, s4, s5, s6] <;> linarith

/-- The inverse of an isometry. -/
theorem iso_inv {H : Matrix (Fin 4) (Fin 4) ℝ} (hH : Hᵀ * Eta * H = Eta) : H⁻¹ = Eta * Hᵀ * Eta ∧ H⁻¹ * H = 1 ∧ H * H⁻¹ = 1 := by
  have h : (Eta * Hᵀ * Eta) * H = 1 := by
    rw [Matrix.mul_assoc Eta, Matrix.mul_assoc Eta, hH, Eta_sq]
  have hi : H⁻¹ = Eta * Hᵀ * Eta := inv_eq_left_inv h
  exact ⟨hi, by rw [hi]; exact h, by rw [hi]; exact mul_eq_one_comm.mp h⟩

/-- For any isometry that fixes the hinge, `H - H⁻¹` is a multiple of the generator. -/
theorem odd_part {U V : Fin 4 → ℝ} {H : Matrix (Fin 4) (Fin 4) ℝ} (hn : gen U V ≠ 0) (hH : Hᵀ * Eta * H = Eta)
    (hU : H *ᵥ U = U) (hV : H *ᵥ V = V) : ∃ m : ℝ, H - H⁻¹ = m • gen U V := by
  obtain ⟨hi, h1, _⟩ := iso_inv hH
  have f : ∀ x, H *ᵥ x = x → (H - H⁻¹) *ᵥ x = 0 := by
    intro x hx
    have : H⁻¹ *ᵥ x = x := by conv_lhs => rw [← hx, mulVec_mulVec, h1, one_mulVec]
    rw [sub_mulVec, hx, this, sub_self]
  refine killed hn ?_ (f U hU) (f V hV)
  rw [hi]
  simp only [transpose_sub, transpose_mul, transpose_transpose, Eta_tr, Matrix.sub_mul, Matrix.mul_sub]
  have a1 : Eta * (H * Eta) * Eta = Eta * H := by rw [Matrix.mul_assoc, Matrix.mul_assoc, Eta_sq, Matrix.mul_one]
  have a2 : Eta * (Eta * Hᵀ * Eta) = Hᵀ * Eta := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Eta_sq, Matrix.one_mul]
  rw [a1, a2]; abel

/-! ### At the null hinge -/

theorem JJ : J * J = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_four]

/-- The frame `l = (1,n)`, `k = (1,-n)/2`, `u`, `w = u × n`. -/
noncomputable def Fr (n1 n2 n3 u1 u2 u3 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1 / 2, 0, 0; n1, -n1 / 2, u1, u2 * n3 - u3 * n2; n2, -n2 / 2, u2, u3 * n1 - u1 * n3; n3, -n3 / 2, u3, u1 * n2 - u2 * n1]

theorem Fr_metric {n1 n2 n3 u1 u2 u3 : ℝ} (hn : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) (hu : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 1)
    (ho : n1 * u1 + n2 * u2 + n3 * u3 = 0) : (Fr n1 n2 n3 u1 u2 u3)ᵀ * Eta * Fr n1 n2 n3 u1 u2 u3 = J := by
  have hw : (u2 * n3 - u3 * n2) ^ 2 + (u3 * n1 - u1 * n3) ^ 2 + (u1 * n2 - u2 * n1) ^ 2 = 1 := by
    linear_combination (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) * hn + hu - (n1 * u1 + n2 * u2 + n3 * u3) * ho
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fr, Eta, J, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | ring1 | linear_combination hn | linear_combination -(1 / 2) * hn | linear_combination (1 / 4) * hn | linear_combination ho |
      linear_combination -(1 / 2) * ho | linear_combination hu | linear_combination hw

/-- In the normalised case an isometry of determinant 1 fixing `l` and `u` is `exp (c B)`. -/
theorem null_exp_frame {n1 n2 n3 u1 u2 u3 : ℝ} (hn : n1 ^ 2 + n2 ^ 2 + n3 ^ 2 = 1) (hu : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 = 1)
    (ho : n1 * u1 + n2 * u2 + n3 * u3 = 0) (hB : gen ![1, n1, n2, n3] ![0, u1, u2, u3] ≠ 0)
    {H : Matrix (Fin 4) (Fin 4) ℝ} (hH : Hᵀ * Eta * H = Eta)
    (hl : H *ᵥ ![1, n1, n2, n3] = ![1, n1, n2, n3]) (hu' : H *ᵥ ![0, u1, u2, u3] = ![0, u1, u2, u3]) (hd : H.det = 1) :
    ∃ c : ℝ, H = exp (c • gen ![1, n1, n2, n3] ![0, u1, u2, u3]) := by
  set M := Fr n1 n2 n3 u1 u2 u3 with hM
  have hm : Mᵀ * Eta * M = J := Fr_metric hn hu ho
  have hl1 : (J * Mᵀ * Eta) * M = 1 := by rw [Matrix.mul_assoc J, Matrix.mul_assoc J, hm, JJ]
  have hi : M⁻¹ = J * Mᵀ * Eta := inv_eq_left_inv hl1
  have h1 : M⁻¹ * M = 1 := by rw [hi]; exact hl1
  have h2 : M * M⁻¹ = 1 := mul_eq_one_comm.mp h1
  have hMu : IsUnit M := IsUnit.of_mul_eq_one _ h2
  have c0 : M *ᵥ ![1, 0, 0, 0] = ![1, n1, n2, n3] := by
    ext i; fin_cases i <;> simp [hM, Fr, mulVec, dotProduct, Fin.sum_univ_four]
  have c2 : M *ᵥ ![0, 0, 1, 0] = ![0, u1, u2, u3] := by
    ext i; fin_cases i <;> simp [hM, Fr, mulVec, dotProduct, Fin.sum_univ_four]
  have hfix : ∀ x y, M *ᵥ x = y → H *ᵥ y = y → (M⁻¹ * H * M) *ᵥ x = x := by
    intro x y hx hy
    rw [← mulVec_mulVec, hx, ← mulVec_mulVec, hy, ← hx, mulVec_mulVec, h1, one_mulVec]
  have s0 := hfix _ _ c0 hl
  have s2 := hfix _ _ c2 hu'
  have hdet : (M⁻¹ * H * M).det = 1 := by
    rw [det_mul, det_mul, hd, mul_one, ← det_mul, h1, det_one]
  have hME : Eta * M * J * Mᵀ * Eta = Eta := by
    have : Eta * (M * (J * Mᵀ * Eta)) = Eta := by rw [← hi, h2, Matrix.mul_one]
    simpa only [Matrix.mul_assoc] using this
  have hiso : (M⁻¹ * H * M)ᵀ * J * (M⁻¹ * H * M) = J := by
    have hJ : J = Mᵀ * Eta * M := hm.symm
    have k1 : M * (M⁻¹ * H * M) = H * M := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    calc (M⁻¹ * H * M)ᵀ * J * (M⁻¹ * H * M) = (M * (M⁻¹ * H * M))ᵀ * Eta * (M * (M⁻¹ * H * M)) := by
          conv_lhs => rw [hJ]
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Mᵀ * (Hᵀ * Eta * H) * M := by rw [k1]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = J := by rw [hH, hm]
  obtain ⟨s, hs, _⟩ := null_rotation (M⁻¹ * H * M)
    (by intro i; have := congrFun s0 i; simp [mulVec, dotProduct, Fin.sum_univ_four] at this; rw [this]; fin_cases i <;> rfl)
    (by intro i; have := congrFun s2 i; simp [mulVec, dotProduct, Fin.sum_univ_four] at this; rw [this]; fin_cases i <;> rfl) hiso hdet
  have hHe : H = exp (s • (M * G * M⁻¹)) := by
    have : H = M * (M⁻¹ * H * M) * M⁻¹ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [this, hs, N_eq_exp, ← Matrix.exp_conj _ _ hMu, Matrix.mul_smul, Matrix.smul_mul]
  have g0 : G *ᵥ ![1, 0, 0, 0] = 0 := by ext i; fin_cases i <;> simp [G, mulVec, dotProduct, Fin.sum_univ_four]
  have g2 : G *ᵥ ![0, 0, 1, 0] = 0 := by ext i; fin_cases i <;> simp [G, mulVec, dotProduct, Fin.sum_univ_four]
  have hGJ : J * Gᵀ + G * J = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, J, Matrix.mul_apply, Fin.sum_univ_four, vecHead, vecTail, Function.swap]
  have hJt : Jᵀ = J := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hk : ∀ x y, M *ᵥ x = y → G *ᵥ x = 0 → (M * G * M⁻¹) *ᵥ y = 0 := by
    intro x y hx hg
    rw [← hx, mulVec_mulVec, Matrix.mul_assoc, h1, Matrix.mul_one, ← mulVec_mulVec, hg, mulVec_zero]
  obtain ⟨c, hc⟩ := killed (A := M * G * M⁻¹) hB (by
    have : (M * G * M⁻¹)ᵀ * Eta + Eta * (M * G * M⁻¹) = Eta * M * (J * Gᵀ + G * J) * Mᵀ * Eta := by
      rw [hi]
      simp only [transpose_mul, transpose_transpose, Eta_tr, hJt, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [this, hGJ]; simp) (hk _ _ c0 g0) (hk _ _ c2 g2)
  exact ⟨s * c, by rw [hHe, hc, smul_smul]⟩

/-! ### Near the null hinge: no flip -/

theorem exp_cube {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : B ^ 3 = 0) (s : ℝ) : (exp (s • B) - 1) ^ 3 = 0 := by
  have h3 : (s • B) ^ 3 = 0 := by rw [_root_.smul_pow, hB, smul_zero]
  have e : exp (s • B) = 1 + (s • B) * (1 + (1 / 2 : ℝ) • (s • B)) := by
    ext i j
    have f : HasSum (fun n : ℕ => (((n ! : ℝ)⁻¹) • (s • B) ^ n) i j) (∑ n ∈ Finset.range 3, (((n ! : ℝ)⁻¹) • (s • B) ^ n) i j) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      have h4 : 3 ≤ n := by simpa [Nat.succ_le_iff] using hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h4
      rw [pow_add, h3]; simp
    refine ((exp_entry (s • B) i j).unique f).trans ?_
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← pow_two]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Matrix.add_apply, Matrix.smul_apply, pow_zero, pow_one, smul_eq_mul, Nat.factorial]
    norm_num; ring
  have hc : Commute (s • B) (1 + (1 / 2 : ℝ) • (s • B)) :=
    (Commute.one_right _).add_right ((Commute.refl _).smul_right _)
  rw [e, add_sub_cancel_left, hc.mul_pow, h3, Matrix.zero_mul]

/-- `X ↦ P X + X Q` is one to one when `P - 1` and `Q - 1` are nilpotent. -/
theorem sylvester {P Q X : Matrix (Fin 4) (Fin 4) ℝ} (hP : (P - 1) ^ 3 = 0) (hQ : (Q - 1) ^ 3 = 0) (h : P * X + X * Q = 0) : X = 0 := by
  have h1 : ∀ Z, P * Z + Z * Q = 0 → (P - 1) * Z = -(Z * (Q + 1)) := by
    intro Z hZ
    have : P * Z = -(Z * Q) := eq_neg_of_add_eq_zero_left hZ
    rw [Matrix.sub_mul, this, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
  have e1 := h1 X h
  have e3 : (P - 1) ^ 3 * X = -(X * (Q + 1) * (Q + 1) * (Q + 1)) := by
    have a : (P - 1) ^ 3 * X = (P - 1) * ((P - 1) * ((P - 1) * X)) := by simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]
    rw [a, e1, Matrix.mul_neg, ← Matrix.mul_assoc, e1, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1]
    simp only [Matrix.neg_mul]
  rw [hP, Matrix.zero_mul] at e3
  have z3 : X * (Q + 1) * (Q + 1) * (Q + 1) = 0 := by rw [← neg_eq_zero, ← e3]
  have hy : (Q + 1) * ((4 : ℕ) • 1 - (2 : ℕ) • (Q - 1) + (Q - 1) ^ 2) = (8 : ℕ) • 1 := by
    have : (Q + 1) * ((4 : ℕ) • 1 - (2 : ℕ) • (Q - 1) + (Q - 1) ^ 2) = (8 : ℕ) • 1 + (Q - 1) ^ 3 := by noncomm_ring
    rw [this, hQ, add_zero]
  have can : ∀ Z : Matrix (Fin 4) (Fin 4) ℝ, Z * (Q + 1) = 0 → Z = 0 := by
    intro Z hZ
    have h8 : Z * ((8 : ℕ) • 1) = 0 := by rw [← hy, ← Matrix.mul_assoc, hZ, Matrix.zero_mul]
    rw [Matrix.mul_smul, Matrix.mul_one] at h8
    ext i j
    have := congrFun (congrFun h8 i) j
    simpa [Matrix.smul_apply] using this
  exact can _ (can _ (can _ z3))

/-- Two families that agree at `p₀`, with `H - H⁻¹ = E - E⁻¹` near it, agree near it when `E p₀ - 1` is nilpotent. A flip would be a second
solution; this says it is not nearby. -/
theorem no_flip {T : Type*} [TopologicalSpace T] {p₀ : T} {H H' E E' : T → Matrix (Fin 4) (Fin 4) ℝ}
    (cH : ContinuousAt H p₀) (cE : ContinuousAt E p₀) (cE' : ContinuousAt E' p₀) (h0 : H p₀ = E p₀)
    (hH : ∀ᶠ p in 𝓝 p₀, H p * H' p = 1) (hE : ∀ᶠ p in 𝓝 p₀, E p * E' p = 1) (hs : ∀ᶠ p in 𝓝 p₀, H p - H' p = E p - E' p)
    (n1 : (E p₀ - 1) ^ 3 = 0) (n2 : (E' p₀ - 1) ^ 3 = 0) : ∀ᶠ p in 𝓝 p₀, H p = E p := by
  let L : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ := LinearMap.mulLeft ℝ (E p₀) + LinearMap.mulRight ℝ (E' p₀)
  have hL : ∀ X, L X = E p₀ * X + X * E' p₀ := fun X => rfl
  obtain ⟨C, hC, hb⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot'.mpr fun X hX => sylvester n1 n2 hX)
  have bound : ∀ X, ‖X‖ ≤ C * ‖L X‖ := fun X => by simpa using hb.le_mul_norm_sub 0 X |> fun h => by simpa using h
  have hC' : (0 : ℝ) < C := hC
  have lim : Tendsto (fun p => ‖H p - E p‖ + ‖E p - E p₀‖ + ‖E' p - E' p₀‖) (𝓝 p₀) (𝓝 0) := by
    have v : ‖H p₀ - E p₀‖ + ‖E p₀ - E p₀‖ + ‖E' p₀ - E' p₀‖ = 0 := by rw [h0]; simp
    have := (((cH.sub cE).norm).add ((cE.sub (continuousAt_const (y := E p₀))).norm)).add ((cE'.sub (continuousAt_const (y := E' p₀))).norm)
    have h : Tendsto (fun p => ‖H p - E p‖ + ‖E p - E p₀‖ + ‖E' p - E' p₀‖) (𝓝 p₀)
        (𝓝 (‖H p₀ - E p₀‖ + ‖E p₀ - E p₀‖ + ‖E' p₀ - E' p₀‖)) := this
    rwa [v] at h
  filter_upwards [hH, hE, hs, lim.eventually (gt_mem_nhds (inv_pos.mpr hC'))] with p a1 a2 a3 a4
  by_contra hne
  have hX : 0 < ‖H p - E p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hH' : H' p = E' p + (H p - E p) := by
    have : H p - E p = H' p - E' p := by rw [sub_eq_sub_iff_sub_eq_sub]; exact a3
    rw [this]; abel
  have hq : E p * (H p - E p) + (H p - E p) * E' p = -((H p - E p) * (H p - E p)) := by
    have h1 : (E p + (H p - E p)) * (E' p + (H p - E p)) = 1 := by rw [← hH', add_sub_cancel]; exact a1
    rw [add_mul, mul_add, mul_add, a2] at h1
    rw [eq_neg_iff_add_eq_zero]
    have h2 := sub_eq_zero.mpr h1
    rw [← h2]; abel
  have hLX : L (H p - E p) = -((H p - E p) * (H p - E p)) - (E p - E p₀) * (H p - E p) - (H p - E p) * (E' p - E' p₀) := by
    rw [hL, ← hq]; noncomm_ring
  have hn : ‖L (H p - E p)‖ ≤ (‖H p - E p‖ + ‖E p - E p₀‖ + ‖E' p - E' p₀‖) * ‖H p - E p‖ := by
    rw [hLX]
    calc _ ≤ ‖(H p - E p) * (H p - E p)‖ + ‖(E p - E p₀) * (H p - E p)‖ + ‖(H p - E p) * (E' p - E' p₀)‖ := by
          refine (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans ?_) _); rw [norm_neg]
      _ ≤ ‖H p - E p‖ * ‖H p - E p‖ + ‖E p - E p₀‖ * ‖H p - E p‖ + ‖H p - E p‖ * ‖E' p - E' p₀‖ :=
          add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) (norm_mul_le _ _)
      _ = _ := by ring
  have h1 := bound (H p - E p)
  have h2 : C * ‖L (H p - E p)‖ ≤ C * ((‖H p - E p‖ + ‖E p - E p₀‖ + ‖E' p - E' p₀‖) * ‖H p - E p‖) := mul_le_mul_of_nonneg_left hn hC'.le
  have h3 : C * ((‖H p - E p‖ + ‖E p - E p₀‖ + ‖E' p - E' p₀‖) * ‖H p - E p‖) < C * ((C : ℝ)⁻¹ * ‖H p - E p‖) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right a4 hX) hC'
  have h4 : (C : ℝ) * ((C : ℝ)⁻¹ * ‖H p - E p‖) = ‖H p - E p‖ := by field_simp
  rw [h4] at h3
  linarith

/-! ### Any null hinge, and its neighbourhood -/

theorem gen_smul_smul (a b : ℝ) (U V : Fin 4 → ℝ) : gen (a • U) (b • V) = (a * b) • gen U V := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gen, p] <;> ring

theorem gen_sub_smul (c : ℝ) (U V : Fin 4 → ℝ) : gen U (V - c • U) = gen U V := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gen, p] <;> ring

/-- `l` null, `u` orthogonal to it, the two independent. -/
theorem null_exp_lu {l u : Fin 4 → ℝ} (hll : eta l l = 0) (hlu : eta l u = 0) (hB : gen l u ≠ 0)
    {H : Matrix (Fin 4) (Fin 4) ℝ} (hH : Hᵀ * Eta * H = Eta) (hl : H *ᵥ l = l) (hu : H *ᵥ u = u) (hd : H.det = 1) :
    ∃ c : ℝ, H = exp (c • gen l u) := by
  have hl0 : l 0 ≠ 0 := by
    intro h
    simp only [eta, h] at hll
    have h1 : l 1 = 0 := by nlinarith [sq_nonneg (l 1), sq_nonneg (l 2), sq_nonneg (l 3)]
    have h2 : l 2 = 0 := by nlinarith [sq_nonneg (l 1), sq_nonneg (l 2), sq_nonneg (l 3)]
    have h3 : l 3 = 0 := by nlinarith [sq_nonneg (l 1), sq_nonneg (l 2), sq_nonneg (l 3)]
    exact hB (by ext i j; fin_cases i <;> fin_cases j <;> simp [gen, p, h, h1, h2, h3])
  set v : Fin 4 → ℝ := u - (u 0 / l 0) • l with hv
  have hv0 : v 0 = 0 := by simp only [hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  have hgv : gen l v = gen l u := gen_sub_smul _ _ _
  have hlv : l 1 * v 1 + l 2 * v 2 + l 3 * v 3 = 0 := by
    simp only [eta] at hll hlu
    simp only [hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have : u 0 / l 0 * l 0 = u 0 := by field_simp
    linear_combination hlu - (u 0 / l 0) * hll - (l 0) * this
  have hr : 0 < v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    by_contra hc
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    exact hB (by rw [← hgv]; ext i j; fin_cases i <;> fin_cases j <;> simp [gen, p, hv0, h1, h2, h3])
  set r := Real.sqrt (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) with hrd
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hr2 : r ^ 2 = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := Real.sq_sqrt hr.le
  have a1 : (![1, l 1 / l 0, l 2 / l 0, l 3 / l 0] : Fin 4 → ℝ) = (l 0)⁻¹ • l := by
    ext i; fin_cases i <;> simp [hl0] <;> field_simp
  have a2 : (![0, v 1 / r, v 2 / r, v 3 / r] : Fin 4 → ℝ) = r⁻¹ • v := by
    ext i; fin_cases i <;> simp [hv0] <;> field_simp
  have hB' : gen ![1, l 1 / l 0, l 2 / l 0, l 3 / l 0] ![0, v 1 / r, v 2 / r, v 3 / r] = ((l 0)⁻¹ * r⁻¹) • gen l u := by
    rw [a1, a2, gen_smul_smul, hgv]
  obtain ⟨c, hc⟩ := null_exp_frame (H := H) (n1 := l 1 / l 0) (n2 := l 2 / l 0) (n3 := l 3 / l 0) (u1 := v 1 / r) (u2 := v 2 / r)
    (u3 := v 3 / r) (by simp only [eta] at hll; field_simp; linarith) (by field_simp; linarith) (by field_simp; linarith)
    (by rw [hB']; exact smul_ne_zero (mul_ne_zero (inv_ne_zero hl0) (inv_ne_zero hr0)) hB) hH
    (by rw [a1, mulVec_smul, hl]) (by rw [a2, mulVec_smul, hv, mulVec_sub, mulVec_smul, hl, hu]) hd
  exact ⟨c * ((l 0)⁻¹ * r⁻¹), by rw [hc, hB', smul_smul]⟩

/-- **The holonomy of any null hinge is `exp (t *(U ∧ V))`**: an isometry of determinant 1 that fixes a true triangle of zero area. -/
theorem null_exp {U V : Fin 4 → ℝ} (hi : LinearIndependent ℝ ![U, V]) (h0 : gram U V = 0)
    {H : Matrix (Fin 4) (Fin 4) ℝ} (hH : Hᵀ * Eta * H = Eta) (hU : H *ᵥ U = U) (hV : H *ᵥ V = V) (hd : H.det = 1) :
    ∃ t : ℝ, H = exp (t • gen U V) := by
  have hn := gen_ne_zero hi
  by_cases hVV : eta V V = 0
  · have hUV : eta U V = 0 := by
      simp only [gram, hVV, mul_zero, zero_sub, neg_eq_zero] at h0
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h0
    have hs : gen V U = (-1 : ℝ) • gen U V := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [gen, p] <;> ring
    obtain ⟨c, hc⟩ := null_exp_lu (l := V) (u := U) hVV (by simp only [eta] at hUV ⊢; linarith)
      (by rw [hs]; exact smul_ne_zero (by norm_num) hn) hH hV hU hd
    exact ⟨c * -1, by rw [hc, hs, smul_smul]⟩
  · have hs : gen (eta V V • U - eta U V • V) V = eta V V • gen U V := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [gen, p] <;> ring
    obtain ⟨c, hc⟩ := null_exp_lu (l := eta V V • U - eta U V • V) (u := V)
      (by simp only [gram, eta] at h0; simp only [eta, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination (-(V 0 * V 0) + V 1 * V 1 + V 2 * V 2 + V 3 * V 3) * h0)
      (by simp only [eta, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
      (by rw [hs]; exact smul_ne_zero hVV hn) hH
      (by rw [mulVec_sub, mulVec_smul, mulVec_smul, hU, hV]) hV hd
    exact ⟨c * eta V V, by rw [hc, hs, smul_smul]⟩

/-- **Lemma 1 (b) near a null hinge.** `U`, `V` are the edge vectors of a hinge and `H` its holonomy, all analytic in the parameters `p`
(the squared lengths). Near `p₀`, `H p` is an isometry of Minkowski space that fixes `U p` and `V p`. At `p₀` the triangle is a true one, its
area is zero, and `det H = 1`. Then there is `t`, analytic at `p₀`, with `H p = exp (t p • *(U p ∧ V p))` for all `p` near `p₀`, whether the
hinge there is spacelike, null or timelike. (`β = t/8`.) -/
theorem beta_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E} {U V : E → Fin 4 → ℝ}
    {H : E → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : ∀ i, AnalyticAt ℝ (fun p => U p i) p₀) (hV : ∀ i, AnalyticAt ℝ (fun p => V p i) p₀)
    (hH : ∀ i j, AnalyticAt ℝ (fun p => H p i j) p₀)
    (iso : ∀ᶠ p in 𝓝 p₀, (H p)ᵀ * Eta * H p = Eta) (fU : ∀ᶠ p in 𝓝 p₀, H p *ᵥ U p = U p) (fV : ∀ᶠ p in 𝓝 p₀, H p *ᵥ V p = V p)
    (hi : LinearIndependent ℝ ![U p₀, V p₀]) (h0 : gram (U p₀) (V p₀) = 0) (hd : (H p₀).det = 1) :
    ∃ t : E → ℝ, AnalyticAt ℝ t p₀ ∧ ∀ᶠ p in 𝓝 p₀, H p = exp (t p • gen (U p) (V p)) := by
  obtain ⟨t₀, ht₀⟩ := null_exp hi h0 iso.self_of_nhds fU.self_of_nhds fV.self_of_nhds hd
  have hpq : ∀ a b, AnalyticAt ℝ (fun x => p (U x) (V x) a b) p₀ := fun a b =>
    ((hU a).fun_mul (hV b)).fun_sub ((hU b).fun_mul (hV a))
  have hg : ∀ i j, AnalyticAt ℝ (fun x => gen (U x) (V x) i j) p₀ := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [gen] <;> first | exact analyticAt_const | exact hpq _ _ | exact (hpq _ _).fun_neg
  have h2 : ∀ {x y : E → Fin 4 → ℝ}, (∀ i, AnalyticAt ℝ (fun p => x p i) p₀) → (∀ i, AnalyticAt ℝ (fun p => y p i) p₀) →
      AnalyticAt ℝ (fun p => eta (x p) (y p)) p₀ := fun hx hy =>
    ((((hx 0).fun_mul (hy 0)).fun_neg.fun_add ((hx 1).fun_mul (hy 1))).fun_add ((hx 2).fun_mul (hy 2))).fun_add ((hx 3).fun_mul (hy 3))
  have hD : AnalyticAt ℝ (fun x => gram (U x) (V x)) p₀ := ((h2 hU hU).fun_mul (h2 hV hV)).fun_sub ((h2 hU hV).fun_pow 2)
  obtain ⟨i, j, hij⟩ : ∃ i j, gen (U p₀) (V p₀) i j ≠ 0 := by
    by_contra hc
    exact gen_ne_zero hi (by ext i j; by_contra hx; exact hc ⟨i, j, hx⟩)
  obtain ⟨g, ga, gl, gr⟩ := inverse_an t₀
  have g0 : g (t₀, 0) = t₀ := by have := gl.self_of_nhds; simpa only [σ_zero] using this
  have hd0 : (H p₀).det ≠ 0 := by rw [hd]; exact one_ne_zero
  let m : E → ℝ := fun x => (H x i j - (H x)⁻¹ i j) / (2 * gen (U x) (V x) i j)
  have hm : AnalyticAt ℝ m p₀ :=
    ((hH i j).fun_sub (an_inv hH hd0 i j)).fun_div (analyticAt_const.fun_mul (hg i j)) (mul_ne_zero two_ne_zero hij)
  have hm0 : m p₀ = t₀ := by
    have a := sinh_eq (gen_cube (U p₀) (V p₀)) t₀ i j
    have b : (H p₀)⁻¹ = exp (-t₀ • gen (U p₀) (V p₀)) := by rw [neg_smul, Matrix.exp_neg, ← ht₀]
    rw [h0, σ_zero, ← b, ← ht₀] at a
    simp only [m, a]; field_simp
  have ta : AnalyticAt ℝ (fun x => g (m x, gram (U x) (V x))) p₀ := ga.comp_of_eq (hm.prod hD) (by simp [hm0, h0])
  refine ⟨fun x => g (m x, gram (U x) (V x)), ta, ?_⟩
  have t0 : g (m p₀, gram (U p₀) (V p₀)) = t₀ := by rw [hm0, h0, g0]
  have mat : ∀ {F : E → Matrix (Fin 4) (Fin 4) ℝ}, (∀ i j, AnalyticAt ℝ (fun x => F x i j) p₀) → ContinuousAt F p₀ := fun hF =>
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hF i j).continuousAt
  have cB := mat hg
  have cE : ∀ {s : E → ℝ}, ContinuousAt s p₀ → ContinuousAt (fun x => exp (s x • gen (U x) (V x))) p₀ := fun hs =>
    ContinuousAt.comp (g := fun A : Matrix (Fin 4) (Fin 4) ℝ => exp A) (exp_analytic (𝕂 := ℝ) _).continuousAt (hs.smul cB)
  have b3 : gen (U p₀) (V p₀) ^ 3 = 0 := by rw [gen_cube, h0, zero_smul]
  have lim : Tendsto (fun x => (m x, gram (U x) (V x))) (𝓝 p₀) (𝓝 (t₀, 0)) := by
    have := hm.continuousAt.prodMk hD.continuousAt
    rw [ContinuousAt, hm0, h0] at this; exact this
  refine no_flip (H := H) (H' := fun x => (H x)⁻¹) (E' := fun x => exp (-g (m x, gram (U x) (V x)) • gen (U x) (V x)))
    (mat hH) (cE ta.continuousAt) (cE ta.continuousAt.neg) (by simp only [t0]; exact ht₀) ?_ ?_ ?_ (exp_cube b3 _) (exp_cube b3 _)
  · filter_upwards [iso] with x hx; exact (iso_inv hx).2.2
  · refine Eventually.of_forall fun x => ?_
    rw [neg_smul, Matrix.exp_neg]; exact mul_nonsing_inv _ (exp_det_ne _).isUnit
  · filter_upwards [iso, fU, fV, (hg i j).continuousAt.eventually_ne hij, lim.eventually gr] with x a1 a2 a3 a4 a5
    have hn : gen (U x) (V x) ≠ 0 := fun h => a4 (by rw [h]; rfl)
    obtain ⟨c, hc⟩ := odd_part hn a1 a2 a3
    have hcm : c = 2 * m x := by
      have := congrFun (congrFun hc i) j
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      simp only [m, this]; field_simp
    rw [hc]
    ext k l
    have := sinh_eq (gen_cube (U x) (V x)) (g (m x, gram (U x) (V x))) k l
    rw [Matrix.sub_apply, this, a5, Matrix.smul_apply, smul_eq_mul, hcm]

end ZeroArea

#print axioms ZeroArea.Eta_eta
#print axioms ZeroArea.killed
#print axioms ZeroArea.null_exp
#print axioms ZeroArea.no_flip
#print axioms ZeroArea.beta_analytic
