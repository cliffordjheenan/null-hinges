import Mathlib

/-!
One wall of Lemma 1 of "Exact gravitational waves in Regge calculus from the finite-element Laplace equation" (version 2), equations (4) and (5).

Two simplices share the wall `n = 0`, `n` a covector. Their metrics `g`, `h` are symmetric matrices in one linear chart and agree on the wall:
`g = h + n qᵀ + q nᵀ`. A transport is a linear map `T` that fixes every vector of the wall and pulls `h` back to `g`.
Any finite dimension, any signature; the wall may be null (`ν = 0`).
-/

open Matrix

namespace Wall

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `1 + y nᵀ`, that is `x ↦ x + n(x) y`. -/
def T (y n : m → ℝ) : Matrix m m ℝ := 1 + vecMulVec y n

/-- A linear map that fixes the wall `n = 0` is `x ↦ x + n(x) y` for one vector `y`. -/
theorem fixes_wall_iff {n : m → ℝ} (hn : n ≠ 0) (S : Matrix m m ℝ) :
    (∀ x, n ⬝ᵥ x = 0 → S *ᵥ x = x) ↔ ∃ y, S = T y n := by
  constructor
  · intro hS
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      exact Function.ne_iff.mp hn
    refine ⟨(n i)⁻¹ • (S *ᵥ Pi.single i 1 - Pi.single i 1), ?_⟩
    ext a b
    have h1 := congrFun (hS (n i • Pi.single b 1 - n b • Pi.single i 1) (by
      simp [dotProduct_sub, dotProduct_smul, mul_comm])) a
    simp only [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at h1
    have e0 : T ((n i)⁻¹ • (S *ᵥ Pi.single i 1 - Pi.single i 1)) n a b
        = (1 : Matrix m m ℝ) a b + (n i)⁻¹ * (S a i - (Pi.single i (1 : ℝ) : m → ℝ) a) * n b := by
      rw [T, Matrix.add_apply, vecMulVec_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mulVec_single_one, col_apply]
    rw [e0]
    have e1 : (1 : Matrix m m ℝ) a b = (Pi.single b (1 : ℝ) : m → ℝ) a := by
      simp [Matrix.one_apply, Pi.single_apply]
    rw [e1]
    field_simp
    linarith
  · rintro ⟨y, rfl⟩ x hx
    simp [T, add_mulVec, vecMulVec_mulVec, hx]

/-- The pull-back of `h` by `1 + y nᵀ`. -/
theorem pullback {h : Matrix m m ℝ} (hs : hᵀ = h) (y n : m → ℝ) :
    (T y n)ᵀ * h * T y n = h + vecMulVec n (h *ᵥ y) + vecMulVec (h *ᵥ y) n + (y ⬝ᵥ h *ᵥ y) • vecMulVec n n := by
  have e : y ᵥ* h = h *ᵥ y := by rw [← mulVec_transpose, hs]
  have c : (h *ᵥ y) ⬝ᵥ y = y ⬝ᵥ h *ᵥ y := dotProduct_comm _ _
  have k : vecMulVec n (h *ᵥ y) * vecMulVec y n = (y ⬝ᵥ h *ᵥ y) • vecMulVec n n := by
    rw [vecMulVec_mul_vecMulVec, c]; ext i j; simp [vecMulVec_apply]; try ring
  have t : (T y n)ᵀ = 1 + vecMulVec n y := by simp [T, transpose_vecMulVec]
  rw [t, T, add_mul, one_mul, vecMulVec_mul, e, mul_add, mul_one, add_mul, k, mul_vecMulVec]
  abel

/-- `n wᵀ + w nᵀ = 0` only for `w = 0`. -/
theorem sym_zero {n w : m → ℝ} (hn : n ≠ 0) (H : ∀ i j, n i * w j + w i * n j = 0) : w = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
    exact Function.ne_iff.mp hn
  have hw : w i = 0 := by
    have := H i i
    have h2 : n i * w i = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hi
  funext j
  have := H i j
  rw [hw, zero_mul, add_zero] at this
  exact (mul_eq_zero.mp this).resolve_left hi

/-- `T` carries `h` to `g` exactly when `h y + ½ h(y,y) n = q`. -/
theorem isometry_iff {h : Matrix m m ℝ} (hs : hᵀ = h) {n : m → ℝ} (hn : n ≠ 0) (q y : m → ℝ) :
    (T y n)ᵀ * h * T y n = h + vecMulVec n q + vecMulVec q n ↔ h *ᵥ y + ((y ⬝ᵥ h *ᵥ y) / 2) • n = q := by
  rw [pullback hs]
  constructor
  · intro H
    have : h *ᵥ y + ((y ⬝ᵥ h *ᵥ y) / 2) • n - q = 0 := by
      apply sym_zero hn
      intro i j
      have := congrFun (congrFun H i) j
      simp only [Matrix.add_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul] at this
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    exact sub_eq_zero.mp this
  · intro H
    ext i j
    have hi := congrFun H i
    have hj := congrFun H j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi hj
    simp only [Matrix.add_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← hi, ← hj]; ring

/-- `det T = 1 + n(y)`. -/
theorem det_T (y n : m → ℝ) : (T y n).det = 1 + n ⬝ᵥ y := by
  rw [T, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]

section numbers
variable (h : Matrix m m ℝ) (n q : m → ℝ)
/-- `ν = h⁻¹(n,n)`; the wall is null when it is zero. -/
noncomputable def nu : ℝ := n ⬝ᵥ h⁻¹ *ᵥ n
/-- `b = h⁻¹(n,q)`. -/
noncomputable def b : ℝ := n ⬝ᵥ h⁻¹ *ᵥ q
/-- `a = h⁻¹(q,q)`. -/
noncomputable def a : ℝ := q ⬝ᵥ h⁻¹ *ᵥ q
end numbers

theorem inv_comm {h : Matrix m m ℝ} (hs : hᵀ = h) (x y : m → ℝ) : x ⬝ᵥ h⁻¹ *ᵥ y = y ⬝ᵥ h⁻¹ *ᵥ x := by
  have : (h⁻¹)ᵀ = h⁻¹ := by rw [transpose_nonsing_inv, hs]
  rw [dotProduct_mulVec, ← mulVec_transpose, this, dotProduct_comm]

/-- Equation (4): with `y = h⁻¹q - c h⁻¹n`, the condition `c = ½ h(y,y)` is `ν c² - 2(1+b)c + a = 0`, and `det T = 1 + b - ν c`. -/
theorem eq4 {h : Matrix m m ℝ} (hs : hᵀ = h) (hd : h.det ≠ 0) (n q : m → ℝ) (c : ℝ) :
    let y := h⁻¹ *ᵥ q - c • h⁻¹ *ᵥ n
    (h *ᵥ y + ((y ⬝ᵥ h *ᵥ y) / 2) • n = q ↔ n = 0 ∨ nu h n * c ^ 2 - 2 * (1 + b h n q) * c + a h q = 0) ∧
      (T y n).det = 1 + b h n q - nu h n * c := by
  intro y
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hd
  have hy : h *ᵥ y = q - c • n := by
    simp only [y, mulVec_sub, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hyy : y ⬝ᵥ h *ᵥ y = a h q - 2 * c * b h n q + c ^ 2 * nu h n := by
    rw [hy]
    simp only [y, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm _ q, dotProduct_comm _ n, dotProduct_comm _ q, dotProduct_comm _ n, inv_comm hs q n]
    simp only [a, b, nu]; ring
  constructor
  · rw [hyy, hy]
    constructor
    · intro H
      by_cases hn : n = 0
      · exact Or.inl hn
      · right
        obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
          exact Function.ne_iff.mp hn
        have := congrFun H i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
        have h2 : n i * (nu h n * c ^ 2 - 2 * (1 + b h n q) * c + a h q) = 0 := by linarith
        exact (mul_eq_zero.mp h2).resolve_left hi
    · rintro (hn | H)
      · subst hn; simp
      · have : (a h q - 2 * c * b h n q + c ^ 2 * nu h n) / 2 = c := by linarith
        rw [this]; simp
  · rw [det_T]
    simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, b, nu]; ring

/-- `det g / det h = (1+b)² - ν a`. -/
theorem det_ratio {h : Matrix m m ℝ} (hs : hᵀ = h) (hd : h.det ≠ 0) (n q : m → ℝ) :
    (h + vecMulVec n q + vecMulVec q n).det = h.det * ((1 + b h n q) ^ 2 - nu h n * a h q) := by
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hd
  let U : Matrix m (Fin 2) ℝ := Matrix.of fun i => ![(h⁻¹ *ᵥ n) i, (h⁻¹ *ᵥ q) i]
  let V : Matrix (Fin 2) m ℝ := Matrix.of ![q, n]
  have e : h + vecMulVec n q + vecMulVec q n = h * (1 + U * V) := by
    have : U * V = h⁻¹ * vecMulVec n q + h⁻¹ * vecMulVec q n := by
      ext i j
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_two, mul_vecMulVec, vecMulVec_apply]
    rw [mul_add, mul_one, this, mul_add, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ hu, one_mul, one_mul, add_assoc]
  rw [e, det_mul, det_one_add_mul_comm]
  congr 1
  have h00 : (V * U) 0 0 = b h n q := by
    rw [b, inv_comm hs]; simp [U, V, Matrix.mul_apply, dotProduct]
  have h01 : (V * U) 0 1 = a h q := by simp [U, V, Matrix.mul_apply, dotProduct, a]
  have h10 : (V * U) 1 0 = nu h n := by simp [U, V, Matrix.mul_apply, dotProduct, nu]
  have h11 : (V * U) 1 1 = b h n q := by simp [U, V, Matrix.mul_apply, dotProduct, b]
  rw [det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, h00, h01, h10, h11]
  norm_num
  ring

/-- `μ`, the positive square root of `det g / det h`. -/
noncomputable def mu (h : Matrix m m ℝ) (n q : m → ℝ) : ℝ := √((h + vecMulVec n q + vecMulVec q n).det / h.det)

/-- The vector of the transport, with equation (5): `c = a / (1 + b + μ)`. No division by `ν`. -/
noncomputable def yy (h : Matrix m m ℝ) (n q : m → ℝ) : m → ℝ :=
  h⁻¹ *ᵥ q - (a h q / (1 + b h n q + mu h n q)) • h⁻¹ *ᵥ n

theorem mu_sq {h : Matrix m m ℝ} (hs : hᵀ = h) (hd : h.det ≠ 0) (n q : m → ℝ)
    (ho : 0 < (h + vecMulVec n q + vecMulVec q n).det / h.det) :
    mu h n q ^ 2 = (1 + b h n q) ^ 2 - nu h n * a h q := by
  rw [mu, Real.sq_sqrt ho.le, det_ratio hs hd]; field_simp

/-- **One wall.** If the two metrics have determinants of one sign and `1 + b + μ ≠ 0`, there is exactly one linear map that fixes the wall,
carries one metric to the other and keeps orientation. It is `x ↦ x + n(x) y` with equation (5), and its determinant is `μ`. -/
theorem one_wall {h : Matrix m m ℝ} (hs : hᵀ = h) (hd : h.det ≠ 0) {n : m → ℝ} (hn : n ≠ 0) (q : m → ℝ)
    (ho : 0 < (h + vecMulVec n q + vecMulVec q n).det / h.det) (hr : 1 + b h n q + mu h n q ≠ 0) (S : Matrix m m ℝ) :
    ((∀ x, n ⬝ᵥ x = 0 → S *ᵥ x = x) ∧ Sᵀ * h * S = h + vecMulVec n q + vecMulVec q n ∧ 0 < S.det) ↔ S = T (yy h n q) n := by
  have hm := mu_sq hs hd n q ho
  have hmp : 0 < mu h n q := Real.sqrt_pos.mpr ho
  set c := a h q / (1 + b h n q + mu h n q) with hc
  have hcm : c * (1 + b h n q + mu h n q) = a h q := div_mul_cancel₀ _ hr
  have hnc : 1 + b h n q - nu h n * c = mu h n q := by
    have : (1 + b h n q + mu h n q) * (1 + b h n q - nu h n * c - mu h n q) = 0 := by
      linear_combination (-1 : ℝ) * hm - nu h n * hcm
    have := (mul_eq_zero.mp this).resolve_left hr
    linarith
  constructor
  · rintro ⟨hf, hi, hpos⟩
    obtain ⟨y, rfl⟩ := (fixes_wall_iff hn S).mp hf
    have hy := (isometry_iff hs hn q y).mp hi
    have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hd
    set c' := (y ⬝ᵥ h *ᵥ y) / 2 with hc'
    have hy2 : y = h⁻¹ *ᵥ q - c' • h⁻¹ *ᵥ n := by
      rw [← hy, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, mulVec_smul]; simp
    have h4 := eq4 hs hd n q c'
    simp only at h4
    rw [← hy2] at h4
    have hq := ((h4.1).mp hy).resolve_left hn
    have hdet : (T y n).det ^ 2 = mu h n q ^ 2 := by
      rw [h4.2, hm]; linear_combination nu h n * hq
    have hdm : (T y n).det = mu h n q := (sq_eq_sq₀ hpos.le hmp.le).mp hdet
    have hcc : c' = c := by
      have : (1 + b h n q + mu h n q) * (c' - c) = 0 := by
        rw [h4.2] at hdm
        linear_combination (-c') * hdm - hq - hcm
      have := (mul_eq_zero.mp this).resolve_left hr
      linarith
    rw [yy, ← hc, ← hcc, ← hy2]
  · rintro rfl
    have h4 := eq4 hs hd n q c
    simp only at h4
    have hq : nu h n * c ^ 2 - 2 * (1 + b h n q) * c + a h q = 0 := by
      linear_combination (-c) * hnc - hcm
    have hiso := h4.1.mpr (Or.inr hq)
    refine ⟨(fixes_wall_iff hn _).mpr ⟨_, rfl⟩, ?_, ?_⟩
    · exact (isometry_iff hs hn q _).mpr hiso
    · have : (T (yy h n q) n).det = mu h n q := by rw [yy, ← hc, h4.2, hnc]
      rw [this]; exact hmp

/-- **A null wall**, `ν = 0`: `μ = |1 + b|`. -/
theorem null_wall_mu {h : Matrix m m ℝ} (hs : hᵀ = h) (hd : h.det ≠ 0) (n q : m → ℝ)
    (ho : 0 < (h + vecMulVec n q + vecMulVec q n).det / h.det) (h0 : nu h n = 0) : mu h n q = |1 + b h n q| := by
  have := mu_sq hs hd n q ho
  rw [h0, zero_mul, sub_zero] at this
  have hp : 0 ≤ mu h n q := Real.sqrt_nonneg _
  rw [← abs_of_nonneg hp]; exact (sq_eq_sq_iff_abs_eq_abs _ _).mp this

/-- On a null wall with `1 + b > 0`, equation (5) is regular. -/
theorem null_wall_regular {h : Matrix m m ℝ} (hs : hᵀ = h) (hd : h.det ≠ 0) (n q : m → ℝ)
    (ho : 0 < (h + vecMulVec n q + vecMulVec q n).det / h.det) (h0 : nu h n = 0) (hb : 0 < 1 + b h n q) :
    1 + b h n q + mu h n q ≠ 0 := by
  rw [null_wall_mu hs hd n q ho h0, abs_of_pos hb]; positivity

/-- On a null wall with `1 + b < 0` no transport exists: every map that fixes the wall and carries one metric to the other turns
orientation over. -/
theorem null_wall_none {h : Matrix m m ℝ} (hs : hᵀ = h) (hd : h.det ≠ 0) {n : m → ℝ} (hn : n ≠ 0) (q : m → ℝ)
    (h0 : nu h n = 0) (hb : 1 + b h n q < 0) (S : Matrix m m ℝ) (hf : ∀ x, n ⬝ᵥ x = 0 → S *ᵥ x = x)
    (hi : Sᵀ * h * S = h + vecMulVec n q + vecMulVec q n) : S.det < 0 := by
  obtain ⟨y, rfl⟩ := (fixes_wall_iff hn S).mp hf
  have hy := (isometry_iff hs hn q y).mp hi
  have hu : IsUnit h.det := isUnit_iff_ne_zero.mpr hd
  have hy2 : y = h⁻¹ *ᵥ q - ((y ⬝ᵥ h *ᵥ y) / 2) • h⁻¹ *ᵥ n := by
    conv_rhs => rw [← hy, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, mulVec_smul]
    simp
  have h4 := (eq4 hs hd n q ((y ⬝ᵥ h *ᵥ y) / 2)).2
  rw [← hy2, h0, zero_mul, sub_zero] at h4
  rw [h4]; exact hb

/-- Not an empty statement: a null wall in the plane with metric `2 dx dy`, bent (`q ≠ 0`), meets every hypothesis of `one_wall`. -/
theorem example_null : ∃ (h : Matrix (Fin 2) (Fin 2) ℝ) (n q : Fin 2 → ℝ), hᵀ = h ∧ h.det ≠ 0 ∧ n ≠ 0 ∧ q ≠ 0 ∧ nu h n = 0 ∧
    0 < (h + vecMulVec n q + vecMulVec q n).det / h.det ∧ 1 + b h n q + mu h n q ≠ 0 := by
  have hi : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![0, 1; 1, 0] :=
    inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hs : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hd : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by simp [det_fin_two]
  have h0 : nu !![0, 1; 1, 0] ![1, 0] = 0 := by simp [nu, hi, mulVec, dotProduct, Fin.sum_univ_two]
  have hb : b !![0, 1; 1, 0] ![1, 0] ![1, 1] = 1 := by simp [b, hi, mulVec, dotProduct, Fin.sum_univ_two]
  have ho : 0 < ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) + vecMulVec ![1, 0] ![1, 1] + vecMulVec ![1, 1] ![1, 0]).det /
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [det_ratio hs hd, h0, hb, mul_div_cancel_left₀ _ hd]; norm_num
  exact ⟨!![0, 1; 1, 0], ![1, 0], ![1, 1], hs, hd, by simp, by simp, h0, ho,
    null_wall_regular hs hd _ _ ho h0 (by rw [hb]; norm_num)⟩

section analytic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}

theorem an_det {F : E → Matrix m m ℝ} (hF : ∀ i j, AnalyticAt ℝ (fun p => F p i j) p₀) :
    AnalyticAt ℝ (fun p => (F p).det) p₀ := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hF _ _)

theorem an_inv {F : E → Matrix m m ℝ} (hF : ∀ i j, AnalyticAt ℝ (fun p => F p i j) p₀) (hd : (F p₀).det ≠ 0) (i j : m) :
    AnalyticAt ℝ (fun p => (F p)⁻¹ i j) p₀ := by
  simp only [inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, adjugate_apply]
  refine ((an_det hF).fun_inv hd).fun_mul (an_det fun k l => ?_)
  by_cases hk : k = j
  · subst hk; simp only [updateRow_self]; exact analyticAt_const
  · simp only [updateRow_ne hk]; exact hF k l

theorem an_form {F : E → Matrix m m ℝ} (hF : ∀ i j, AnalyticAt ℝ (fun p => F p i j) p₀) (hd : (F p₀).det ≠ 0)
    {x y : E → m → ℝ} (hx : ∀ i, AnalyticAt ℝ (fun p => x p i) p₀) (hy : ∀ i, AnalyticAt ℝ (fun p => y p i) p₀) :
    AnalyticAt ℝ (fun p => x p ⬝ᵥ (F p)⁻¹ *ᵥ y p) p₀ := by
  simp only [dotProduct, mulVec]
  exact Finset.analyticAt_fun_sum _ fun i _ => (hx i).fun_mul
    (Finset.analyticAt_fun_sum _ fun j _ => (an_inv hF hd i j).fun_mul (hy j))

/-- **The transport is analytic in the lengths, through null walls.** `n` is fixed (the wall is `n = 0` in one chart), the metric `H p` and the
covector `Q p` depend analytically on the parameters `p`. Nothing is asked of `ν`: at `p₀` the wall may be null. -/
theorem transport_analytic {H : E → Matrix m m ℝ} {Q : E → m → ℝ} (n : m → ℝ)
    (hH : ∀ i j, AnalyticAt ℝ (fun p => H p i j) p₀) (hQ : ∀ i, AnalyticAt ℝ (fun p => Q p i) p₀) (hd : (H p₀).det ≠ 0)
    (ho : 0 < (H p₀ + vecMulVec n (Q p₀) + vecMulVec (Q p₀) n).det / (H p₀).det)
    (hr : 1 + b (H p₀) n (Q p₀) + mu (H p₀) n (Q p₀) ≠ 0) (i j : m) :
    AnalyticAt ℝ (fun p => T (yy (H p) n (Q p)) n i j) p₀ := by
  have hn : ∀ i, AnalyticAt ℝ (fun _ : E => n i) p₀ := fun i => analyticAt_const
  have ha : AnalyticAt ℝ (fun p => a (H p) (Q p)) p₀ := an_form hH hd hQ hQ
  have hb : AnalyticAt ℝ (fun p => b (H p) n (Q p)) p₀ := an_form hH hd hn hQ
  have hg : AnalyticAt ℝ (fun p => (H p + vecMulVec n (Q p) + vecMulVec (Q p) n).det / (H p).det) p₀ := by
    refine (an_det fun k l => ?_).fun_div (an_det hH) hd
    simp only [Matrix.add_apply, vecMulVec_apply]
    exact ((hH k l).fun_add ((hn k).fun_mul (hQ l))).fun_add ((hQ k).fun_mul (hn l))
  have hm : AnalyticAt ℝ (fun p => mu (H p) n (Q p)) p₀ := by
    have hs : AnalyticAt ℝ Real.sqrt ((H p₀ + vecMulVec n (Q p₀) + vecMulVec (Q p₀) n).det / (H p₀).det) :=
      (Real.contDiffAt_sqrt (n := ⊤) ho.ne').analyticAt
    exact AnalyticAt.comp_of_eq hs hg rfl
  have hc : AnalyticAt ℝ (fun p => a (H p) (Q p) / (1 + b (H p) n (Q p) + mu (H p) n (Q p))) p₀ :=
    ha.fun_div ((analyticAt_const.fun_add hb).fun_add hm) hr
  have hv : ∀ {x : E → m → ℝ}, (∀ i, AnalyticAt ℝ (fun p => x p i) p₀) → ∀ i, AnalyticAt ℝ (fun p => ((H p)⁻¹ *ᵥ x p) i) p₀ := by
    intro x hx i
    simp only [mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum _ fun j _ => (an_inv hH hd i j).fun_mul (hx j)
  have e : ∀ p, T (yy (H p) n (Q p)) n i j = (1 : Matrix m m ℝ) i j +
      (((H p)⁻¹ *ᵥ Q p) i - a (H p) (Q p) / (1 + b (H p) n (Q p) + mu (H p) n (Q p)) * ((H p)⁻¹ *ᵥ n) i) * n j := by
    intro p
    rw [T, Matrix.add_apply, vecMulVec_apply, yy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [e]
  exact analyticAt_const.fun_add (((hv hQ i).fun_sub (hc.fun_mul (hv hn i))).fun_mul analyticAt_const)

end analytic

end Wall

#print axioms Wall.one_wall
#print axioms Wall.null_wall_none
#print axioms Wall.null_wall_regular
#print axioms Wall.transport_analytic
#print axioms Wall.example_null
