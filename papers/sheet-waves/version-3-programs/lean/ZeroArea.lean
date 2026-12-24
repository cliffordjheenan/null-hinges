import Mathlib

/-!
Lemma 1 of "Exact gravitational waves in Regge calculus from the finite-element Laplace equation" (version 2), the steps "A null hinge" and
"Across zero area".

A hinge (triangle) has edge vectors `U`, `V`; `B = *(U ∧ V)` generates the boosts or rotations that fix it; `δ = D/4 = 4A²`, with `A²` its squared
area taken with its sign, is `U·U V·V - (U·V)²`. The holonomy round the hinge is `H = exp(t B)`, and `β = t/8`. Zero area is `δ = 0`.
-/

open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.Operator Nat

namespace ZeroArea

/-! ### The generator of a hinge in Minkowski space -/

/-- The Minkowski metric, signature `(-,+,+,+)`. -/
def eta (x y : Fin 4 → ℝ) : ℝ := -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

/-- `p a b = U_a V_b - U_b V_a`. -/
def p (U V : Fin 4 → ℝ) (a b : Fin 4) : ℝ := U a * V b - U b * V a

/-- `*(U ∧ V)` with its first index raised: a generator of the Lorentz group. -/
def gen (U V : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -p U V 2 3, p U V 1 3, -p U V 1 2;
     -p U V 2 3, 0, p U V 0 3, -p U V 0 2;
     p U V 1 3, -p U V 0 3, 0, p U V 0 1;
     -p U V 1 2, p U V 0 2, -p U V 0 1, 0]

/-- The squared area times four, with its sign: positive for a spacelike hinge, negative for a timelike one, zero for a null one. -/
def gram (U V : Fin 4 → ℝ) : ℝ := eta U U * eta V V - eta U V ^ 2

/-- It is a generator of the Lorentz group. -/
theorem gen_lorentz (U V x y : Fin 4 → ℝ) : eta (gen U V *ᵥ x) y + eta x (gen U V *ᵥ y) = 0 := by
  simp [gen, eta, mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- It leaves the hinge where it is. -/
theorem gen_fixes (U V : Fin 4 → ℝ) : gen U V *ᵥ U = 0 ∧ gen U V *ᵥ V = 0 := by
  constructor <;> ext i <;> fin_cases i <;> simp [gen, p, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- `B³ = ¼ D B`, for zero area too. -/
theorem gen_cube (U V : Fin 4 → ℝ) : gen U V ^ 3 = gram U V • gen U V := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, gen, gram, eta, p, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- `B` is not zero for a true triangle, whatever its area. -/
theorem gen_ne_zero {U V : Fin 4 → ℝ} (h : LinearIndependent ℝ ![U, V]) : gen U V ≠ 0 := by
  intro h0
  have e : ∀ i j, gen U V i j = 0 := fun i j => by rw [h0]; rfl
  have h23 := e 0 1; have h13 := e 0 2; have h12 := e 0 3; have h03 := e 1 2; have h02 := e 1 3; have h01 := e 2 3
  simp [gen, p] at h23 h13 h12 h03 h02 h01
  have hp : ∀ a b, U a * V b = U b * V a := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp <;> linarith
  rw [LinearIndependent.pair_iff] at h
  have hU : ∀ a, U a = 0 := by
    intro a
    have := h (-(V a)) (U a) (by ext b; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linarith [hp a b])
    exact this.2
  have := h 1 0 (by ext b; simp [hU b])
  exact one_ne_zero this.1

/-! ### `sinh (t B) = m B`, one function of `t` and `δ` for every hinge -/

/-- The model: `K² = δ`. -/
def K (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; δ, 0]

/-- `m = σ(t, δ)`: `sinh (√δ t)/√δ` for `δ > 0`, `sin (√-δ t)/√-δ` for `δ < 0`, `t` for `δ = 0`, written as one function. -/
noncomputable def σ (x : ℝ × ℝ) : ℝ := (exp (x.1 • K x.2) 0 1 - exp (-x.1 • K x.2) 0 1) / 2

theorem K_sq (δ : ℝ) : K δ ^ 2 = δ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [K, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem K_cube (δ : ℝ) : K δ ^ 3 = δ • K δ := by rw [pow_succ, K_sq, smul_mul_assoc, one_mul]

/-- The coefficients of the odd part of the exponential. -/
noncomputable def co (t δ : ℝ) (n : ℕ) : ℝ := if Odd n then 2 * ((n ! : ℝ)⁻¹ * t ^ n * δ ^ (n / 2)) else 0

theorem term {k : Type*} [Fintype k] [DecidableEq k] {B : Matrix k k ℝ} {δ : ℝ} (hB : B ^ 3 = δ • B) (t : ℝ) (n : ℕ) :
    ((n ! : ℝ)⁻¹) • (t • B) ^ n - ((n ! : ℝ)⁻¹) • (-t • B) ^ n = co t δ n • B := by
  have odd : ∀ j : ℕ, B ^ (2 * j + 1) = δ ^ j • B := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have : B ^ (2 * (j + 1) + 1) = B ^ (2 * j + 1) * B ^ 2 := by rw [← pow_add]; congr 1
      rw [this, ih, smul_mul_assoc, ← pow_succ', hB, smul_smul, pow_succ]
  rcases Nat.even_or_odd n with he | ho
  · have : ¬ Odd n := Nat.not_odd_iff_even.mpr he
    simp only [co, ite_eq_right this, zero_smul, _root_.smul_pow, he.neg_pow, sub_self]
  · obtain ⟨j, rfl⟩ := ho
    have hd : (2 * j + 1) / 2 = j := by omega
    have h1 : Odd (2 * j + 1) := ⟨j, rfl⟩
    simp only [co, ite_eq_left h1, hd, _root_.smul_pow, h1.neg_pow, odd, smul_smul, ← sub_smul]
    congr 1; ring

/-- The exponential's series, entry by entry. -/
theorem exp_entry {k : Type*} [Fintype k] [DecidableEq k] (C : Matrix k k ℝ) (i j : k) :
    HasSum (fun n : ℕ => (((n ! : ℝ)⁻¹) • C ^ n) i j) (exp C i j) :=
  Pi.hasSum.mp (Pi.hasSum.mp (exp_series_hasSum_exp' (𝕂 := ℝ) C) i) j

theorem odd_sum {k : Type*} [Fintype k] [DecidableEq k] {B : Matrix k k ℝ} {δ : ℝ} (hB : B ^ 3 = δ • B) (t : ℝ) (i j : k) :
    HasSum (fun n => co t δ n * B i j) (exp (t • B) i j - exp (-t • B) i j) := by
  refine ((exp_entry (t • B) i j).sub (exp_entry (-t • B) i j)).congr_fun ?_
  intro n
  have := congrFun (congrFun (term hB t n) i) j
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
  exact this.symm

/-- For every `B` with `B³ = δ B`: `½ (exp (tB) - exp (-tB)) = σ(t, δ) B`, the same `σ` for all of them. -/
theorem sinh_eq {k : Type*} [Fintype k] [DecidableEq k] {B : Matrix k k ℝ} {δ : ℝ} (hB : B ^ 3 = δ • B) (t : ℝ) (i j : k) :
    exp (t • B) i j - exp (-t • B) i j = 2 * σ (t, δ) * B i j := by
  have h01 : HasSum (co t δ) (2 * σ (t, δ)) := by
    have := odd_sum (K_cube δ) t 0 1
    have e : (K δ) 0 1 = 1 := by simp [K]
    simp only [e, mul_one] at this
    have e2 : 2 * σ (t, δ) = exp (t • K δ) 0 1 - exp (-t • K δ) 0 1 := by simp only [σ]; ring
    rw [e2]; exact this
  exact (odd_sum hB t i j).unique (h01.mul_right (B i j))

/-- At zero area `σ(t, 0) = t`. -/
theorem σ_zero (t : ℝ) : σ (t, 0) = t := by
  have hs : ∀ s : ℝ, exp (s • K 0) 0 1 = s := by
    intro s
    have h2 : (s • K 0) ^ 2 = 0 := by rw [_root_.smul_pow, K_sq]; simp
    have f : HasSum (fun n : ℕ => (((n ! : ℝ)⁻¹) • (s • K 0) ^ n) 0 1) (∑ n ∈ Finset.range 2, (((n ! : ℝ)⁻¹) • (s • K 0) ^ n) 0 1) := by
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      have h3 : 2 ≤ n := by simpa [Nat.succ_le_iff] using hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h3
      rw [pow_add, h2]; simp
    refine ((exp_entry (s • K 0) 0 1).unique f).trans ?_
    simp [Finset.sum_range_succ, K]
  simp only [σ, hs]; ring

/-- **A null hinge**: the holonomy determines `t`, and so `β`. -/
theorem null_unique {k : Type*} [Fintype k] [DecidableEq k] {B : Matrix k k ℝ} (h0 : B ≠ 0) (hB : B ^ 3 = 0) {t s : ℝ}
    (h : exp (t • B) = exp (s • B)) : t = s := by
  have hB' : B ^ 3 = (0 : ℝ) • B := by rw [hB, zero_smul]
  have hi : exp (-t • B) = exp (-s • B) := by
    rw [neg_smul, neg_smul, Matrix.exp_neg, Matrix.exp_neg, h]
  obtain ⟨i, j, hij⟩ : ∃ i j, B i j ≠ 0 := by
    by_contra hc
    exact h0 (by ext i j; by_contra hx; exact hc ⟨i, j, hx⟩)
  have h1 := sinh_eq hB' t i j
  rw [h, hi, sinh_eq hB' s i j, σ_zero, σ_zero] at h1
  have := mul_right_cancel₀ hij h1
  linarith

/-! ### Through zero area -/

theorem K_an (x : ℝ × ℝ) (c : ℝ) : AnalyticAt ℝ (fun x : ℝ × ℝ => (c * x.1) • K x.2) x := by
  have e : (fun x : ℝ × ℝ => (c * x.1) • K x.2) = fun x => (c * x.1) • !![0, 1; 0, 0] + (c * x.1 * x.2) • !![0, 0; 1, 0] := by
    funext x; ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  rw [e]
  have h1 : AnalyticAt ℝ (fun x : ℝ × ℝ => c * x.1) x := analyticAt_const.fun_mul analyticAt_fst
  exact (h1.fun_smul analyticAt_const).fun_add ((h1.fun_mul analyticAt_snd).fun_smul analyticAt_const)

theorem entry_an {k : Type*} [Fintype k] [DecidableEq k] (i j : k) (M : Matrix k k ℝ) : AnalyticAt ℝ (fun M : Matrix k k ℝ => M i j) M :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).analyticAt M

theorem σ_an (x : ℝ × ℝ) : AnalyticAt ℝ σ x := by
  have h : ∀ c : ℝ, AnalyticAt ℝ (fun x : ℝ × ℝ => exp ((c * x.1) • K x.2) 0 1) x := fun c =>
    (entry_an 0 1 _).comp_of_eq ((exp_analytic (𝕂 := ℝ) _).comp_of_eq (K_an x c) rfl) rfl
  have := ((h 1).fun_sub (h (-1))).fun_mul (analyticAt_const (v := (1 / 2 : ℝ)))
  convert this using 1
  funext y; simp only [σ, one_mul, neg_mul]; ring

/-- `t` is an analytic function of `m` and `δ` near `δ = 0`, whatever `t` is there. -/
theorem inverse_an (t₀ : ℝ) : ∃ g : ℝ × ℝ → ℝ, AnalyticAt ℝ g (t₀, 0) ∧ (∀ᶠ x in 𝓝 (t₀, (0 : ℝ)), g (σ x, x.2) = x.1) ∧
    ∀ᶠ y in 𝓝 (t₀, (0 : ℝ)), σ (g y, y.2) = y.1 := by
  obtain ⟨L, hL⟩ := (σ_an (t₀, 0)).differentiableAt
  have hL1 : L (1, 0) = 1 := by
    have h1 : HasDerivAt (fun t : ℝ => σ (t, 0)) (L (1, 0)) t₀ :=
      hL.comp_hasDerivAt_of_eq t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (0 : ℝ))) rfl
    have h2 : HasDerivAt (fun t : ℝ => σ (t, 0)) 1 t₀ := by simp only [σ_zero]; exact hasDerivAt_id t₀
    exact h1.unique h2
  have hLL : ∀ x : ℝ × ℝ, L x = x.1 + x.2 * L (0, 1) := by
    intro x
    have : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul, hL1]
    simp
  let F : ℝ × ℝ → ℝ × ℝ := fun x => (σ x, x.2)
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.equivOfInverse (L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ - (L (0, 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
    (by intro x; ext <;> simp only [ContinuousLinearMap.prod_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; rw [hLL x]; ring)
    (by intro x; ext <;> simp only [ContinuousLinearMap.prod_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; rw [hLL]; ring)
  have hF : HasFDerivAt F (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t₀, 0) := hL.prodMk hasFDerivAt_snd
  have hFa : ContDiffAt ℝ ⊤ F (t₀, 0) := ((σ_an _).prod analyticAt_snd).contDiffAt
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hF0 : F (t₀, 0) = (t₀, 0) := by simp [F, σ_zero]
  refine ⟨fun y => (hFa.localInverse hF hn y).1, ?_, ?_, ?_⟩
  · have := (hFa.to_localInverse hF hn).analyticAt
    rw [hF0] at this
    exact analyticAt_fst.comp_of_eq this rfl
  · filter_upwards [(hFa.hasStrictFDerivAt hF hn).eventually_left_inverse] with x hx
    exact congrArg Prod.fst hx
  · have hr := (hFa.hasStrictFDerivAt hF hn).eventually_right_inverse
    rw [hF0] at hr
    filter_upwards [hr] with y hy
    have hy' : F (hFa.localInverse hF hn y) = y := hy
    have h1 : σ (hFa.localInverse hF hn y) = y.1 := (Prod.ext_iff.mp hy').1
    have h2 : (hFa.localInverse hF hn y).2 = y.2 := (Prod.ext_iff.mp hy').2
    have e : ((hFa.localInverse hF hn y).1, y.2) = hFa.localInverse hF hn y := by rw [← h2]
    show σ ((hFa.localInverse hF hn y).1, y.2) = y.1
    rw [e]; exact h1

/-- **Across zero area.** Let the generator `B`, its number `δ` and the holonomy `H = exp (t B)` be given near a parameter `p₀` where the
area is zero (`δ p₀ = 0`) and `B` is not. If `B`, `δ`, `H` and the inverse of `H` are analytic at `p₀` and `t` is the branch that is
continuous there, then `t`, and with it `β = t/8`, is analytic at `p₀`. -/
theorem across_zero_area {E k : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype k] [DecidableEq k] {p₀ : E}
    {B H H' : E → Matrix k k ℝ} {δ t : E → ℝ}
    (hB : ∀ i j, AnalyticAt ℝ (fun p => B p i j) p₀) (hH : ∀ i j, AnalyticAt ℝ (fun p => H p i j) p₀)
    (hH' : ∀ i j, AnalyticAt ℝ (fun p => H' p i j) p₀) (hδ : AnalyticAt ℝ δ p₀)
    (h3 : ∀ᶠ p in 𝓝 p₀, B p ^ 3 = δ p • B p) (he : ∀ᶠ p in 𝓝 p₀, H p = exp (t p • B p)) (hinv : ∀ᶠ p in 𝓝 p₀, H' p = (H p)⁻¹)
    (h0 : δ p₀ = 0) (hB0 : B p₀ ≠ 0) (ht : ContinuousAt t p₀) : AnalyticAt ℝ t p₀ := by
  obtain ⟨i, j, hij⟩ : ∃ i j, B p₀ i j ≠ 0 := by
    by_contra hc
    exact hB0 (by ext i j; by_contra hx; exact hc ⟨i, j, hx⟩)
  obtain ⟨g, hg, hgi, _⟩ := inverse_an (t p₀)
  let m : E → ℝ := fun p => (H p i j - H' p i j) / (2 * B p i j)
  have hm : AnalyticAt ℝ m p₀ :=
    ((hH i j).fun_sub (hH' i j)).fun_div (analyticAt_const.fun_mul (hB i j)) (mul_ne_zero two_ne_zero hij)
  have hmσ : ∀ᶠ p in 𝓝 p₀, m p = σ (t p, δ p) := by
    filter_upwards [h3, he, hinv, (hB i j).continuousAt.eventually_ne hij] with p a1 a2 a3 a4
    have := sinh_eq a1 (t p) i j
    have e : exp (-t p • B p) = H' p := by rw [neg_smul, Matrix.exp_neg, a3, a2]
    rw [e, ← a2] at this
    simp only [m, this]; field_simp
  have hc : Tendsto (fun p => (t p, δ p)) (𝓝 p₀) (𝓝 (t p₀, 0)) := by
    have := ht.prodMk hδ.continuousAt
    rw [ContinuousAt, h0] at this; exact this
  have hm0 : m p₀ = t p₀ := by rw [hmσ.self_of_nhds, h0, σ_zero]
  have hga : AnalyticAt ℝ (fun p => g (m p, δ p)) p₀ := hg.comp_of_eq (hm.prod hδ) (by simp [hm0, h0])
  refine hga.congr ?_
  filter_upwards [hc.eventually hgi, hmσ] with p a1 a2
  rw [a2]; exact a1

/-! ### The same, for a hinge -/

section hinge
variable {m E : Type*} [Fintype m] [DecidableEq m] [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}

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

theorem exp_det_ne {k : Type*} [Fintype k] [DecidableEq k] (A : Matrix k k ℝ) : (exp A).det ≠ 0 := by
  have h : IsUnit (exp A) := Matrix.isUnit_exp A
  rw [Matrix.isUnit_iff_isUnit_det] at h
  exact h.ne_zero

/-- **A hinge whose area passes through zero.** Edge vectors `U`, `V` and holonomy `H = exp (t *(U ∧ V))`, all analytic in the parameters;
at `p₀` the triangle is a true one (`U`, `V` independent) with zero area. Then the branch of `t` that is continuous at `p₀` is analytic there. -/
theorem hinge_analytic {U V : E → Fin 4 → ℝ} {H : E → Matrix (Fin 4) (Fin 4) ℝ} {t : E → ℝ}
    (hU : ∀ i, AnalyticAt ℝ (fun p => U p i) p₀) (hV : ∀ i, AnalyticAt ℝ (fun p => V p i) p₀)
    (hH : ∀ i j, AnalyticAt ℝ (fun p => H p i j) p₀) (he : ∀ᶠ p in 𝓝 p₀, H p = exp (t p • gen (U p) (V p)))
    (hi : LinearIndependent ℝ ![U p₀, V p₀]) (h0 : gram (U p₀) (V p₀) = 0) (ht : ContinuousAt t p₀) : AnalyticAt ℝ t p₀ := by
  have hp : ∀ a b, AnalyticAt ℝ (fun x => p (U x) (V x) a b) p₀ := fun a b =>
    ((hU a).fun_mul (hV b)).fun_sub ((hU b).fun_mul (hV a))
  have hd : (H p₀).det ≠ 0 := by
    rw [he.self_of_nhds]; exact exp_det_ne _
  have hg : ∀ i j, AnalyticAt ℝ (fun x => gen (U x) (V x) i j) p₀ := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [gen] <;> first | exact analyticAt_const | exact hp _ _ | exact (hp _ _).fun_neg
  have h3 : ∀ᶠ x in 𝓝 p₀, gen (U x) (V x) ^ 3 = gram (U x) (V x) • gen (U x) (V x) := Eventually.of_forall fun x => gen_cube _ _
  have hv : ∀ᶠ x in 𝓝 p₀, (fun y => (H y)⁻¹) x = (H x)⁻¹ := Eventually.of_forall fun x => rfl
  suffices hD : AnalyticAt ℝ (fun x => gram (U x) (V x)) p₀ from
    across_zero_area (B := fun x => gen (U x) (V x)) (δ := fun x => gram (U x) (V x)) (H' := fun x => (H x)⁻¹) hg hH
      (fun i j => an_inv hH hd i j) hD h3 he hv h0 (gen_ne_zero hi) ht
  · have h2 : ∀ {x y : E → Fin 4 → ℝ}, (∀ i, AnalyticAt ℝ (fun p => x p i) p₀) → (∀ i, AnalyticAt ℝ (fun p => y p i) p₀) →
        AnalyticAt ℝ (fun p => eta (x p) (y p)) p₀ := fun hx hy =>
      ((((hx 0).fun_mul (hy 0)).fun_neg.fun_add ((hx 1).fun_mul (hy 1))).fun_add ((hx 2).fun_mul (hy 2))).fun_add ((hx 3).fun_mul (hy 3))
    exact ((h2 hU hU).fun_mul (h2 hV hV)).fun_sub ((h2 hU hV).fun_pow 2)

/-- Not an empty statement: the triangle with edges `(0,1,0,0)` and `(1,0,1+s,0)` is timelike for small `s < 0`, null at `s = 0` and spacelike
for `s > 0` (`gram = s (2 + s)`), and bent by any constant `t₀` it meets every hypothesis of `hinge_analytic` at `s = 0`. -/
theorem example_crosses (t₀ : ℝ) : ∃ (U V : ℝ → Fin 4 → ℝ) (H : ℝ → Matrix (Fin 4) (Fin 4) ℝ),
    (∀ i, AnalyticAt ℝ (fun s => U s i) 0) ∧ (∀ i, AnalyticAt ℝ (fun s => V s i) 0) ∧ (∀ i j, AnalyticAt ℝ (fun s => H s i j) 0) ∧
    (∀ s, H s = exp (t₀ • gen (U s) (V s))) ∧ LinearIndependent ℝ ![U 0, V 0] ∧ ∀ s, gram (U s) (V s) = s * (2 + s) := by
  refine ⟨fun _ => ![0, 1, 0, 0], fun s => ![1, 0, 1 + s, 0], fun s => exp (t₀ • gen ![0, 1, 0, 0] ![1, 0, 1 + s, 0]), ?_, ?_, ?_,
    fun _ => rfl, ?_, ?_⟩
  · intro i; exact analyticAt_const
  · intro i
    fin_cases i
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const.fun_add analyticAt_id
    · exact analyticAt_const
  · intro i j
    have e : (fun s : ℝ => t₀ • gen ![0, 1, 0, 0] ![1, 0, 1 + s, 0]) =
        fun s => t₀ • gen ![0, 1, 0, 0] ![1, 0, 1, 0] + s • (t₀ • gen ![0, 1, 0, 0] ![0, 0, 1, 0]) := by
      funext s; ext i j; fin_cases i <;> fin_cases j <;> simp [gen, p] <;> ring
    have h : AnalyticAt ℝ (fun s : ℝ => t₀ • gen ![0, 1, 0, 0] ![1, 0, 1 + s, 0]) 0 := by
      rw [e]; exact analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
    exact (entry_an i j _).comp_of_eq ((exp_analytic (𝕂 := ℝ) _).comp_of_eq h rfl) rfl
  · rw [LinearIndependent.pair_iff]
    intro a b hab
    have h0 := congrFun hab 0; have h1 := congrFun hab 1
    simp at h0 h1
    exact ⟨h1, h0⟩
  · intro s; simp [gram, eta]; ring

end hinge

/-! ### Why a triangle of zero area still counts -/

/-- `D = 16 A²` from the squared sides. -/
def D (p q r : ℝ) : ℝ := 2 * p * q + 2 * q * r + 2 * r * p - p ^ 2 - q ^ 2 - r ^ 2

/-- A null hinge has squared sides `x, x, 0`. Its `D` is zero, but `D` changes at the rate `4x` when the null side is stretched, and at the
rate zero for the other two: it enters the equation of its null edge and no other. -/
theorem null_hinge_counts (x : ℝ) : D x x 0 = 0 ∧ HasDerivAt (fun r => D x x r) (4 * x) 0 ∧ HasDerivAt (fun p => D p x 0) 0 x ∧
    HasDerivAt (fun q => D x q 0) 0 x := by
  have h : HasDerivAt (fun p : ℝ => -(p - x) ^ 2) 0 x := by
    have := (((hasDerivAt_id' x).sub_const x).fun_pow 2).fun_neg
    convert this using 1; simp
  refine ⟨by simp only [D]; ring, ?_, ?_, ?_⟩
  · have := ((hasDerivAt_id' (0 : ℝ)).const_mul (4 * x)).fun_sub ((hasDerivAt_id' (0 : ℝ)).fun_pow 2)
    convert this using 1
    · funext r; simp only [D]; ring
    · simp
  · convert h using 1; funext p; simp only [D]; ring
  · convert h using 1; funext p; simp only [D]; ring

/-! ### The holonomy of a null hinge is a null rotation -/

/-- The metric in a frame `l, k, u, w` with `l, k` null, `l·k = -1`, and `u, w` unit vectors; the hinge lies along `l` and `u`. -/
def J : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The null rotation about `l`, orthogonal to `u`. -/
noncomputable def N (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![1, s ^ 2 / 2, 0, s; 0, 1, 0, 0; 0, 0, 1, 0; 0, s, 0, 1]

/-- An isometry of determinant 1 that fixes a null hinge is a null rotation, for one number `s`. -/
theorem null_rotation (S : Matrix (Fin 4) (Fin 4) ℝ) (hl : ∀ i, S i 0 = (1 : Matrix (Fin 4) (Fin 4) ℝ) i 0)
    (hu : ∀ i, S i 2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) i 2) (hi : Sᵀ * J * S = J) (hd : S.det = 1) : ∃! s, S = N s := by
  have l0 := hl 0; have l1 := hl 1; have l2 := hl 2; have l3 := hl 3
  have u0 := hu 0; have u1 := hu 1; have u2 := hu 2; have u3 := hu 3
  simp at l0 l1 l2 l3 u0 u1 u2 u3
  have E : ∀ i j, (Sᵀ * J * S) i j = J i j := fun i j => by rw [hi]
  have e01 := E 0 1; have e03 := E 0 3; have e21 := E 2 1; have e23 := E 2 3; have e11 := E 1 1; have e33 := E 3 3; have e13 := E 1 3
  simp [J, Matrix.mul_apply, Fin.sum_univ_four, l0, l1, l2, l3, u0, u1, u2, u3] at e01 e03 e21 e23 e11 e33 e13
  have hdet : S 3 3 = 1 := by
    rw [det_succ_row_zero] at hd
    simp [Fin.sum_univ_four, det_fin_three, submatrix_apply, Fin.succAbove, l0, l1, l2, l3, u0, u1, u2, u3, e01, e03, e21, e23] at hd
    linarith
  refine ⟨S 3 1, ?_, ?_⟩
  · rw [hdet, e01, e03, e21, e23] at e13
    rw [e01, e21] at e11
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, l0, l1, l2, l3, u0, u1, u2, u3, e01, e03, e21, e23, hdet] <;> nlinarith [e11, e13, e01, e03]
  · intro s hs
    have := congrFun (congrFun hs 3) 1
    simp [N] at this; exact this.symm

/-- The generator of those null rotations. -/
def G : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0]

/-- The null rotation `N s` is `exp (s G)`. -/
theorem N_eq_exp (s : ℝ) : N s = exp (s • G) := by
  have h3 : (s • G) ^ 3 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  ext i j
  have f : HasSum (fun n : ℕ => (((n ! : ℝ)⁻¹) • (s • G) ^ n) i j) (∑ n ∈ Finset.range 3, (((n ! : ℝ)⁻¹) • (s • G) ^ n) i j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    have h4 : 3 ≤ n := by simpa [Nat.succ_le_iff] using hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h4
    rw [pow_add, h3]; simp
  refine Eq.trans ?_ ((exp_entry (s • G) i j).unique f).symm
  fin_cases i <;> fin_cases j <;>
    simp [Finset.sum_range_succ, N, G, pow_succ, Matrix.mul_apply, Fin.sum_univ_four, Nat.factorial]
  ring

end ZeroArea

#print axioms ZeroArea.gen_lorentz
#print axioms ZeroArea.gen_cube
#print axioms ZeroArea.gen_ne_zero
#print axioms ZeroArea.null_unique
#print axioms ZeroArea.across_zero_area
#print axioms ZeroArea.null_rotation
#print axioms ZeroArea.hinge_analytic
#print axioms ZeroArea.null_hinge_counts
#print axioms ZeroArea.N_eq_exp
#print axioms ZeroArea.gen_fixes
#print axioms ZeroArea.example_crosses
