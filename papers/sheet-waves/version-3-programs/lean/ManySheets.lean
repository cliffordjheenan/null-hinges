import Mathlib

/-!
Theorem 5 (c) and (d) of "Exact gravitational waves in Regge calculus from the finite-element Laplace equation" (version 3), section 3.6: the part about
the matrix `M(u)` alone. Sheet 0 here is the paper's sheet `m`, the first with `Q ≠ 0`; below it `M = 1`.
`pos Q n` is `M` at the sheet `n` and `vel Q n` is `dM/du` in the slab above it, so in that slab `M = pos Q n + u • vel Q n`, `0 ≤ u ≤ 1`.
-/

open Matrix Set

namespace ManySheets

/-- Two by two real matrices. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- `M` at the sheet `n` and `dM/du` just above it: `M` moves on with `dM/du`, which then increases by `Q M`. -/
def state (Q : ℕ → Mat) : ℕ → Mat × Mat
  | 0 => (1, Q 0)
  | n + 1 => ((state Q n).1 + (state Q n).2, (state Q n).2 + Q (n + 1) * ((state Q n).1 + (state Q n).2))
def pos (Q : ℕ → Mat) (n : ℕ) : Mat := (state Q n).1
def vel (Q : ℕ → Mat) (n : ℕ) : Mat := (state Q n).2

/-- For a symmetric matrix `S`, `4 det S ≤ (tr S)²`. -/
theorem four_det_le (S : Mat) (h : Sᵀ = S) : 4 * S.det ≤ S.trace ^ 2 := by
  have h1 : S 1 0 = S 0 1 := congrFun (congrFun h 0) 1
  rw [det_fin_two, trace_fin_two, h1]
  nlinarith [sq_nonneg (S 0 0 - S 1 1), sq_nonneg (S 0 1)]

/-- In a slab: where `1 + u T + u² D` is positive on an interval and `4 D ≤ T²`, its square root is concave there. -/
theorem root_concave {T D : ℝ} (h : 4 * D ≤ T ^ 2) {I : Set ℝ} (hI : Convex ℝ I) (hp : ∀ u ∈ I, 0 < 1 + u * T + u ^ 2 * D) :
    ConcaveOn ℝ I fun u => √(1 + u * T + u ^ 2 * D) := by
  refine ⟨hI, fun x hx y hy a b ha hb hab => ?_⟩
  have fx := hp x hx
  have fy := hp y hy
  -- the polar form is positive, since it cannot vanish between `x` and `y`
  have key : ∀ z ∈ I, 1 + (x + z) * T / 2 + x * z * D ≠ 0 := fun z hz h0 => by
    have fz := hp z hz
    have : (1 + (x + z) * T / 2 + x * z * D) ^ 2 - (1 + x * T + x ^ 2 * D) * (1 + z * T + z ^ 2 * D)
        = (x - z) ^ 2 * (T ^ 2 - 4 * D) / 4 := by ring
    rw [h0] at this
    nlinarith [mul_pos fx fz, mul_nonneg (sq_nonneg (x - z)) (sub_nonneg.mpr h)]
  have B : 0 < 1 + (x + y) * T / 2 + x * y * D := by
    by_contra hB
    push Not at hB
    have c : ContinuousOn (fun z => 1 + (x + z) * T / 2 + x * z * D) (uIcc x y) := by fun_prop
    have m : (0 : ℝ) ∈ uIcc (1 + (x + x) * T / 2 + x * x * D) (1 + (x + y) * T / 2 + x * y * D) := by
      rw [mem_uIcc]; right; exact ⟨hB, by nlinarith⟩
    obtain ⟨z, hz, h0⟩ := intermediate_value_uIcc c m
    exact key z (hI.ordConnected.uIcc_subset hx hy hz) h0
  simp only [smul_eq_mul]
  set p := √(1 + x * T + x ^ 2 * D)
  set r := √(1 + y * T + y ^ 2 * D)
  have p2 : p ^ 2 = 1 + x * T + x ^ 2 * D := Real.sq_sqrt fx.le
  have r2 : r ^ 2 = 1 + y * T + y ^ 2 * D := Real.sq_sqrt fy.le
  have pr : p * r ≤ 1 + (x + y) * T / 2 + x * y * D := by
    apply le_of_sq_le_sq _ B.le
    rw [mul_pow, p2, r2]
    nlinarith [mul_nonneg (sq_nonneg (x - y)) (sub_nonneg.mpr h)]
  apply Real.le_sqrt_of_sq_le
  obtain rfl : b = 1 - a := by linarith
  have e : (a * p + (1 - a) * r) ^ 2 = a ^ 2 * (1 + x * T + x ^ 2 * D) + (1 - a) ^ 2 * (1 + y * T + y ^ 2 * D) + 2 * (a * (1 - a) * (p * r)) := by
    rw [← p2, ← r2]; ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left pr (mul_nonneg ha hb)]

/-- The coefficient of `u` in `det (M + u V)`. -/
def der (M V : Mat) : ℝ := M 0 0 * V 1 1 + M 1 1 * V 0 0 - M 0 1 * V 1 0 - M 1 0 * V 0 1

theorem det_slab (M V : Mat) (u : ℝ) : (M + u • V).det = M.det + u * der M V + u ^ 2 * V.det := by
  simp only [det_fin_two, der, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- `(dM/du) M⁻¹` is symmetric, written without the inverse. -/
def Sym (M V : Mat) : Prop := M 0 0 * V 0 1 + M 1 0 * V 1 1 = V 0 0 * M 0 1 + V 1 0 * M 1 1

theorem sym_state {Q : ℕ → Mat} (hs : ∀ n, (Q n)ᵀ = Q n) (n : ℕ) : Sym (pos Q n) (vel Q n) := by
  have q : ∀ n, Q n 1 0 = Q n 0 1 := fun n => congrFun (congrFun (hs n) 0) 1
  induction n with
  | zero => simp [Sym, pos, vel, state, q]
  | succ n ih =>
    simp only [Sym, pos, vel, state, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, q] at ih ⊢
    linear_combination ih

theorem disc {M V : Mat} (h : Sym M V) : 4 * M.det * V.det ≤ der M V ^ 2 := by
  simp only [Sym, det_fin_two, der] at *
  have e : (M 0 0 * V 1 1 + M 1 1 * V 0 0 - M 0 1 * V 1 0 - M 1 0 * V 0 1) ^ 2
      - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (V 0 0 * V 1 1 - V 0 1 * V 1 0)
      = (V 0 0 * M 1 1 - V 0 1 * M 1 0 + V 1 0 * M 0 1 - V 1 1 * M 0 0) ^ 2 + 4 * (V 0 1 * M 0 0 - V 0 0 * M 0 1) ^ 2 := by
    linear_combination (-4 * (V 0 1 * M 0 0 - V 0 0 * M 0 1)) * h
  have := sq_nonneg (V 0 0 * M 1 1 - V 0 1 * M 1 0 + V 1 0 * M 0 1 - V 1 1 * M 0 0)
  have := sq_nonneg (V 0 1 * M 0 0 - V 0 0 * M 0 1)
  linarith

/-- Across a sheet with `tr Q = 0` the slope of the determinant does not jump. -/
theorem der_step {Q : ℕ → Mat} (ht : ∀ n, (Q n).trace = 0) (n : ℕ) :
    der (pos Q (n + 1)) (vel Q (n + 1)) = der (pos Q n) (vel Q n) + 2 * (vel Q n).det := by
  have t := ht (n + 1)
  rw [trace_fin_two] at t
  simp only [pos, vel, state, der, det_fin_two, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (((state Q n).1 0 0 + (state Q n).2 0 0) * ((state Q n).1 1 1 + (state Q n).2 1 1)
    - ((state Q n).1 0 1 + (state Q n).2 0 1) * ((state Q n).1 1 0 + (state Q n).2 1 0)) * t

theorem det_step (Q : ℕ → Mat) (n : ℕ) :
    (pos Q (n + 1)).det = (pos Q n).det + der (pos Q n) (vel Q n) + (vel Q n).det := by
  have := det_slab (pos Q n) (vel Q n) 1
  simpa [pos, vel, state] using this

/-- The root of the determinant stays below its tangent as long as the determinant has no zero. -/
theorem below_tangent {a d e U : ℝ} (ha : 0 < a) (hd : 4 * a * e ≤ d ^ 2) (hU : 0 ≤ U) (h0 : ∀ u ∈ Icc 0 U, a + u * d + u ^ 2 * e ≠ 0) :
    0 < a + U * d + U ^ 2 * e ∧ √(a + U * d + U ^ 2 * e) ≤ √a + U * (d / (2 * √a)) := by
  have f : ∀ u ∈ Icc 0 U, 0 < a + u * d + u ^ 2 * e := fun u hu => by
    by_contra hc
    push Not at hc
    have c : ContinuousOn (fun u => a + u * d + u ^ 2 * e) (Icc 0 u) := by fun_prop
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hu.1 c ⟨hc, by simpa using ha.le⟩
    exact h0 z ⟨hz.1, hz.2.trans hu.2⟩ hz0
  have s : 0 < √a := Real.sqrt_pos.mpr ha
  have s2 : √a ^ 2 = a := Real.sq_sqrt ha.le
  have g : ∀ u, a + u * d + u ^ 2 * e ≤ (√a + u * (d / (2 * √a))) ^ 2 := fun u => by
    have : (√a + u * (d / (2 * √a))) ^ 2 = a + u * d + u ^ 2 * (d ^ 2 / (4 * a)) := by
      field_simp
      rw [s2]; ring
    rw [this]
    have : e ≤ d ^ 2 / (4 * a) := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg u)]
  have P : 0 < √a + U * (d / (2 * √a)) := by
    by_contra hc
    push Not at hc
    have c : ContinuousOn (fun u => √a + u * (d / (2 * √a))) (Icc 0 U) := by fun_prop
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hU c ⟨hc, by simp⟩
    have h1 := g z
    have h2 := f z hz
    simp only at hz0
    rw [hz0] at h1
    linarith
  exact ⟨f U ⟨hU, le_rfl⟩, Real.sqrt_le_iff.mpr ⟨P.le, g U⟩⟩

/-- Theorem 5 (d), for the matrix. Every `Q n` is symmetric with trace zero, and `det (Q 0) = -q²` with `q > 0`. Then the determinant of `M` is zero at a
distance `n + u` from the sheet 0 that is at most the larger of `1/q` and `1/q²`, whatever the later sheets are. -/
theorem focus {Q : ℕ → Mat} (hs : ∀ n, (Q n)ᵀ = Q n) (ht : ∀ n, (Q n).trace = 0) {q : ℝ} (hq : 0 < q) (hd : (Q 0).det = -q ^ 2) :
    ∃ n : ℕ, ∃ u ∈ Icc (0 : ℝ) 1, (pos Q n + u • vel Q n).det = 0 ∧ (n : ℝ) + u ≤ max (1 / q) (1 / q ^ 2) := by
  have a0 : (pos Q 0).det = 1 := by simp [pos, state]
  have d0 : der (pos Q 0) (vel Q 0) = 0 := by
    have := ht 0
    rw [trace_fin_two] at this
    simp [der, pos, vel, state]; linarith
  have e0 : (vel Q 0).det = -q ^ 2 := by simpa [vel, state] using hd
  rcases le_or_gt 1 q with h1 | h1
  · refine ⟨0, 1 / q, ⟨by positivity, by rw [div_le_one hq]; exact h1⟩, ?_, by simp⟩
    rw [det_slab, a0, d0, e0]; field_simp; ring
  by_contra hcon
  push Not at hcon
  have q2 : q ^ 2 < 1 := by nlinarith
  have q2p : 0 < q ^ 2 := by positivity
  have hB : 1 ≤ 1 / q ^ 2 := by rw [le_div_iff₀ q2p]; linarith
  have no : ∀ (n : ℕ) (U : ℝ), U ≤ 1 → (n : ℝ) + U ≤ 1 / q ^ 2 → ∀ u ∈ Icc 0 U,
      (pos Q n).det + u * der (pos Q n) (vel Q n) + u ^ 2 * (vel Q n).det ≠ 0 := fun n U hU hn u hu h0 => by
    have := hcon n u ⟨hu.1, hu.2.trans hU⟩ (by rw [det_slab]; exact h0)
    have := this.trans_le' (le_max_right _ _)
    linarith [hu.2]
  set s := √(1 - q ^ 2) with hsd
  have s2 : s ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by linarith)
  have sp : 0 < s := Real.sqrt_pos.mpr (by linarith)
  set k := q ^ 2 / s with hk
  have kp : 0 < k := by positivity
  -- at the sheet `n + 1`: the root is below the tangent line taken just before the sheet 1, and its slope is below that line's
  have inv : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ 1 / q ^ 2 → 0 < (pos Q (n + 1)).det ∧ √(pos Q (n + 1)).det ≤ s - n * k ∧
      der (pos Q (n + 1)) (vel Q (n + 1)) ≤ -2 * k * √(pos Q (n + 1)).det := by
    intro n
    induction n with
    | zero =>
      intro _
      have a1 : (pos Q (0 + 1)).det = 1 - q ^ 2 := by rw [det_step, a0, d0, e0]; ring
      have d1 : der (pos Q (0 + 1)) (vel Q (0 + 1)) = -2 * q ^ 2 := by rw [der_step ht, d0, e0]; ring
      rw [a1, d1, ← hsd]
      refine ⟨by linarith, by simp, le_of_eq ?_⟩
      rw [hk]; field_simp
    | succ n ih =>
      intro hn
      push_cast at hn ih
      obtain ⟨ap, ab, ad⟩ := ih (by linarith)
      obtain ⟨b1, b2⟩ := below_tangent ap (disc (sym_state hs (n + 1))) zero_le_one (no (n + 1) 1 le_rfl (by push_cast; linarith))
      simp only [one_mul, one_pow] at b1 b2
      rw [← det_step] at b1 b2
      have st := det_step Q (n + 1)
      have dt := der_step ht (n + 1)
      set r := √(pos Q (n + 1)).det
      have rp : 0 < r := Real.sqrt_pos.mpr ap
      have r2 : r ^ 2 = (pos Q (n + 1)).det := Real.sq_sqrt ap.le
      set t := √(pos Q (n + 1 + 1)).det
      have tp : 0 < t := Real.sqrt_pos.mpr b1
      have t2 : t ^ 2 = (pos Q (n + 1 + 1)).det := Real.sq_sqrt b1.le
      set d := der (pos Q (n + 1)) (vel Q (n + 1))
      have dk : d / (2 * r) ≤ -k := by rw [div_le_iff₀ (by positivity)]; linarith
      refine ⟨b1, by push_cast; linarith, ?_⟩
      have h3 : 2 * r * (t - r) ≤ d := by
        have : (t - r) ≤ d / (2 * r) := by linarith
        rw [le_div_iff₀ (by positivity)] at this; linarith
      have h4 : der (pos Q (n + 1 + 1)) (vel Q (n + 1 + 1)) = 2 * t ^ 2 - 2 * r ^ 2 - d := by rw [dt, t2, r2, st]; ring
      have h5 : (2 * t ^ 2 - 2 * r ^ 2 - d) * r ≤ d * t := by nlinarith
      have h6 : d * t ≤ (-2 * k * t) * r := by nlinarith
      rw [h4]
      exact le_of_mul_le_mul_right (h5.trans h6) rp
  -- the slab that contains `1/q²`
  obtain ⟨N, hN⟩ : ∃ N, ⌊1 / q ^ 2⌋₊ = N + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.mpr hB).ne'
  have l1 : ((N + 1 : ℕ) : ℝ) ≤ 1 / q ^ 2 := hN ▸ Nat.floor_le (by positivity)
  have l2 : 1 / q ^ 2 < ((N + 1 : ℕ) : ℝ) + 1 := hN ▸ Nat.lt_floor_add_one _
  obtain ⟨ap, ab, ad⟩ := inv N l1
  set U := 1 / q ^ 2 - ((N + 1 : ℕ) : ℝ) with hU
  have U0 : 0 ≤ U := by linarith
  obtain ⟨b1, b2⟩ := below_tangent ap (disc (sym_state hs (N + 1))) U0 (no (N + 1) U (by linarith) (by linarith))
  have rp : 0 < √(pos Q (N + 1)).det := Real.sqrt_pos.mpr ap
  have dk : der (pos Q (N + 1)) (vel Q (N + 1)) / (2 * √(pos Q (N + 1)).det) ≤ -k := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have last : s - (1 / q ^ 2 - 1) * k = 0 := by
    rw [hk]; field_simp; rw [s2]; ring
  have := Real.sqrt_pos.mpr b1
  have m1 := mul_le_mul_of_nonneg_left dk U0
  have : (N : ℝ) * k + U * k = (1 / q ^ 2 - 1) * k := by rw [hU]; push_cast; ring
  linarith

/-- The hypotheses can be met, and the bound `1/q²` is reached: `q = 3/5`, the second sheet `diag(-15/16, 15/16)`, no wave after it. `M` is zero at
`25/9 = 1/q²`, and `det M` is not zero before. -/
noncomputable def sharp : ℕ → Mat
  | 0 => !![3 / 5, 0; 0, -3 / 5]
  | 1 => !![-15 / 16, 0; 0, 15 / 16]
  | _ => 0

theorem sharp_ok : (∀ n, (sharp n)ᵀ = sharp n) ∧ (∀ n, (sharp n).trace = 0) ∧ (sharp 0).det = -(3 / 5 : ℝ) ^ 2 := by
  refine ⟨fun n => ?_, fun n => ?_, ?_⟩
  · match n with
    | 0 | 1 => ext i j; fin_cases i <;> fin_cases j <;> simp [sharp]
    | n + 2 => simp [sharp]
  · match n with
    | 0 | 1 => simp [sharp, trace_fin_two]; norm_num
    | n + 2 => simp [sharp]
  · simp [sharp, det_fin_two]; norm_num

theorem sharp_values : pos sharp 1 = !![8 / 5, 0; 0, 2 / 5] ∧ vel sharp 1 = !![-9 / 10, 0; 0, -9 / 40] ∧
    pos sharp 2 = !![7 / 10, 0; 0, 7 / 40] ∧ vel sharp 2 = !![-9 / 10, 0; 0, -9 / 40] := by
  have p1 : pos sharp 1 = !![8 / 5, 0; 0, 2 / 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pos, state, sharp] <;> norm_num
  have v1 : vel sharp 1 = !![-9 / 10, 0; 0, -9 / 40] := by
    have : vel sharp 1 = sharp 0 + sharp 1 * pos sharp 1 := rfl
    rw [this, p1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sharp] <;> norm_num
  have p2 : pos sharp 2 = !![7 / 10, 0; 0, 7 / 40] := by
    have : pos sharp 2 = pos sharp 1 + vel sharp 1 := rfl
    rw [this, p1, v1]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have v2 : vel sharp 2 = !![-9 / 10, 0; 0, -9 / 40] := by
    have : vel sharp 2 = vel sharp 1 + sharp 2 * pos sharp 2 := rfl
    rw [this, v1]; simp [sharp]
  exact ⟨p1, v1, p2, v2⟩

theorem sharp_first {n : ℕ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h : (pos sharp n + u • vel sharp n).det = 0) : 25 / 9 ≤ (n : ℝ) + u := by
  match n with
  | 0 =>
    exfalso
    simp [pos, vel, state, sharp, det_fin_two] at h
    rcases h with h | h <;> linarith [hu.1, hu.2]
  | 1 =>
    exfalso
    have e : (pos sharp 1 + u • vel sharp 1).det = (1 - u * (9 / 16)) ^ 2 * (16 / 25) := by
      rw [sharp_values.1, sharp_values.2.1]; simp [det_fin_two]; ring
    rw [e] at h
    have : 0 < 1 - u * (9 / 16) := by linarith [hu.2]
    have : 0 < (1 - u * (9 / 16)) ^ 2 * (16 / 25) := by positivity
    linarith
  | 2 =>
    have e : (pos sharp 2 + u • vel sharp 2).det = (7 / 16 - u * (9 / 16)) ^ 2 * (16 / 25) := by
      rw [sharp_values.2.2.1, sharp_values.2.2.2]; simp [det_fin_two]; ring
    rw [e] at h
    have : (7 / 16 - u * (9 / 16)) ^ 2 = 0 := by linarith
    have : 7 / 16 - u * (9 / 16) = 0 := pow_eq_zero_iff two_ne_zero |>.mp this
    push_cast; linarith
  | n + 3 =>
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast; linarith [hu.1]

end ManySheets

#print axioms ManySheets.four_det_le
#print axioms ManySheets.root_concave
#print axioms ManySheets.focus
#print axioms ManySheets.sharp_ok
#print axioms ManySheets.sharp_first
