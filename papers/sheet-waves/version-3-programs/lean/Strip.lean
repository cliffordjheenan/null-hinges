import Mathlib

/-!
Section 3.6 of "Exact gravitational waves in Regge calculus from the finite-element Laplace equation" (version 3): the width of the strip of light at
the focus, for one plane wave on the lattice of equilateral triangles of side 1.

`(a, b)` is the unit vector along which the wave stretches, `a = cos χ`, `b = sin χ`, and the matrix is `q (a² - b², 2ab; 2ab, b² - a²)`: trace zero,
eigenvalue `q` along `(a, b)` and `-q` across it, along `(-b, a)`. A triangle has the centroid `(x, y)` and the corners `(x, y) + σ w k`; `σ = 1` for one
orientation and `σ = -1` for the other. `s` is the root of 3.
-/

namespace Strip

/-- The corners of a triangle of side 1 with a side along the first axis, seen from its centroid; `s = √3`. -/
noncomputable def w (s : ℝ) : Fin 3 → ℝ × ℝ := ![(0, s / 3), (-1 / 2, -s / 6), (1 / 2, -s / 6)]

/-- The quadratic function `(1/2) z · Q z`. -/
noncomputable def phi (q a b : ℝ) (z : ℝ × ℝ) : ℝ := q / 2 * ((a ^ 2 - b ^ 2) * z.1 ^ 2 + 4 * a * b * z.1 * z.2 + (b ^ 2 - a ^ 2) * z.2 ^ 2)

/-- Half the width: `(1/√3) (cos (60° - χ) + (1/2) cos 3χ)`, with `cos (60° - χ) = a/2 + √3 b/2` and `cos 3χ = a³ - 3ab²`. -/
noncomputable def half (s a b : ℝ) : ℝ := s / 3 * (a / 2 + s * b / 2 + (a ^ 3 - 3 * a * b ^ 2) / 2)

/-- The slope. If `g` has the differences of `phi` between the corners, it is `Q (x, y)` plus or minus one vector that is the same for all triangles. -/
theorem slope {s : ℝ} (hs : s ^ 2 = 3) (q a b x y : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (g : ℝ × ℝ)
    (hg : ∀ j k, g.1 * (σ * (w s j).1 - σ * (w s k).1) + g.2 * (σ * (w s j).2 - σ * (w s k).2)
      = phi q a b (x + σ * (w s j).1, y + σ * (w s j).2) - phi q a b (x + σ * (w s k).1, y + σ * (w s k).2)) :
    g.1 = q * ((a ^ 2 - b ^ 2) * x + 2 * a * b * y - σ * (s / 6) * (2 * a * b)) ∧
    g.2 = q * (2 * a * b * x + (b ^ 2 - a ^ 2) * y - σ * (s / 6) * (a ^ 2 - b ^ 2)) := by
  have h1 := hg 2 1
  have h2 := hg 0 1
  simp [w, phi] at h1 h2
  have s0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have g1 : g.1 = q * ((a ^ 2 - b ^ 2) * x + 2 * a * b * y - σ * (s / 6) * (2 * a * b)) := by
    rcases hσ with rfl | rfl <;> linarith
  refine ⟨g1, ?_⟩
  rw [g1] at h2
  apply mul_left_cancel₀ s0
  rcases hσ with rfl | rfl
  · linear_combination 2 * h2 + (q * (a ^ 2 - b ^ 2) / 12) * hs
  · linear_combination -2 * h2 - (q * (a ^ 2 - b ^ 2) / 12) * hs

/-- At `u' = 1/q` the place across the line does not depend on where the triangle is, nor on `q`: the triangle is only shifted. -/
theorem across {s : ℝ} (hs : s ^ 2 = 3) {q a b : ℝ} (hq : q ≠ 0) (hn : a ^ 2 + b ^ 2 = 1) (x y : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (g : ℝ × ℝ)
    (hg : ∀ j k, g.1 * (σ * (w s j).1 - σ * (w s k).1) + g.2 * (σ * (w s j).2 - σ * (w s k).2)
      = phi q a b (x + σ * (w s j).1, y + σ * (w s j).2) - phi q a b (x + σ * (w s k).1, y + σ * (w s k).2)) (z : ℝ × ℝ) :
    -b * (x + z.1 + 1 / q * g.1) + a * (y + z.2 + 1 / q * g.2) = -b * z.1 + a * z.2 - σ * (s / 6) * (a ^ 3 - 3 * a * b ^ 2) := by
  obtain ⟨g1, g2⟩ := slope hs q a b x y hσ g hg
  rw [g1, g2]
  field_simp
  linear_combination (6 * b * x - 6 * a * y) * hn

/-- The strip. For `0 ≤ χ ≤ 30°` every corner of every triangle arrives within `half` of the line, and one corner of each triangle arrives at that
distance: at `-half` for one orientation, at `half` for the other. So the width is `2 half`. -/
theorem strip {s : ℝ} (s0 : 0 < s) (hs : s ^ 2 = 3) {q a b : ℝ} (hq : q ≠ 0) (hn : a ^ 2 + b ^ 2 = 1) (hb : 0 ≤ b) (hab : s * b ≤ a) (x y : ℝ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (g : ℝ × ℝ)
    (hg : ∀ j k, g.1 * (σ * (w s j).1 - σ * (w s k).1) + g.2 * (σ * (w s j).2 - σ * (w s k).2)
      = phi q a b (x + σ * (w s j).1, y + σ * (w s j).2) - phi q a b (x + σ * (w s k).1, y + σ * (w s k).2)) :
    (∀ k, |-b * (x + σ * (w s k).1 + 1 / q * g.1) + a * (y + σ * (w s k).2 + 1 / q * g.2)| ≤ half s a b) ∧
    -b * (x + σ * (w s 2).1 + 1 / q * g.1) + a * (y + σ * (w s 2).2 + 1 / q * g.2) = -σ * half s a b := by
  have h := fun z => across hs hq hn x y hσ g hg z
  have a0 : 0 ≤ a := (mul_nonneg s0.le hb).trans hab
  have s1 : 1 ≤ s := by nlinarith
  have ba : b ≤ a := by nlinarith
  -- `cos (60° - χ) + cos 3χ - cos χ = 2 sin (30° + 2χ) sin (30° - χ)`
  have key : a ≤ s * b + 2 * (a ^ 3 - 3 * a * b ^ 2) := by
    have p : 0 ≤ ((a ^ 2 - b ^ 2) / 2 + s * a * b) * (a - s * b) :=
      mul_nonneg (by nlinarith [mul_nonneg (mul_nonneg s0.le a0) hb]) (by linarith)
    have e : a / 2 + s * b / 2 + (a ^ 3 - 3 * a * b ^ 2) - a = ((a ^ 2 - b ^ 2) / 2 + s * a * b) * (a - s * b) := by
      linear_combination (a * b ^ 2) * hs + (a / 2 - s * b / 2) * hn
    linarith
  have key' := mul_le_mul_of_nonneg_left key s0.le
  have sa := mul_nonneg s0.le a0
  have hT : 0 ≤ s * (a ^ 3 - 3 * a * b ^ 2) := by
    have : 0 ≤ a ^ 2 - 3 * b ^ 2 := by nlinarith [mul_nonneg s0.le hb]
    have := mul_nonneg s0.le (mul_nonneg a0 this)
    linarith
  have hh : half s a b = s * a / 6 + b / 2 + s * (a ^ 3 - 3 * a * b ^ 2) / 6 := by
    rw [half]; linear_combination (b / 6) * hs
  have hb' : s * (s * b) = 3 * b := by linear_combination b * hs
  refine ⟨fun k => ?_, ?_⟩
  · rw [show x + σ * (w s k).1 + 1 / q * g.1 = x + (σ * (w s k).1, σ * (w s k).2).1 + 1 / q * g.1 from rfl,
      show y + σ * (w s k).2 + 1 / q * g.2 = y + (σ * (w s k).1, σ * (w s k).2).2 + 1 / q * g.2 from rfl, h, hh, abs_le]
    rcases hσ with rfl | rfl <;> fin_cases k <;> simp [w] <;> constructor <;> linarith
  · rw [show x + σ * (w s 2).1 + 1 / q * g.1 = x + (σ * (w s 2).1, σ * (w s 2).2).1 + 1 / q * g.1 from rfl,
      show y + σ * (w s 2).2 + 1 / q * g.2 = y + (σ * (w s 2).1, σ * (w s 2).2).2 + 1 / q * g.2 from rfl, h, hh]
    simp [w]; ring

/-- The width as a function of one number, `c = cos (60° - χ)`: `2 half = (5c - 4c³)/√3`. -/
theorem width_eq {s a b : ℝ} (hs : s ^ 2 = 3) (hn : a ^ 2 + b ^ 2 = 1) :
    2 * half s a b = s / 3 * (5 * (a / 2 + s * b / 2) - 4 * (a / 2 + s * b / 2) ^ 3) := by
  rw [half]
  linear_combination (s * a * b ^ 2 / 2 + s ^ 2 * b ^ 3 / 6) * hs + (s * a / 2 + s ^ 2 * b / 2) * hn

/-- For `cos 60° ≤ c ≤ cos 30°` the width is between 1 and `5√5/9`; it is 1 at `c = √3/2` and `5√5/9` at `c = √15/6`, that is `c² = 5/12`. -/
theorem range {c : ℝ} (h0 : 1 / 2 ≤ c) (h1 : c ≤ √3 / 2) :
    1 ≤ √3 / 3 * (5 * c - 4 * c ^ 3) ∧ √3 / 3 * (5 * c - 4 * c ^ 3) ≤ 5 * √5 / 9 ∧
    √3 / 3 * (5 * (√3 / 2) - 4 * (√3 / 2) ^ 3) = 1 ∧ √3 / 3 * (5 * (√3 * √5 / 6) - 4 * (√3 * √5 / 6) ^ 3) = 5 * √5 / 9 := by
  have s2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have t2 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s0 : 0 < √3 := by positivity
  have t0 : 0 < √5 := by positivity
  set s := √3
  set t := √5
  have c0 : 0 ≤ c := by linarith
  have s1 : 1 ≤ s := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : s / 3 * (5 * c - 4 * c ^ 3) - 1 = s / 3 * ((s / 2 - c) * (4 * c ^ 2 + 2 * s * c - 2)) := by
      linear_combination (s * c / 3 * (-1) + 1 / 3) * s2
    have : 0 ≤ (s / 2 - c) * (4 * c ^ 2 + 2 * s * c - 2) := mul_nonneg (by linarith) (by nlinarith)
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ s / 3) this
    linarith
  · have e : 5 * t / 9 - s / 3 * (5 * c - 4 * c ^ 3) = s / 3 * (4 * (c - s * t / 6) ^ 2 * (c + s * t / 3)) := by
      ring_nf
      have s3 : s ^ 3 = 3 * s := by rw [pow_succ, s2]
      have s4 : s ^ 4 = 9 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, s2]; norm_num
      have t3 : t ^ 3 = 5 * t := by rw [pow_succ, t2]
      simp only [s3, s4, t2, t3]; ring
    have : 0 ≤ s / 3 * (4 * (c - s * t / 6) ^ 2 * (c + s * t / 3)) := by positivity
    linarith
  · linear_combination (1 / 3 - s ^ 2 / 6) * s2
  · have t3 : t ^ 3 = 5 * t := by rw [pow_succ, t2]
    have s4 : s ^ 4 = 9 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, s2]; norm_num
    ring_nf
    simp only [s2, s4, t3]; ring

end Strip

#print axioms Strip.slope
#print axioms Strip.across
#print axioms Strip.strip
#print axioms Strip.width_eq
#print axioms Strip.range
