/-
  CStarSpine/BeyondCore.lean

  The elementary real-analysis core of **Theorem thm:beyond** (new subsection "Critical waves
  beyond the barrier threshold" at the end of Section 4) and the threshold algebra of
  **Corollary cor:beyond**.  Imports only Mathlib; every declaration here is proved with
  ZERO \`sorry\` and uses only Lean's three standard axioms.

  Contents (manuscript references are to the proof of Theorem thm:beyond in chunks.tex):
    * g(τ) = τ - 1 + e^{-τ}:  g ≥ 0, g nondecreasing on [0,∞), g(τ)/τ² nonincreasing and
      g(u)/u nondecreasing on (0,∞)                                  (\`gTail_*\`)
    * m̄ g(Y/m̄) ≥ γ Y²  for 0 < Y < 2, 0 < m̄ < 1, γ = (1+e^{-2})/4     (\`mb_gTail_ge\`)
    * the core inequality eq:beyond-suff3                              (\`beyond_core\`)
    * eq:beyond-suff2 and eq:beyond-suff (the residual criterion)      (\`beyond_suff2\`, \`beyond_suff\`)
    * the constants: y₂ = 4 - 2√2 solves y - y²/8 = 1, 1 < y₂ < 2; k̄ = (26/25)(201/200)
      = 1 + 113/2500; 1 - 4/x + 2/x² ≥ 49/50 for x ≥ 200; 1 < k ≤ k̄; γ > 0.2838
    * m̄^#(κ) = 52/(25κ+52) > 2/(κ+2), c^#(κ) = 2√(25κ/(25κ+52)) < 2√(κ/(κ+2)) = c_κ,
      1 - (c^#)²/4 = m̄^#, and m̄ ≤ m̄^# ⇔ κ m̄ ≤ (52/25)(1 - m̄)
-/
import Mathlib

open Real Set

noncomputable section

namespace CStar

/-! ### The function g(τ) = τ - 1 + e^{-τ} -/

/-- g(τ) = τ - 1 + e^{-τ} (proof of Theorem thm:beyond, step "Residual"). -/
def gTail (t : ℝ) : ℝ := t - 1 + Real.exp (-t)

/-- γ = (1 + e^{-2})/4 = g(2)/4. -/
def gammaB : ℝ := (1 + Real.exp (-2)) / 4

lemma gTail_nonneg (t : ℝ) : 0 ≤ gTail t := by
  unfold gTail; linarith [Real.add_one_le_exp (-t)]

lemma gTail_continuous : Continuous gTail := by unfold gTail; fun_prop

lemma hasDerivAt_gTail (t : ℝ) : HasDerivAt gTail (1 - Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_neg t).exp
  unfold gTail
  exact (h1.add h2).congr_deriv (by ring)

lemma gTail_two : gTail 2 = 1 + Real.exp (-2) := by unfold gTail; ring

/-- (u + 1) e^{-u} ≤ 1 for every real u. -/
lemma add_one_mul_exp_neg_le (u : ℝ) : (u + 1) * Real.exp (-u) ≤ 1 := by
  have h := Real.add_one_le_exp u
  have hp := Real.exp_pos (-u)
  calc (u + 1) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) := mul_le_mul_of_nonneg_right h hp.le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- 2 - t ≤ (t + 2) e^{-t} for t ≥ 0. -/
lemma two_sub_le (t : ℝ) (ht : 0 ≤ t) : 2 - t ≤ (t + 2) * Real.exp (-t) := by
  let h : ℝ → ℝ := fun x => (x + 2) * Real.exp (-x) - (2 - x)
  have hd : ∀ x, HasDerivAt h (1 - (x + 1) * Real.exp (-x)) x := by
    intro x
    have a : HasDerivAt (fun y : ℝ => y + 2) 1 x := (hasDerivAt_id x).add_const 2
    have b : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have c : HasDerivAt (fun y : ℝ => 2 - y) (0 - 1) x := (hasDerivAt_const x 2).sub (hasDerivAt_id x)
    exact ((a.mul b).sub c).congr_deriv (by ring)
  have hmono : MonotoneOn h (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Continuous.continuousOn (by fun_prop))
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x _
      rw [(hd x).deriv]; linarith [add_one_mul_exp_neg_le x]
  have h0 : h 0 = 0 := by simp [h]
  have : h 0 ≤ h t := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [h] at this h0
  linarith

/-- g is nondecreasing on [0, ∞). -/
lemma gTail_monotoneOn : MonotoneOn gTail (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) gTail_continuous.continuousOn
  · exact fun x _ => (hasDerivAt_gTail x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_gTail x).deriv]
    have : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith [mem_Ioi.mp hx]
    linarith

/-- g(τ)/τ² is nonincreasing on (0, ∞). -/
lemma gTail_div_sq_antitoneOn : AntitoneOn (fun t => gTail t / t ^ 2) (Ioi 0) := by
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => gTail t / t ^ 2)
      (t * ((2 - t) - (t + 2) * Real.exp (-t)) / (t ^ 2) ^ 2) t := by
    intro t ht
    exact ((hasDerivAt_gTail t).div (hasDerivAt_pow 2 t) (by positivity)).congr_deriv
      (by unfold gTail; norm_num; ring)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := hx
    rw [(hd x hx0).deriv]
    apply div_nonpos_iff.mpr; right
    refine ⟨mul_nonpos_of_nonneg_of_nonpos hx0.le ?_, by positivity⟩
    linarith [two_sub_le x hx0.le]

/-- g(u)/u is nondecreasing on (0, ∞). -/
lemma gTail_div_monotoneOn : MonotoneOn (fun t => gTail t / t) (Ioi 0) := by
  have hd : ∀ t, 0 < t → HasDerivAt (fun t => gTail t / t)
      ((1 - (t + 1) * Real.exp (-t)) / t ^ 2) t := by
    intro t ht
    exact ((hasDerivAt_gTail t).div (hasDerivAt_id t) ht.ne').congr_deriv
      (by unfold gTail; simp only [id]; ring)
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := hx
    rw [(hd x hx0).deriv]
    apply div_nonneg _ (by positivity)
    linarith [add_one_mul_exp_neg_le x]

/-- **Key lower bound** (proof of Theorem thm:beyond): for 0 < Y < 2 and 0 < m̄ < 1,
m̄ · g(Y/m̄) ≥ γ Y², via t = Y/m̄ < u = 2/m̄, g(t)/t² ≥ g(u)/u² and g(u)/u ≥ g(2)/2. -/
lemma mb_gTail_ge {Y m : ℝ} (hY : 0 < Y) (hY2 : Y < 2) (hm0 : 0 < m) (hm1 : m < 1) :
    gammaB * Y ^ 2 ≤ m * gTail (Y / m) := by
  set t := Y / m with htdef
  set u := 2 / m with hudef
  have ht0 : 0 < t := div_pos hY hm0
  have hu0 : 0 < u := div_pos two_pos hm0
  have htu : t ≤ u := div_le_div_of_nonneg_right hY2.le hm0.le
  have hu2 : 2 ≤ u := by rw [hudef, le_div_iff₀ hm0]; linarith
  have hmt : m * t = Y := by rw [htdef]; field_simp
  have hmu : m * u = 2 := by rw [hudef]; field_simp
  have h1 : gTail u / u ^ 2 ≤ gTail t / t ^ 2 := gTail_div_sq_antitoneOn ht0 hu0 htu
  have h2 : gTail 2 / 2 ≤ gTail u / u := gTail_div_monotoneOn (by norm_num : (0:ℝ) < 2) hu0 hu2
  rw [gTail_two] at h2
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h1
  rw [div_le_div_iff₀ (by norm_num) hu0] at h2
  -- h1 : gTail u * t^2 ≤ gTail t * u^2 ;  h2 : (1+e^{-2}) * u ≤ gTail u * 2
  have h3 : (1 + Real.exp (-2)) * u * t ^ 2 ≤ 2 * gTail t * u ^ 2 := by nlinarith [sq_nonneg t]
  have h4 : (1 + Real.exp (-2)) * t ^ 2 ≤ 2 * gTail t * u := by
    have : u * ((1 + Real.exp (-2)) * t ^ 2) ≤ u * (2 * gTail t * u) := by nlinarith
    exact le_of_mul_le_mul_left this hu0
  -- multiply by m²/4 ... : m*(m*(1+e)t²) ≤ m*(2 g t (m u)) = 4 m g t
  have h5 : m * (m * ((1 + Real.exp (-2)) * t ^ 2)) ≤ m * (m * (2 * gTail t * u)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hm0.le) hm0.le
  have e1 : m * (m * ((1 + Real.exp (-2)) * t ^ 2)) = (1 + Real.exp (-2)) * (m * t) ^ 2 := by ring
  have e2 : m * (m * (2 * gTail t * u)) = 2 * m * gTail t * (m * u) := by ring
  rw [e1, e2, hmt, hmu] at h5
  unfold gammaB
  nlinarith

/-- γ - 1/8 > 1/8 > 0 (crude, but all that is needed). -/
lemma quarter_lt_gammaB : 1 / 4 < gammaB := by
  unfold gammaB; have := Real.exp_pos (-2); linarith

/-- γ > 0.2838 (the numerical value quoted in the manuscript). -/
lemma gammaB_gt : (0.2838 : ℝ) < gammaB := by
  unfold gammaB
  have he := Real.exp_one_lt_d9
  have hp := Real.exp_pos 1
  have e2 : Real.exp (-2) = 1 / Real.exp 1 ^ 2 := by
    rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
  rw [e2]
  have hsq : Real.exp 1 ^ 2 < 2.7182818286 ^ 2 := pow_lt_pow_left₀ he hp.le (by norm_num)
  have : 1 / (2.7182818286 : ℝ) ^ 2 < 1 / Real.exp 1 ^ 2 :=
    one_div_lt_one_div_of_lt (by positivity) hsq
  have : (0.1352 : ℝ) < 1 / (2.7182818286 : ℝ) ^ 2 := by norm_num
  linarith

/-! ### The core inequality eq:beyond-suff3 -/

/-- **Core analytic inequality of Theorem thm:beyond** (eq:beyond-suff3).  For 0 < Y,
1 < k ≤ 1 + 113/2500, 0 < m̄ < 1 and E₀ = 1 - e^{-kY/m̄}:
(49/400)(1 - m̄E₀) + (γ - 1/8) Y ≥ k - 1.
(The manuscript also assumes Y ≤ 4 - 2√2; that hypothesis is not needed here.) -/
theorem beyond_core {Y k m : ℝ} (hY : 0 < Y) (hk1 : 1 < k) (hk2 : k ≤ 1 + 113 / 2500)
    (hm0 : 0 < m) (hm1 : m < 1) :
    k - 1 ≤ 49 / 400 * (1 - m * (1 - Real.exp (-(k * Y / m)))) + (gammaB - 1 / 8) * Y := by
  set E := 1 - Real.exp (-(k * Y / m)) with hE
  have hx0 : 0 ≤ k * Y / m := by positivity
  have hE1 : E < 1 := by rw [hE]; linarith [Real.exp_pos (-(k * Y / m))]
  have hEle : E ≤ k * Y / m := by rw [hE]; linarith [Real.add_one_le_exp (-(k * Y / m))]
  have hmE : m * E ≤ k * Y := by
    have := mul_le_mul_of_nonneg_left hEle hm0.le
    rwa [mul_div_cancel₀ _ hm0.ne'] at this
  have hmE1 : m * E < 1 := by nlinarith
  have hγ := quarter_lt_gammaB
  rcases le_or_gt (k * Y) (1 / 2) with h | h
  · have : 0 ≤ (gammaB - 1 / 8) * Y := mul_nonneg (by linarith) hY.le
    linarith
  · have hkk : 16 * k * (k - 1) < 1 := by nlinarith
    have hk0 : 0 < k := by linarith
    have h8 : 8 * (k - 1) < Y := by
      have : 2 * k * (8 * (k - 1)) < 2 * k * Y := by nlinarith
      exact lt_of_mul_lt_mul_left this (by linarith)
    have : Y / 8 ≤ (gammaB - 1 / 8) * Y := by nlinarith
    nlinarith

/-- eq:beyond-suff2: under the hypotheses of \`beyond_core\` and Y ≤ y₂ = 4 - 2√2,
m̄E₀ - Y + βY² ≤ (49/50) β Y (1 - m̄E₀) with β = 1/8. -/
theorem beyond_suff2 {Y k m : ℝ} (hY : 0 < Y) (hY2 : Y ≤ 4 - 2 * Real.sqrt 2) (hk1 : 1 < k)
    (hk2 : k ≤ 1 + 113 / 2500) (hm0 : 0 < m) (hm1 : m < 1) :
    m * (1 - Real.exp (-(k * Y / m))) - Y + 1 / 8 * Y ^ 2 ≤
      49 / 50 * (1 / 8) * Y * (1 - m * (1 - Real.exp (-(k * Y / m)))) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hYlt : Y < 2 := by linarith
  have hcore := beyond_core hY hk1 hk2 hm0 hm1
  -- identity m E₀ - Y = (k - 1) Y - m g(kY/m)
  have hid : m * (1 - Real.exp (-(k * Y / m))) - Y = (k - 1) * Y - m * gTail (k * Y / m) := by
    unfold gTail
    have : m * (k * Y / m) = k * Y := mul_div_cancel₀ _ hm0.ne'
    linear_combination this
  have hmono : gTail (Y / m) ≤ gTail (k * Y / m) := by
    apply gTail_monotoneOn (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
    rw [mul_div_assoc]; nlinarith [div_pos hY hm0]
  have hkey := mb_gTail_ge hY hYlt hm0 hm1
  have h1 : m * (1 - Real.exp (-(k * Y / m))) - Y ≤ (k - 1) * Y - gammaB * Y ^ 2 := by
    rw [hid]; nlinarith [mul_le_mul_of_nonneg_left hmono hm0.le]
  have h2 := mul_le_mul_of_nonneg_left hcore hY.le
  nlinarith

/-- eq:beyond-suff (the residual criterion of Theorem thm:beyond): with φ = Y - Y²/8,
(49/50) β Y² (1 - m̄E₀) ≥ φ (m̄E₀ - φ). -/
theorem beyond_suff {Y k m : ℝ} (hY : 0 < Y) (hY2 : Y ≤ 4 - 2 * Real.sqrt 2) (hk1 : 1 < k)
    (hk2 : k ≤ 1 + 113 / 2500) (hm0 : 0 < m) (hm1 : m < 1) :
    (Y - 1 / 8 * Y ^ 2) * (m * (1 - Real.exp (-(k * Y / m))) - (Y - 1 / 8 * Y ^ 2)) ≤
      49 / 50 * (1 / 8) * Y ^ 2 * (1 - m * (1 - Real.exp (-(k * Y / m)))) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hYlt : Y < 2 := by linarith
  set E := 1 - Real.exp (-(k * Y / m)) with hE
  have hE1 : E < 1 := by rw [hE]; linarith [Real.exp_pos (-(k * Y / m))]
  have hmE1 : 1 - m * E > 0 := by
    have hE0 : 0 ≤ E := by
      rw [hE]; have : Real.exp (-(k * Y / m)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have : 0 ≤ k * Y / m := by positivity
        linarith
      linarith
    nlinarith
  have hφ0 : 0 < Y - 1 / 8 * Y ^ 2 := by nlinarith
  have hφY : Y - 1 / 8 * Y ^ 2 ≤ Y := by nlinarith
  have hsuff2 := beyond_suff2 hY hY2 hk1 hk2 hm0 hm1
  rw [← hE] at hsuff2
  rcases le_or_gt (m * E) (Y - 1 / 8 * Y ^ 2) with h | h
  · have : (Y - 1 / 8 * Y ^ 2) * (m * E - (Y - 1 / 8 * Y ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hφ0.le (by linarith)
    nlinarith
  · have hA : (Y - 1 / 8 * Y ^ 2) * (m * E - (Y - 1 / 8 * Y ^ 2)) ≤
        Y * (m * E - (Y - 1 / 8 * Y ^ 2)) := mul_le_mul_of_nonneg_right hφY (by linarith)
    have hB := mul_le_mul_of_nonneg_left hsuff2 hY.le
    nlinarith

/-! ### The constants of the construction -/

/-- y₂ = 4 - 2√2 is a root of y - y²/8 = 1. -/
lemma y2_root : (4 - 2 * Real.sqrt 2) - 1 / 8 * (4 - 2 * Real.sqrt 2) ^ 2 = 1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  nlinarith

/-- 1 < y₂ < 2 (< 1/(2β) = 4). -/
lemma y2_bounds : 1 < 4 - 2 * Real.sqrt 2 ∧ 4 - 2 * Real.sqrt 2 < 2 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

/-- k̄ = (26/25)(201/200) = 1 + 113/2500. -/
lemma kbar_eq : (26 / 25 : ℝ) * (201 / 200) = 1 + 113 / 2500 := by norm_num

/-- For 0 < δ ≤ 1/25 and x ≥ 200: 1 < k := (1+δ)(1+1/x) ≤ 1 + 113/2500. -/
lemma k_bounds {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 25) (hx : 200 ≤ x) :
    1 < (1 + δ) * (1 + 1 / x) ∧ (1 + δ) * (1 + 1 / x) ≤ 1 + 113 / 2500 := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 < 1 / x := by positivity
  have h2 : 1 / x ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) hx
  constructor <;> nlinarith

/-- The curvature margin: 1 - 4/x + 2/x² ≥ 49/50 for x ≥ 200. -/
lemma curvature_margin {x : ℝ} (hx : 200 ≤ x) : 49 / 50 ≤ 1 - 4 / x + 2 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have h2 : 4 / x ≤ 4 / 200 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx
  have h3 : 0 ≤ 2 / x ^ 2 := by positivity
  linarith

/-! ### Threshold algebra of Theorem thm:beyond / Corollary cor:beyond -/

/-- m̄^#(κ) = 52/(25κ+52). -/
def mSharp (κ : ℝ) : ℝ := 52 / (25 * κ + 52)

/-- c^#(κ) = 2√(25κ/(25κ+52)). -/
def cSharp (κ : ℝ) : ℝ := 2 * Real.sqrt (25 * κ / (25 * κ + 52))

variable {κ : ℝ}

lemma mSharp_pos (hκ : 0 < κ) : 0 < mSharp κ := by unfold mSharp; positivity

lemma mSharp_lt_one (hκ : 0 < κ) : mSharp κ < 1 := by
  unfold mSharp; rw [div_lt_one (by positivity)]; linarith

/-- m̄^#(κ) > 2/(κ+2) for every κ > 0. -/
lemma two_div_lt_mSharp (hκ : 0 < κ) : 2 / (κ + 2) < mSharp κ := by
  unfold mSharp; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

/-- m̄ ≤ m̄^#(κ) ⇔ κ m̄ ≤ (52/25)(1 - m̄). -/
lemma le_mSharp_iff (hκ : 0 < κ) {m : ℝ} : m ≤ mSharp κ ↔ κ * m ≤ 52 / 25 * (1 - m) := by
  unfold mSharp; rw [le_div_iff₀ (by positivity)]; constructor <;> intro h <;> linarith

lemma cSharp_pos (hκ : 0 < κ) : 0 < cSharp κ := by unfold cSharp; positivity

lemma cSharp_sq (hκ : 0 < κ) : cSharp κ ^ 2 = 4 * (25 * κ / (25 * κ + 52)) := by
  unfold cSharp; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num

/-- 1 - (c^#)²/4 = m̄^#. -/
lemma one_sub_cSharp_sq (hκ : 0 < κ) : 1 - cSharp κ ^ 2 / 4 = mSharp κ := by
  rw [cSharp_sq hκ]; unfold mSharp; field_simp; ring

/-- c^# = 2√(1 - m̄^#). -/
lemma cSharp_eq (hκ : 0 < κ) : cSharp κ = 2 * Real.sqrt (1 - mSharp κ) := by
  unfold cSharp mSharp; congr 2; field_simp; ring

lemma cSharp_lt_two (hκ : 0 < κ) : cSharp κ < 2 := by
  have h := cSharp_sq hκ; have h0 := cSharp_pos hκ
  have : 25 * κ / (25 * κ + 52) < 1 := by rw [div_lt_one (by positivity)]; linarith
  nlinarith

/-- c^#(κ) < 2√(κ/(κ+2)) (= c_κ). -/
lemma cSharp_lt_two_sqrt (hκ : 0 < κ) : cSharp κ < 2 * Real.sqrt (κ / (κ + 2)) := by
  unfold cSharp
  have : 25 * κ / (25 * κ + 52) < κ / (κ + 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have := Real.sqrt_lt_sqrt (by positivity) this
  linarith

end CStar
