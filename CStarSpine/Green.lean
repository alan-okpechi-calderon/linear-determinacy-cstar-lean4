/-
  CStarSpine/Green.lean
  The Green's kernel G of -(d²/dy² + c d/dy - β), β = 1 (equation (3.1)).
-/
import CStarSpine.Reaction

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace CStar

/-- μ₊ = (-c + √(c²+4))/2 > 0 -/
def muPlus (c : ℝ) : ℝ := (-c + Real.sqrt (c ^ 2 + 4)) / 2
/-- μ₋ = (-c - √(c²+4))/2 < 0 -/
def muMinus (c : ℝ) : ℝ := (-c - Real.sqrt (c ^ 2 + 4)) / 2

/-- G(y) = e^{μ₋ y}/(μ₊-μ₋) for y ≥ 0, e^{μ₊ y}/(μ₊-μ₋) for y < 0. -/
def G (c y : ℝ) : ℝ :=
  if 0 ≤ y then Real.exp (muMinus c * y) / (muPlus c - muMinus c)
  else Real.exp (muPlus c * y) / (muPlus c - muMinus c)

variable (c : ℝ)

lemma sqrt4_sq : Real.sqrt (c ^ 2 + 4) ^ 2 = c ^ 2 + 4 := Real.sq_sqrt (by positivity)

lemma abs_lt_sqrt4 : |c| < Real.sqrt (c ^ 2 + 4) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

lemma muPlus_pos : 0 < muPlus c := by
  unfold muPlus; have := abs_lt_sqrt4 c; have := neg_abs_le c; have := le_abs_self c; linarith

lemma muMinus_neg : muMinus c < 0 := by
  unfold muMinus; have := abs_lt_sqrt4 c; have := neg_abs_le c; linarith

lemma muPlus_sub_muMinus : muPlus c - muMinus c = Real.sqrt (c ^ 2 + 4) := by
  unfold muPlus muMinus; ring

lemma muDiff_pos : 0 < muPlus c - muMinus c := by
  rw [muPlus_sub_muMinus]; exact Real.sqrt_pos.mpr (by positivity)

/-- μ± are the roots of μ² + cμ - β = 0 (β = 1). -/
lemma char_muPlus : muPlus c ^ 2 + c * muPlus c - 1 = 0 := by
  unfold muPlus; nlinarith [sqrt4_sq c]
lemma char_muMinus : muMinus c ^ 2 + c * muMinus c - 1 = 0 := by
  unfold muMinus; nlinarith [sqrt4_sq c]

/-- μ₊ μ₋ = -β. -/
lemma mu_prod : muPlus c * muMinus c = -1 := by
  unfold muPlus muMinus; nlinarith [sqrt4_sq c]

/-- G > 0. -/
lemma G_pos (y : ℝ) : 0 < G c y := by
  have := muDiff_pos c
  unfold G; split_ifs <;> positivity

/-- Jump of G' at 0: G'(0⁺) - G'(0⁻) = μ₋/(μ₊-μ₋) - μ₊/(μ₊-μ₋) = -1. -/
lemma G_jump : muMinus c / (muPlus c - muMinus c) - muPlus c / (muPlus c - muMinus c) = -1 := by
  have := muDiff_pos c
  rw [← sub_div, div_eq_iff this.ne']; ring

/-- Branchwise ODE: each branch k e^{μ y} with μ² + cμ - 1 = 0 satisfies g'' + c g' - g = 0. -/
lemma G_branch_ode (μ k : ℝ) (hμ : μ ^ 2 + c * μ - 1 = 0) (y : ℝ) :
    HasDerivAt (fun y => k * Real.exp (μ * y)) (k * μ * Real.exp (μ * y)) y ∧
    HasDerivAt (fun y => k * μ * Real.exp (μ * y)) (k * μ ^ 2 * Real.exp (μ * y)) y ∧
    k * μ ^ 2 * Real.exp (μ * y) + c * (k * μ * Real.exp (μ * y)) - k * Real.exp (μ * y) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have := ((hasDerivAt_id y).const_mul μ).exp.const_mul k
    simp only [id] at this
    exact this.congr_deriv (by ring)
  · have := ((hasDerivAt_id y).const_mul μ).exp.const_mul (k * μ)
    simp only [id] at this
    exact this.congr_deriv (by ring)
  · have : k * Real.exp (μ * y) * (μ ^ 2 + c * μ - 1) = 0 := by rw [hμ]; ring
    linarith [this]

lemma G_eqOn_Iic : EqOn (G c) (fun y => Real.exp (muPlus c * y) / (muPlus c - muMinus c)) (Iic 0) := by
  intro y hy
  simp only [mem_Iic] at hy
  unfold G
  split_ifs with h
  · have : y = 0 := le_antisymm hy h
    subst this; simp
  · rfl

lemma G_eqOn_Ioi : EqOn (G c) (fun y => Real.exp (muMinus c * y) / (muPlus c - muMinus c)) (Ioi 0) := by
  intro y hy
  simp only [mem_Ioi] at hy
  unfold G; rw [if_pos hy.le]

/-- ∫_ℝ G = 1/β = 1. -/
lemma G_integral : ∫ y, G c y = 1 := by
  have hp := muPlus_pos c
  have hm := muMinus_neg c
  have hd := muDiff_pos c
  have hL : ∫ y in Iic (0:ℝ), G c y = 1 / muPlus c / (muPlus c - muMinus c) := by
    rw [setIntegral_congr_fun measurableSet_Iic (G_eqOn_Iic c), integral_div,
      integral_exp_mul_Iic hp]
    simp
  have hR : ∫ y in Ioi (0:ℝ), G c y = -1 / muMinus c / (muPlus c - muMinus c) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (G_eqOn_Ioi c), integral_div,
      integral_exp_mul_Ioi hm]
    simp
  have iL : IntegrableOn (G c) (Iic 0) := by
    apply Integrable.of_integral_ne_zero
    rw [hL]; positivity
  have iR : IntegrableOn (G c) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [hR]; apply div_ne_zero _ hd.ne'; apply div_ne_zero (by norm_num) hm.ne
  rw [← intervalIntegral.integral_Iic_add_Ioi iL iR, hL, hR]
  have hprod := mu_prod c
  have h1 : 1 / muPlus c = -muMinus c := by
    rw [div_eq_iff hp.ne']; linarith [hprod]
  have h2 : -1 / muMinus c = muPlus c := by
    rw [div_eq_iff hm.ne]; linarith [hprod]
  rw [h1, h2, ← add_div, div_eq_one_iff_eq hd.ne']; ring

end CStar
