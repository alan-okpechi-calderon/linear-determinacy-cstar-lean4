/-
  CStarSpine/Params.lean
  Parameters, logistic function, linear spreading data (Section 2 of the manuscript).
-/
import Mathlib

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace CStar

/-- Model parameters: κ > 0 and m̄ ∈ (0,1). -/
structure Params where
  κ : ℝ
  mb : ℝ
  hκ : 0 < κ
  hm0 : 0 < mb
  hm1 : mb < 1

namespace Params
variable (p : Params)

/-- r := 1 - m̄ -/
def r : ℝ := 1 - p.mb
/-- λ := √r -/
def lam : ℝ := Real.sqrt p.r
/-- c₀ := 2λ = 2√(1-m̄) -/
def c0 : ℝ := 2 * p.lam
/-- ℓ̄ := log (m̄/(1-m̄)) -/
def lbar : ℝ := Real.log (p.mb / (1 - p.mb))

lemma r_pos : 0 < p.r := by unfold r; linarith [p.hm1]
lemma r_lt_one : p.r < 1 := by unfold r; linarith [p.hm0]
lemma lam_pos : 0 < p.lam := Real.sqrt_pos.mpr p.r_pos
lemma lam_sq : p.lam ^ 2 = p.r := Real.sq_sqrt p.r_pos.le
lemma c0_pos : 0 < p.c0 := by unfold c0; linarith [p.lam_pos]
lemma c0_sq : p.c0 ^ 2 = 4 * p.r := by unfold c0; nlinarith [p.lam_sq]

end Params

/-- logistic function σ(x) = 1/(1+e^{-x}) -/
def sigma (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

lemma sigma_pos (x : ℝ) : 0 < sigma x := by unfold sigma; positivity

lemma sigma_lt_one (x : ℝ) : sigma x < 1 := by
  unfold sigma
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-x)]

/-- Closed form used throughout: σ(ℓ̄ - s) = m̄ e^{-s} / (r + m̄ e^{-s}). -/
lemma sigma_lbar_sub (p : Params) (s : ℝ) :
    sigma (p.lbar - s) = p.mb * Real.exp (-s) / (p.r + p.mb * Real.exp (-s)) := by
  have hm0 := p.hm0
  have hr := p.r_pos
  have hr' : 0 < 1 - p.mb := hr
  unfold sigma Params.lbar
  have h1 : Real.exp (-(Real.log (p.mb / (1 - p.mb)) - s))
      = Real.exp s * (p.r / p.mb) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log (by positivity)]
    unfold Params.r
    field_simp
  rw [h1]
  have he : 0 < Real.exp (-s) := Real.exp_pos _
  have hes : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  field_simp
  nlinarith [hes]

/-- σ(ℓ̄) = m̄. -/
lemma sigma_lbar (p : Params) : sigma p.lbar = p.mb := by
  have := sigma_lbar_sub p 0
  simp only [sub_zero, neg_zero, Real.exp_zero, mul_one] at this
  rw [this]; unfold Params.r; field_simp; ring

/-! ### Linear spreading data -/

/-- P(μ) = μ² - cμ + r -/
def P (c r μ : ℝ) : ℝ := μ ^ 2 - c * μ + r

/-- λ₋(c) = (c - √(c²-4r))/2 -/
def lamMinus (c r : ℝ) : ℝ := (c - Real.sqrt (c ^ 2 - 4 * r)) / 2
/-- λ₊(c) = (c + √(c²-4r))/2 -/
def lamPlus (c r : ℝ) : ℝ := (c + Real.sqrt (c ^ 2 - 4 * r)) / 2

section LinearData
variable {c r : ℝ} (hr : 0 < r) (hc : 0 < c) (hcr : 4 * r < c ^ 2)
include hr hc hcr

lemma sqrt_disc_sq : Real.sqrt (c ^ 2 - 4 * r) ^ 2 = c ^ 2 - 4 * r :=
  Real.sq_sqrt (by linarith)

lemma sqrt_disc_lt : Real.sqrt (c ^ 2 - 4 * r) < c := by
  rw [Real.sqrt_lt' hc]; linarith

lemma sqrt_disc_pos : 0 < Real.sqrt (c ^ 2 - 4 * r) := Real.sqrt_pos.mpr (by linarith)

lemma P_lamMinus : P c r (lamMinus c r) = 0 := by
  unfold P lamMinus; nlinarith [sqrt_disc_sq hr hc hcr]

lemma P_lamPlus : P c r (lamPlus c r) = 0 := by
  unfold P lamPlus; nlinarith [sqrt_disc_sq hr hc hcr]

lemma lamMinus_pos : 0 < lamMinus c r := by
  unfold lamMinus; linarith [sqrt_disc_lt hr hc hcr]

lemma lamMinus_lt_half : lamMinus c r < c / 2 := by
  unfold lamMinus; linarith [sqrt_disc_pos hr hc hcr]

lemma half_lt_lamPlus : c / 2 < lamPlus c r := by
  unfold lamPlus; linarith [sqrt_disc_pos hr hc hcr]

/-- P factorises: P(μ) = (μ-λ₋)(μ-λ₊). -/
lemma P_factor (μ : ℝ) : P c r μ = (μ - lamMinus c r) * (μ - lamPlus c r) := by
  unfold P lamMinus lamPlus; nlinarith [sqrt_disc_sq hr hc hcr]

/-- P < 0 on (λ₋, λ₊). -/
lemma P_neg_of_mem {μ : ℝ} (h1 : lamMinus c r < μ) (h2 : μ < lamPlus c r) : P c r μ < 0 := by
  rw [P_factor hr hc hcr]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- Equation (2.10): c λ₋(c) = 2r / (1 + √(1 - 4r/c²)). -/
lemma c_mul_lamMinus : c * lamMinus c r = 2 * r / (1 + Real.sqrt (1 - 4 * r / c ^ 2)) := by
  have hs : Real.sqrt (1 - 4 * r / c ^ 2) = Real.sqrt (c ^ 2 - 4 * r) / c := by
    rw [show 1 - 4 * r / c ^ 2 = (c ^ 2 - 4 * r) / c ^ 2 by field_simp]
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hc.le]
  rw [hs]
  have hpos := sqrt_disc_pos hr hc hcr
  have hsq := sqrt_disc_sq hr hc hcr
  unfold lamMinus
  rw [eq_div_iff (by positivity)]
  field_simp
  nlinarith [hsq]

/-- r < c λ₋(c) for c > c₀. -/
lemma r_lt_c_mul_lamMinus : r < c * lamMinus c r := by
  rw [c_mul_lamMinus hr hc hcr, lt_div_iff₀ (by positivity)]
  have : Real.sqrt (1 - 4 * r / c ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have : 0 < 4 * r / c ^ 2 := by positivity
    linarith
  nlinarith

/-- c λ₋(c) < 2r for c > c₀. -/
lemma c_mul_lamMinus_lt_two_r : c * lamMinus c r < 2 * r := by
  rw [c_mul_lamMinus hr hc hcr, div_lt_iff₀ (by positivity)]
  have : 0 < Real.sqrt (1 - 4 * r / c ^ 2) := by
    apply Real.sqrt_pos.mpr
    rw [sub_pos, div_lt_one (by positivity)]; exact hcr
  nlinarith

end LinearData

/-- c ↦ c λ₋(c) is strictly decreasing on (c₀, ∞) = (2√r, ∞). -/
lemma c_mul_lamMinus_strictAnti {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (fun c => c * lamMinus c r) (Ioi (2 * Real.sqrt r)) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  have hsr := Real.sqrt_pos.mpr hr
  have hsq := Real.sq_sqrt hr.le
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have har : 4 * r < a ^ 2 := by nlinarith
  have hbr : 4 * r < b ^ 2 := by nlinarith
  simp only
  rw [c_mul_lamMinus hr ha0 har, c_mul_lamMinus hr hb0 hbr]
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  have : 4 * r / b ^ 2 < 4 * r / a ^ 2 := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity); nlinarith
  have h0 : 0 ≤ 1 - 4 * r / a ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have := Real.sqrt_lt_sqrt h0 (by linarith : 1 - 4 * r / a ^ 2 < 1 - 4 * r / b ^ 2)
  linarith

/-- c₁ := k/√(k-r), with k = κ m̄. -/
def c1 (k r : ℝ) : ℝ := k / Real.sqrt (k - r)

lemma c1_gt_c0 {k r : ℝ} (hr : 0 < r) (hk1 : r < k) (hk2 : k < 2 * r) :
    2 * Real.sqrt r < c1 k r := by
  unfold c1
  have hkr : 0 < Real.sqrt (k - r) := Real.sqrt_pos.mpr (by linarith)
  have hkrsq : Real.sqrt (k - r) ^ 2 = k - r := Real.sq_sqrt (by linarith)
  have hsq := Real.sq_sqrt hr.le
  rw [lt_div_iff₀ hkr]
  have h : (2 * Real.sqrt r * Real.sqrt (k - r)) ^ 2 < k ^ 2 := by
    rw [mul_pow, mul_pow, hkrsq, hsq]
    nlinarith [sq_pos_of_pos (by linarith : (0:ℝ) < 2 * r - k)]
  exact (sq_lt_sq₀ (by positivity) (by linarith)).mp h

/-- Proposition 3.6 (algebraic part): for r < k < 2r and c > c₀,
k ≤ c λ₋(c) iff c ≤ c₁. -/
lemma le_c_mul_lamMinus_iff {k r c : ℝ} (hr : 0 < r) (hk1 : r < k) (hk2 : k < 2 * r)
    (hc : 2 * Real.sqrt r < c) : k ≤ c * lamMinus c r ↔ c ≤ c1 k r := by
  have hsr := Real.sqrt_pos.mpr hr
  have hsq := Real.sq_sqrt hr.le
  have hc0 : 0 < c := by linarith
  have hcr : 4 * r < c ^ 2 := by nlinarith
  have hk0 : 0 < k := by linarith
  rw [c_mul_lamMinus hr hc0 hcr, le_div_iff₀ (by positivity)]
  set t := Real.sqrt (1 - 4 * r / c ^ 2) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have h0 : 0 ≤ 1 - 4 * r / c ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have htsq : t ^ 2 = 1 - 4 * r / c ^ 2 := Real.sq_sqrt h0
  have htc : t ^ 2 * c ^ 2 = c ^ 2 - 4 * r := by rw [htsq]; field_simp
  unfold c1
  have hkr : 0 < Real.sqrt (k - r) := Real.sqrt_pos.mpr (by linarith)
  have hkrsq : Real.sqrt (k - r) ^ 2 = k - r := Real.sq_sqrt (by linarith)
  rw [le_div_iff₀ hkr]
  have key1 : k * (1 + t) ≤ 2 * r ↔ c ^ 2 * (k - r) ≤ k ^ 2 := by
    have e : k * (1 + t) ≤ 2 * r ↔ (k * t) ^ 2 ≤ (2 * r - k) ^ 2 := by
      rw [sq_le_sq₀ (by positivity) (by linarith)]; constructor <;> intro h <;> linarith
    rw [e]
    have e2 : (k * t) ^ 2 * c ^ 2 = k ^ 2 * (c ^ 2 - 4 * r) := by rw [← htc]; ring
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ c ^ 2)
      nlinarith
    · intro h
      by_contra hn
      rw [not_le] at hn
      have := mul_lt_mul_of_pos_right hn (by positivity : (0:ℝ) < c ^ 2)
      nlinarith
  have key2 : c * Real.sqrt (k - r) ≤ k ↔ c ^ 2 * (k - r) ≤ k ^ 2 := by
    rw [← sq_le_sq₀ (by positivity) hk0.le, mul_pow, hkrsq]
  rw [key1, key2]

/-! ### Threshold equivalences -/

lemma thresholdA_iff (p : Params) : p.κ * p.mb < 2 * p.r ↔ p.mb < 2 / (p.κ + 2) := by
  have := p.hκ; unfold Params.r
  rw [lt_div_iff₀ (by linarith)]; constructor <;> intro h <;> nlinarith

lemma thresholdB_iff (p : Params) : p.κ * p.mb ≤ p.r ↔ p.mb ≤ 1 / (p.κ + 1) := by
  have := p.hκ; unfold Params.r
  rw [le_div_iff₀ (by linarith)]; constructor <;> intro h <;> nlinarith

/-- Discussion, §6: for r < k := κm̄ < 2r, c₁ ≥ 2 iff k ≤ 2(1-√m̄). -/
lemma c1_ge_two_iff (p : Params) (hk1 : p.r < p.κ * p.mb) (hk2 : p.κ * p.mb < 2 * p.r) :
    2 ≤ c1 (p.κ * p.mb) p.r ↔ p.κ * p.mb ≤ 2 * (1 - Real.sqrt p.mb) := by
  set k := p.κ * p.mb
  have hr := p.r_pos
  have hm := p.hm0
  have hsm := Real.sq_sqrt hm.le
  have hsm0 := Real.sqrt_nonneg p.mb
  have hkr : 0 < Real.sqrt (k - p.r) := Real.sqrt_pos.mpr (by linarith)
  have hkrsq : Real.sqrt (k - p.r) ^ 2 = k - p.r := Real.sq_sqrt (by linarith)
  have hk2' : k < 2 := by have := p.r_lt_one; linarith
  have hk0 : 0 < k := by linarith
  have hrdef : p.r = 1 - p.mb := rfl
  unfold c1
  rw [le_div_iff₀ hkr]
  have e1 : 2 * Real.sqrt (k - p.r) ≤ k ↔ 4 * (k - p.r) ≤ k ^ 2 := by
    rw [← sq_le_sq₀ (by positivity) hk0.le, mul_pow, hkrsq]; norm_num
  rw [e1]
  have e2 : 4 * (k - p.r) ≤ k ^ 2 ↔ (2 * Real.sqrt p.mb) ^ 2 ≤ (2 - k) ^ 2 := by
    have h4 : (2 * Real.sqrt p.mb) ^ 2 = 4 * p.mb := by rw [mul_pow, hsm]; norm_num
    rw [h4, hrdef]; constructor <;> intro h <;> nlinarith
  rw [e2, sq_le_sq₀ (by positivity) (by linarith)]
  constructor <;> intro h <;> linarith

lemma band_sub (p : Params) :
    p.r < 2 * (1 - Real.sqrt p.mb) ∧ 2 * (1 - Real.sqrt p.mb) < 2 * p.r := by
  have hm0 := p.hm0; have hm1 := p.hm1
  have hsm := Real.sq_sqrt hm0.le
  have hs0 : 0 < Real.sqrt p.mb := Real.sqrt_pos.mpr hm0
  have hs1 : Real.sqrt p.mb < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  unfold Params.r
  constructor <;> nlinarith

end CStar
