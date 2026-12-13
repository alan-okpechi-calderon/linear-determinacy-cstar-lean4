/-
  CStarSpine/Reaction.lean
  The nonlocal reaction F[u], H[u] = u + F[u] (β = 1), Lemma 2.2 (a)-(c),
  order preservation of H (Lemma 3.2, pointwise part) and monotonicity in z
  (Proposition 3.4(a), pointwise part).
-/
import CStarSpine.Params

open Real Set Filter Topology MeasureTheory

noncomputable section
set_option linter.unusedSectionVars false

namespace CStar

/-- I_u(z) = ∫_z^∞ u(s) ds -/
def Iu (u : ℝ → ℝ) (z : ℝ) : ℝ := ∫ s in Ioi z, u s

/-- Admissible: values in [0,1] and ∫_z^∞ u < ∞ for every z. -/
structure Admissible (u : ℝ → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ u z
  le_one : ∀ z, u z ≤ 1
  integ : ∀ z, IntegrableOn u (Ioi z)

/-- m_u = σ(ℓ̄ - (κ/c) I_u) -/
def mOf (p : Params) (c : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ := sigma (p.lbar - p.κ / c * Iu u z)

/-- F[u] = u(1-u)(1-m_u) -/
def F (p : Params) (c : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ := u z * (1 - u z) * (1 - mOf p c u z)

/-- H[u] = βu + F[u] with β = 1. -/
def H (p : Params) (c : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ := u z + F p c u z

/-! ### I_u -/

variable {u v : ℝ → ℝ}

lemma Iu_nonneg (hu : Admissible u) (z : ℝ) : 0 ≤ Iu u z :=
  setIntegral_nonneg measurableSet_Ioi (fun x _ => hu.nonneg x)

lemma Iu_antitone (hu : Admissible u) : Antitone (Iu u) := by
  intro a b hab
  exact setIntegral_mono_set (hu.integ a) (ae_of_all _ (fun x => hu.nonneg x))
    (Ioi_subset_Ioi hab).eventuallyLE

lemma Iu_mono (hu : Admissible u) (hv : Admissible v) (hvu : ∀ z, v z ≤ u z) (z : ℝ) :
    Iu v z ≤ Iu u z :=
  setIntegral_mono_on (hv.integ z) (hu.integ z) measurableSet_Ioi (fun x _ => hvu x)

lemma Iu_eq (hu : Admissible u) (z : ℝ) : Iu u z = Iu u 0 - ∫ x in (0:ℝ)..z, u x := by
  unfold Iu
  rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hu.integ 0) (hu.integ z)]; ring

/-- I_u is continuous (Lemma 2.2(a), Lemma 3.1). -/
lemma Iu_continuous (hu : Admissible u) : Continuous (Iu u) := by
  have h : ∀ a b : ℝ, IntervalIntegrable u volume a b := fun a b =>
    (intervalIntegrable_iff.mpr ((hu.integ (min a b)).mono_set Ioc_subset_Ioi_self))
  have := intervalIntegral.continuous_primitive h 0
  have e : Iu u = fun z => Iu u 0 - ∫ x in (0:ℝ)..z, u x := funext (Iu_eq hu)
  rw [e]; exact continuous_const.sub this

/-! ### m as a function of s = (κ/c) I -/

/-- m(s) := m̄ e^{-s}/(r + m̄ e^{-s}) = σ(ℓ̄ - s). -/
def mS (p : Params) (s : ℝ) : ℝ := p.mb * Real.exp (-s) / (p.r + p.mb * Real.exp (-s))

lemma mOf_eq (p : Params) (c : ℝ) (u : ℝ → ℝ) (z : ℝ) :
    mOf p c u z = mS p (p.κ / c * Iu u z) := by
  unfold mOf mS; rw [sigma_lbar_sub]

lemma mS_pos (p : Params) (s : ℝ) : 0 < mS p s := by
  unfold mS; have := p.hm0; have := p.r_pos; positivity

lemma mS_lt_one (p : Params) (s : ℝ) : mS p s < 1 := by
  unfold mS; have := p.hm0; have := p.r_pos
  rw [div_lt_one (by positivity)]; linarith

lemma mS_le_mb (p : Params) {s : ℝ} (hs : 0 ≤ s) : mS p s ≤ p.mb := by
  unfold mS; have := p.hm0; have := p.r_pos
  have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he0 := Real.exp_pos (-s)
  have hrd : p.r = 1 - p.mb := rfl
  rw [div_le_iff₀ (by positivity)]
  have hm := p.hm0; have hr := p.r_pos
  have key := mul_nonneg (mul_nonneg hm.le hr.le) (sub_nonneg.mpr he)
  have e : p.mb * (p.r + p.mb * Real.exp (-s)) - p.mb * Real.exp (-s)
      = p.mb * p.r * (1 - Real.exp (-s)) := by rw [hrd]; ring
  nlinarith

lemma mS_lt_mb (p : Params) {s : ℝ} (hs : 0 < s) : mS p s < p.mb := by
  unfold mS; have := p.hm0; have := p.r_pos
  have he : Real.exp (-s) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have he0 := Real.exp_pos (-s)
  have hrd : p.r = 1 - p.mb := rfl
  rw [div_lt_iff₀ (by positivity)]
  have hm := p.hm0; have hr := p.r_pos
  have key := mul_pos (mul_pos hm hr) (sub_pos.mpr he)
  have e : p.mb * (p.r + p.mb * Real.exp (-s)) - p.mb * Real.exp (-s)
      = p.mb * p.r * (1 - Real.exp (-s)) := by rw [hrd]; ring
  nlinarith

lemma mS_anti (p : Params) {s t : ℝ} (hst : s ≤ t) : mS p t ≤ mS p s := by
  unfold mS; have := p.hm0; have := p.r_pos
  have he : Real.exp (-t) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
  have h1 := Real.exp_pos (-t); have h2 := Real.exp_pos (-s)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := p.hm0; have hr := p.r_pos
  have key := mul_le_mul_of_nonneg_left he (mul_nonneg hm.le hr.le)
  nlinarith

/-- Lemma 2.2(c), identity: (m̄ - m)/(1 - m) = m̄(1 - e^{-s}). -/
lemma mS_identity (p : Params) (s : ℝ) :
    (p.mb - mS p s) / (1 - mS p s) = p.mb * (1 - Real.exp (-s)) := by
  have h1 := mS_lt_one p s
  have hr := p.r_pos; have hm := p.hm0
  have he := Real.exp_pos (-s)
  have hrd : p.r = 1 - p.mb := rfl
  rw [div_eq_iff (by linarith)]
  unfold mS
  field_simp
  rw [hrd]; ring

/-! ### Lemma 2.2 -/

section Lemma22
variable (p : Params) {c : ℝ} (hc : 0 < c)
include hc

lemma s_nonneg (hu : Admissible u) (z : ℝ) : 0 ≤ p.κ / c * Iu u z :=
  mul_nonneg (div_pos p.hκ hc).le (Iu_nonneg hu z)

/-- Lemma 2.2(a): 0 < m_u ≤ m̄. -/
lemma mOf_pos (z : ℝ) : 0 < mOf p c u z := by rw [mOf_eq]; exact mS_pos p _
lemma mOf_lt_one (z : ℝ) : mOf p c u z < 1 := by rw [mOf_eq]; exact mS_lt_one p _
lemma mOf_le_mb (hu : Admissible u) (z : ℝ) : mOf p c u z ≤ p.mb := by
  rw [mOf_eq]; exact mS_le_mb p (s_nonneg p hc hu z)

/-- Lemma 2.2(a): m_u is nondecreasing. -/
lemma mOf_monotone (hu : Admissible u) : Monotone (mOf p c u) := by
  intro a b hab
  rw [mOf_eq, mOf_eq]
  apply mS_anti
  exact mul_le_mul_of_nonneg_left (Iu_antitone hu hab) (div_pos p.hκ hc).le

/-- Lemma 2.2(a): m_u is continuous. -/
lemma mOf_continuous (hu : Admissible u) : Continuous (mOf p c u) := by
  have : mOf p c u = fun z => sigma (p.lbar - p.κ / c * Iu u z) := rfl
  rw [this]; unfold sigma
  have hI := Iu_continuous hu
  apply Continuous.div continuous_const
  · fun_prop
  · intro x; positivity

/-- Lemma 2.2(a): v ≤ u implies m_u ≤ m_v. -/
lemma mOf_anti_u (hu : Admissible u) (hv : Admissible v) (hvu : ∀ z, v z ≤ u z) (z : ℝ) :
    mOf p c u z ≤ mOf p c v z := by
  rw [mOf_eq, mOf_eq]
  apply mS_anti
  exact mul_le_mul_of_nonneg_left (Iu_mono hu hv hvu z) (div_pos p.hκ hc).le

/-- Lemma 2.2(b): r u(1-u) ≤ F[u] ≤ u(1-u). -/
lemma F_bounds (hu : Admissible u) (z : ℝ) :
    p.r * (u z * (1 - u z)) ≤ F p c u z ∧ F p c u z ≤ u z * (1 - u z) := by
  have h0 : 0 ≤ u z * (1 - u z) := mul_nonneg (hu.nonneg z) (by linarith [hu.le_one z])
  have hm1 := mOf_le_mb p hc hu z
  have hm0 := mOf_pos p hc (u := u) z
  unfold F
  have hrd : p.r = 1 - p.mb := rfl
  constructor
  · rw [hrd]; nlinarith
  · nlinarith

/-- F[u] ≤ 1/4. -/
lemma F_le_quarter (hu : Admissible u) (z : ℝ) : F p c u z ≤ 1 / 4 := by
  have := (F_bounds p hc hu z).2
  nlinarith [sq_nonneg (u z - 1 / 2)]

lemma F_nonneg (hu : Admissible u) (z : ℝ) : 0 ≤ F p c u z := by
  have := (F_bounds p hc hu z).1
  have h0 : 0 ≤ u z * (1 - u z) := mul_nonneg (hu.nonneg z) (by linarith [hu.le_one z])
  nlinarith [p.r_pos]

/-- Lemma 3.1 (pointwise bound): 0 ≤ H[u] ≤ β + 1/4. -/
lemma H_bounds (hu : Admissible u) (z : ℝ) : 0 ≤ H p c u z ∧ H p c u z ≤ 1 + 1 / 4 := by
  unfold H
  exact ⟨by linarith [hu.nonneg z, F_nonneg p hc hu z],
    by linarith [hu.le_one z, F_le_quarter p hc hu z]⟩

/-- Lemma 2.2(c): at a point where u > 0, F[u] ≤ r u  iff  m̄(1 - e^{-s_u}) ≤ u. -/
lemma F_le_ru_iff (z : ℝ) (hpos : 0 < u z) :
    F p c u z ≤ p.r * u z ↔ p.mb * (1 - Real.exp (-(p.κ / c * Iu u z))) ≤ u z := by
  rw [← mS_identity, ← mOf_eq]
  have hm1 := mOf_lt_one p hc (u := u) z
  unfold F
  have hrd : p.r = 1 - p.mb := rfl
  rw [div_le_iff₀ (by linarith), hrd]
  constructor
  · intro h
    have : u z * ((1 - u z) * (1 - mOf p c u z)) ≤ u z * (1 - p.mb) := by linarith
    have := le_of_mul_le_mul_left this hpos
    linarith
  · intro h
    have : (1 - u z) * (1 - mOf p c u z) ≤ 1 - p.mb := by linarith
    nlinarith

/-- Lemma 2.2(c): sufficient condition (κ m̄ / c) I_u ≤ u ⇒ F[u] ≤ r u. -/
lemma F_le_ru_of (z : ℝ) (hpos : 0 < u z) (h : p.κ * p.mb / c * Iu u z ≤ u z) :
    F p c u z ≤ p.r * u z := by
  rw [F_le_ru_iff p hc z hpos]
  have := Real.add_one_le_exp (-(p.κ / c * Iu u z))
  have e : p.κ * p.mb / c * Iu u z = p.mb * (p.κ / c * Iu u z) := by ring
  rw [e] at h
  nlinarith [p.hm0]

end Lemma22

/-! ### Order preservation (Lemma 3.2) and monotonicity in z (Prop. 3.4(a)), pointwise -/

/-- The algebraic core: with g(ν,μ) = ν + ν(1-ν)(1-μ), if 0 ≤ ν' ≤ ν ≤ 1 and 0 < μ ≤ μ' < 1
then g(ν',μ') ≤ g(ν,μ). -/
lemma g_mono {a b mu mv : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1)
    (hmu0 : 0 < mu) (hmumv : mu ≤ mv) (hmv1 : mv < 1) :
    b + b * (1 - b) * (1 - mv) ≤ a + a * (1 - a) * (1 - mu) := by
  have e : (a + a * (1 - a) * (1 - mu)) - (b + b * (1 - b) * (1 - mv))
      = (a - b) * (1 + (1 - a - b) * (1 - mu)) + b * (1 - b) * (mv - mu) := by ring
  have h1 : 0 ≤ 1 + (1 - a - b) * (1 - mu) := by nlinarith
  have h2 : 0 ≤ b * (1 - b) * (mv - mu) :=
    mul_nonneg (mul_nonneg hb0 (by linarith)) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hba) h1]

/-- Lemma 3.2 (pointwise): v ≤ u ⇒ H[v] ≤ H[u]. -/
lemma H_order (p : Params) {c : ℝ} (hc : 0 < c) (hu : Admissible u) (hv : Admissible v)
    (hvu : ∀ z, v z ≤ u z) (z : ℝ) : H p c v z ≤ H p c u z := by
  unfold H F
  exact g_mono (hv.nonneg z) (hvu z) (hu.le_one z) (mOf_pos p hc z)
    (mOf_anti_u p hc hu hv hvu z) (mOf_lt_one p hc z)

/-- Proposition 3.4(a) (pointwise part): u nonincreasing ⇒ H[u] nonincreasing. -/
lemma H_antitone (p : Params) {c : ℝ} (hc : 0 < c) (hu : Admissible u) (hanti : Antitone u) :
    Antitone (H p c u) := by
  intro a b hab
  unfold H F
  exact g_mono (hu.nonneg b) (hanti hab) (hu.le_one a) (mOf_pos p hc a)
    (mOf_monotone p hc hu hab) (mOf_lt_one p hc b)

end CStar
