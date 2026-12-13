/-
  CStarSpine/Uniform.lean
  Proposition 9.3 (uniform window near m̄ = 1): pure real-inequality algebra, zero sorry.
-/
import CStarSpine.Pushed

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace CStar

lemma log_le_div_exp {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
  rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

/-- √2 facts. -/
lemma sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- Proposition 9.3, core: for β ≥ 1 and r small, every c ∈ [c₀, βc₀] satisfies the window
hypotheses with η = 1/4, T = 2π. -/
theorem uniform_window (p : Params) {β c : ℝ} (hβ : 1 ≤ β)
    (h1 : 16 * Real.pi ^ 2 * β ^ 2 * p.r ≤ 1) (h2 : 2048 * β ^ 4 * p.r ≤ p.κ ^ 2)
    (hc0 : p.c0 ≤ c) (hc1 : c ≤ β * p.c0) :
    4 * (1 - 1 / 4) * p.r ≤ c ^ 2 ∧
      Real.pi ^ 2 / (2 * Real.pi) ^ 2 ≤ deltaW p c (1 / 4) (2 * Real.pi) := by
  have hr := p.r_pos
  have hs := p.lam_pos
  have hs2 := p.lam_sq
  have hcdef : p.c0 = 2 * p.lam := rfl
  set s := p.lam with hsdef
  have hκ := p.hκ
  have hpi := Real.pi_gt_three
  have hcs : 2 * s ≤ c := by rw [← hcdef]; exact hc0
  have hcβ : c ≤ 2 * β * s := by rw [hcdef] at hc1; linarith
  have hc : 0 < c := by linarith
  have hc2 : 4 * p.r ≤ c ^ 2 := by nlinarith
  refine ⟨by linarith, ?_⟩
  -- 4πβs ≤ 1
  have hx : 4 * Real.pi * β * s ≤ 1 := by
    have hx0 : 0 ≤ 4 * Real.pi * β * s := by positivity
    have : (4 * Real.pi * β * s) ^ 2 ≤ 1 := by
      have e : (4 * Real.pi * β * s) ^ 2 = 16 * Real.pi ^ 2 * β ^ 2 * p.r := by rw [← hs2]; ring
      rw [e]; exact h1
    exact (sq_le_one_iff₀ hx0).mp this
  -- κ ≥ 32√2 β² s
  set t := Real.sqrt 2 with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t ^ 2 = 2 := sqrt2_sq
  have hκs : 32 * t * β ^ 2 * s ≤ p.κ := by
    refine (sq_le_sq₀ (by positivity) hκ.le).mp ?_
    have e : (32 * t * β ^ 2 * s) ^ 2 = 2048 * β ^ 4 * p.r := by
      rw [← hs2]; have : (32 * t * β ^ 2 * s) ^ 2 = 1024 * t ^ 2 * β ^ 4 * s ^ 2 := by ring
      rw [this, ht2]; ring
    rw [e]; exact h2
  -- window quantities
  set sq := Real.sqrt (c ^ 2 - 4 * (1 - 1 / 4) * p.r) with hsq
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hsqc : sq ≤ c := Real.sqrt_le_iff.mpr ⟨hc.le, by nlinarith⟩
  have hw : wPlus p c (1 / 4) = (c + sq) / 2 := rfl
  have hw0 : 0 < wPlus p c (1 / 4) := by rw [hw]; linarith
  have hwc : wPlus p c (1 / 4) ≤ c := by rw [hw]; linarith
  have hwT : wPlus p c (1 / 4) * (2 * Real.pi) ≤ 1 := by
    have : wPlus p c (1 / 4) * (2 * Real.pi) ≤ c * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hwc (by positivity)
    nlinarith [Real.pi_pos]
  have hexp : Real.exp (-1) ≤ Real.exp (-(wPlus p c (1 / 4) * (2 * Real.pi))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hE1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hlow : p.κ * (1 / 4) * Real.exp (-1) / (4 * β ^ 2 * p.r) ≤ Kw p c (1 / 4) (2 * Real.pi) := by
    unfold Kw
    apply div_le_div₀ (by have := Real.exp_pos (-(wPlus p c (1 / 4) * (2 * Real.pi))); positivity)
      (by have := mul_le_mul_of_nonneg_left hexp (by positivity : (0:ℝ) ≤ p.κ * (1 / 4)); linarith)
      (by positivity)
    have hcsq : c ^ 2 ≤ 4 * β ^ 2 * p.r := by
      rw [← hs2]; have := pow_le_pow_left₀ hc.le hcβ 2; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hwc hc.le]
  -- lower bound ≥ log (2/r)
  have hlog : Real.log (2 / p.r) ≤ 2 * t / (Real.exp 1 * s) := by
    have e1 : 2 / p.r = (t / s) ^ 2 := by rw [div_pow, ht2, ← hs2]
    have hts : 0 < t / s := by positivity
    rw [e1, Real.log_pow]
    have := log_le_div_exp hts
    push_cast
    calc (2:ℝ) * Real.log (t / s) ≤ 2 * (t / s / Real.exp 1) := by linarith
      _ = 2 * t / (Real.exp 1 * s) := by field_simp
  have hge : 2 * t / (Real.exp 1 * s) ≤ p.κ * (1 / 4) * Real.exp (-1) / (4 * β ^ 2 * p.r) := by
    have e1 : 2 * t / (Real.exp 1 * s) = (32 * t * β ^ 2 * s) / (16 * Real.exp 1 * β ^ 2 * s ^ 2) := by
      field_simp; ring
    have e2 : p.κ * (1 / 4) * Real.exp (-1) / (4 * β ^ 2 * p.r) = p.κ / (16 * Real.exp 1 * β ^ 2 * s ^ 2) := by
      rw [Real.exp_neg, ← hs2]; field_simp; ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hκs (by positivity)
  have hK : Real.log (2 / p.r) ≤ Kw p c (1 / 4) (2 * Real.pi) := le_trans hlog (le_trans hge hlow)
  have hEw : Ew p c (1 / 4) (2 * Real.pi) ≤ p.mb / 2 := by
    unfold Ew
    have h3 : Real.exp (-Kw p c (1 / 4) (2 * Real.pi)) ≤ p.r / 2 := by
      calc Real.exp (-Kw p c (1 / 4) (2 * Real.pi)) ≤ Real.exp (-Real.log (2 / p.r)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = p.r / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    calc p.mb / p.r * Real.exp (-Kw p c (1 / 4) (2 * Real.pi)) ≤ p.mb / p.r * (p.r / 2) :=
          mul_le_mul_of_nonneg_left h3 (by have := p.hm0; positivity)
      _ = p.mb / 2 := by field_simp
  have hEw0 := Ew_nonneg p c (1 / 4) (2 * Real.pi)
  have hm1 := p.hm1
  have hd : (1 - 1 / 4 : ℝ) / (1 + Ew p c (1 / 4) (2 * Real.pi)) ≥ 1 / 2 := by
    rw [ge_iff_le, le_div_iff₀ (by linarith)]; linarith
  have hc4 : c ^ 2 / 4 ≤ 1 / 16 := by
    have hcsq : c ^ 2 ≤ 4 * β ^ 2 * p.r := by
      rw [← hs2]; have := pow_le_pow_left₀ hc.le hcβ 2; nlinarith
    have hp9 : (9:ℝ) ≤ Real.pi ^ 2 := by have := pow_le_pow_left₀ (by norm_num) hpi.le 2; linarith
    have hbr : 0 ≤ β ^ 2 * p.r := by positivity
    have := mul_le_mul_of_nonneg_right hp9 hbr
    have e : 16 * Real.pi ^ 2 * β ^ 2 * p.r = 16 * (Real.pi ^ 2 * (β ^ 2 * p.r)) := by ring
    have e2 : 4 * β ^ 2 * p.r = 4 * (β ^ 2 * p.r) := by ring
    rw [e] at h1; rw [e2] at hcsq
    linarith
  have hpi2 : Real.pi ^ 2 / (2 * Real.pi) ^ 2 = 1 / 4 := by
    have := Real.pi_pos.ne'; field_simp; ring
  rw [hpi2]
  unfold deltaW
  linarith

end CStar
