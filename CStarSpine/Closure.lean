/-
  CStarSpine/Closure.lean
  23-page manuscript additions: Theorem 1.1(vi) (closedness ⇒ minimum exists), the borderline
  m̄ = 2/(κ+2), Proposition 9.1 / Corollary 9.2 / Theorem 1.4 (window criterion, pushed fronts),
  Proposition 5.4 / Theorem 1.3 (forward motion).
-/
import CStarSpine.Shooting

open Real Set Filter Topology Finset

noncomputable section
set_option linter.unusedSectionVars false

namespace CStar

/-! ### Closedness, minimal speed, borderline (machine-checked *_of versions) -/

/-- 𝒮 is closed in (0, ∞) (Theorem 1.1(vi), sequential form). -/
def SClosedPos (p : Params) : Prop :=
  ∀ (u : ℕ → ℝ), (∀ j, u j ∈ S p) → ∀ c, Tendsto u atTop (𝓝 c) → 0 < c → c ∈ S p

/-- Theorem 1.1(vi): closedness + 𝒮 ⊆ [c₀,∞) + 𝒮 ≠ ∅ ⇒ the minimum c* = min 𝒮 exists, c* ≥ c₀. -/
theorem min_exists_of (p : Params) (hcl : SClosedPos p) (hnon : ∀ c ∈ S p, p.c0 ≤ c)
    (hne : (S p).Nonempty) : IsLeast (S p) (sInf (S p)) ∧ p.c0 ≤ sInf (S p) := by
  have hbdd : BddBelow (S p) := ⟨p.c0, fun c hc => hnon c hc⟩
  have hge : p.c0 ≤ sInf (S p) := le_csInf hne hnon
  obtain ⟨u, -, hlim, hu⟩ := exists_seq_tendsto_sInf (α := ℝ) hne hbdd
  exact ⟨⟨hcl u hu _ hlim (lt_of_lt_of_le p.c0_pos hge), fun c hc => csInf_le hbdd hc⟩, hge⟩

/-- At the borderline m̄ = 2/(κ+2): c₀ = c_κ. -/
lemma c0_eq_cKappa (p : Params) (h : p.mb = 2 / (p.κ + 2)) : p.c0 = cKappa p.κ := by
  have hκ := p.hκ
  have h1 := cKappa_sq hκ; have h2 := p.c0_sq
  have e : p.c0 ^ 2 = cKappa p.κ ^ 2 := by
    rw [h1, h2]; unfold Params.r; rw [h]; field_simp; ring
  exact (sq_eq_sq₀ p.c0_pos.le (cKappa_pos hκ).le).mp e

/-- Borderline (Remark 8.2 / Theorem 1.1(iv) at m̄ = 2/(κ+2)): closedness + (c_κ,∞) ⊆ 𝒮 +
𝒮 ⊆ [c₀,∞) ⇒ c₀ ∈ 𝒮 and 𝒮 = [c₀, ∞). -/
theorem borderline_of (p : Params) (h : p.mb = 2 / (p.κ + 2)) (hcl : SClosedPos p)
    (hnon : ∀ c ∈ S p, p.c0 ≤ c) (hiii : ∀ c, p.c0 < c → cKappa p.κ < c → c ∈ S p) :
    p.c0 ∈ S p ∧ S p = Ici p.c0 := by
  have heq := c0_eq_cKappa p h
  have hmem : ∀ j : ℕ, p.c0 + 1 / ((j : ℝ) + 1) ∈ S p := fun j => by
    have : 0 < 1 / ((j : ℝ) + 1) := by positivity
    exact hiii _ (by linarith) (by rw [← heq]; linarith)
  have hlim : Tendsto (fun j : ℕ => p.c0 + 1 / ((j : ℝ) + 1)) atTop (𝓝 p.c0) := by
    have h1 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := p.c0)).add h1
  have h0 : p.c0 ∈ S p := hcl _ hmem _ hlim p.c0_pos
  refine ⟨h0, ?_⟩
  ext c; constructor
  · exact hnon c
  · intro hc
    rcases eq_or_lt_of_le (show p.c0 ≤ c from hc) with e | e
    · rw [← e]; exact h0
    · exact hiii c e (by rw [← heq]; exact e)

/-! ### Window criterion quantities (Proposition 9.1) -/

def wPlus (p : Params) (c η : ℝ) : ℝ := (c + Real.sqrt (c ^ 2 - 4 * (1 - η) * p.r)) / 2
def Kw (p : Params) (c η T : ℝ) : ℝ := p.κ * η * Real.exp (-(wPlus p c η * T)) / (c * wPlus p c η)
def Ew (p : Params) (c η T : ℝ) : ℝ := p.mb / p.r * Real.exp (-Kw p c η T)
def deltaW (p : Params) (c η T : ℝ) : ℝ := (1 - η) / (1 + Ew p c η T) - c ^ 2 / 4

lemma wPlus_pos (p : Params) {c η : ℝ} (hc : 0 < c) : 0 < wPlus p c η := by
  unfold wPlus; have := Real.sqrt_nonneg (c ^ 2 - 4 * (1 - η) * p.r); linarith

lemma Ew_nonneg (p : Params) (c η T : ℝ) : 0 ≤ Ew p c η T := by
  unfold Ew; have := p.hm0; have := p.r_pos; positivity

/-- Corollary 9.2 (monotonicity): δ is nonincreasing in c on {c > 0 : c² ≥ 4(1-η)r}. -/
theorem deltaW_anti (p : Params) {c c' η T : ℝ} (hc : 0 < c) (hcc : c ≤ c') (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (hT : 0 ≤ T) (harg : 4 * (1 - η) * p.r ≤ c ^ 2) :
    deltaW p c' η T ≤ deltaW p c η T := by
  have hc' : 0 < c' := lt_of_lt_of_le hc hcc
  have hw : wPlus p c η ≤ wPlus p c' η := by
    unfold wPlus
    have : Real.sqrt (c ^ 2 - 4 * (1 - η) * p.r) ≤ Real.sqrt (c' ^ 2 - 4 * (1 - η) * p.r) :=
      Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have hw0 := wPlus_pos p (η := η) hc
  have hw0' := wPlus_pos p (η := η) hc'
  have hK : Kw p c' η T ≤ Kw p c η T := by
    unfold Kw
    have hnum : p.κ * η * Real.exp (-(wPlus p c' η * T)) ≤ p.κ * η * Real.exp (-(wPlus p c η * T)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (mul_nonneg p.hκ.le hη0)
    have hden : c * wPlus p c η ≤ c' * wPlus p c' η := mul_le_mul hcc hw hw0.le hc'.le
    have h0 : 0 ≤ p.κ * η * Real.exp (-(wPlus p c η * T)) := by have := p.hκ; positivity
    calc p.κ * η * Real.exp (-(wPlus p c' η * T)) / (c' * wPlus p c' η)
        ≤ p.κ * η * Real.exp (-(wPlus p c η * T)) / (c' * wPlus p c' η) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ p.κ * η * Real.exp (-(wPlus p c η * T)) / (c * wPlus p c η) :=
          div_le_div_of_nonneg_left h0 (by positivity) hden
  have hE : Ew p c η T ≤ Ew p c' η T := by
    unfold Ew
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (by have := p.hm0; have := p.r_pos; positivity)
  unfold deltaW
  have h1 : (1 - η) / (1 + Ew p c' η T) ≤ (1 - η) / (1 + Ew p c η T) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith [Ew_nonneg p c η T]) (by linarith)
  nlinarith

/-- Corollary 9.2, logical skeleton (machine-checked): the window criterion at c₁ ≥ c₀ excludes
every speed in [c₀, c₁]. -/
theorem cor_window_of (p : Params) {η T c₁ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hT : 0 < T)
    (hwin : ∀ c, 0 < c → 4 * (1 - η) * p.r ≤ c ^ 2 →
      Real.pi ^ 2 / T ^ 2 ≤ deltaW p c η T → c ∉ S p)
    (hc1 : p.c0 ≤ c₁) (hδ : Real.pi ^ 2 / T ^ 2 ≤ deltaW p c₁ η T) :
    ∀ c ∈ Icc p.c0 c₁, c ∉ S p := by
  intro c ⟨h1, h2⟩
  have hc : 0 < c := lt_of_lt_of_le p.c0_pos h1
  have harg : 4 * (1 - η) * p.r ≤ c ^ 2 := by
    have := p.c0_sq; have := p.r_pos; nlinarith [p.c0_pos]
  exact hwin c hc harg (le_trans hδ (deltaW_anti p hc h2 hη0.le hη1.le hT.le harg))

/-- Theorem 1.4, logical skeleton (machine-checked): if 𝒮 ∩ [c₀,c₁] = ∅ with c₁ > c₀, 𝒮 ⊆ [c₀,∞),
𝒮 ≠ ∅ and 𝒮 is closed in (0,∞), then c* = min 𝒮 exists and c* > c₁ > c₀ (linear determinacy
fails). -/
theorem theorem14_of (p : Params) {c₁ : ℝ} (hc1 : p.c0 < c₁) (hgap : ∀ c ∈ Icc p.c0 c₁, c ∉ S p)
    (hcl : SClosedPos p) (hnon : ∀ c ∈ S p, p.c0 ≤ c) (hne : (S p).Nonempty) :
    IsLeast (S p) (sInf (S p)) ∧ c₁ < sInf (S p) ∧ p.c0 < sInf (S p) := by
  obtain ⟨hmin, -⟩ := min_exists_of p hcl hnon hne
  have hgt : ∀ c ∈ S p, c₁ < c := fun c hc => by
    by_contra h; rw [not_lt] at h; exact hgap c ⟨hnon c hc, h⟩ hc
  have := hgt _ hmin.1
  exact ⟨hmin, this, lt_trans hc1 this⟩

/-! ### Exact numerics for Theorem 1.4 (machine-checked) -/

lemma exp_le_taylor_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2) :
    Real.exp x ≤ (∑ i ∈ range 10, (x / 2) ^ i / (i.factorial : ℝ) +
      (x / 2) ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10))) ^ 2 := by
  have hh : |x / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hb := Real.exp_bound hh (n := 10) (by norm_num)
  have habs : |x / 2| = x / 2 := abs_of_nonneg (by linarith)
  rw [habs] at hb
  have hup := (abs_le.mp hb).2
  have e : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  rw [e]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by push_cast at hup ⊢; linarith) 2

lemma exp_le_taylor_four {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 4) :
    Real.exp x ≤ (∑ i ∈ range 10, (x / 4) ^ i / (i.factorial : ℝ) +
      (x / 4) ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * 10))) ^ 4 := by
  have hh : |x / 4| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hb := Real.exp_bound hh (n := 10) (by norm_num)
  have habs : |x / 4| = x / 4 := abs_of_nonneg (by linarith)
  rw [habs] at hb
  have hup := (abs_le.mp hb).2
  have e : Real.exp x = Real.exp (x / 4) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by push_cast at hup ⊢; linarith) 4

/-- Generic numerical certificate for the window criterion at one speed. -/
theorem deltaW_ge_of (p : Params) {c η T sHi XHi KLo YLo : ℝ} (hc : 0 < c) (hη1 : η < 1)
    (hT : 0 < T) (hs0 : 0 ≤ sHi) (hs : c ^ 2 - 4 * (1 - η) * p.r ≤ sHi ^ 2)
    (hX : Real.exp ((c + sHi) / 2 * T) ≤ XHi)
    (hK : KLo ≤ p.κ * η / (c * XHi * ((c + sHi) / 2))) (hη0 : 0 < η)
    (hY0 : 0 < YLo) (hY : YLo ≤ Real.exp KLo)
    (hfin : 3.141593 ^ 2 / T ^ 2 ≤ (1 - η) / (1 + p.mb / p.r / YLo) - c ^ 2 / 4) :
    Real.pi ^ 2 / T ^ 2 ≤ deltaW p c η T := by
  have hr := p.r_pos; have hm := p.hm0; have hκ := p.hκ
  have hsq : Real.sqrt (c ^ 2 - 4 * (1 - η) * p.r) ≤ sHi := Real.sqrt_le_iff.mpr ⟨hs0, hs⟩
  have hw : wPlus p c η ≤ (c + sHi) / 2 := by unfold wPlus; linarith
  have hw0 := wPlus_pos p (η := η) hc
  have hexp : Real.exp (wPlus p c η * T) ≤ XHi :=
    le_trans (Real.exp_le_exp.mpr (by nlinarith)) hX
  have hX0 : 0 < XHi := lt_of_lt_of_le (Real.exp_pos _) hexp
  have hKge : KLo ≤ Kw p c η T := by
    unfold Kw
    rw [Real.exp_neg, ← div_eq_mul_inv, div_div]
    refine le_trans hK ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc Real.exp (wPlus p c η * T) * (c * wPlus p c η)
        = c * Real.exp (wPlus p c η * T) * wPlus p c η := by ring
      _ ≤ c * XHi * ((c + sHi) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hc.le) hw hw0.le (by positivity)
  have hE : Ew p c η T ≤ p.mb / p.r / YLo := by
    unfold Ew
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (by positivity) hY0
    exact le_trans hY (Real.exp_le_exp.mpr hKge)
  have hpi : Real.pi ^ 2 / T ^ 2 ≤ 3.141593 ^ 2 / T ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
  unfold deltaW
  have : (1 - η) / (1 + p.mb / p.r / YLo) ≤ (1 - η) / (1 + Ew p c η T) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith [Ew_nonneg p c η T]) (by linarith)
  linarith

end CStar
