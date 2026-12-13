/-
  CStarSpine/Final.lean
  30-page manuscript: Theorem 1.4(a) / Proposition 9.3 (uniform window, with the deductions
  c* > βc₀, m̄₁(κ), the explicit bound, c*/c₀ → ∞), Corollary 8.4 = Theorem 1.5(b)
  (monotone, lower semicontinuous, right-continuous c*; closed Λ(κ); m̄_pp), and the consequences
  of Section 10 (Theorem 1.3(ii), Theorem 1.5(c)): 𝒮(κ,1) = (0,∞) without minimum, c* → 0.
  Everything here is proved with zero sorry of its own; it depends on Deep.lean only through
  S_joint_closed, window_criterion, forward_motion_gen, degenerate_wave, degenerate_limit.
-/
import CStarSpine.Uniform

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace CStar

/-- c*(κ, m̄) := inf 𝒮(κ, m̄). -/
def cstar (κ m : ℝ) : ℝ := sInf (Sm κ m)

/-- m̄₁(κ) := 1 - min{1/(16π²), κ²/2048} (Theorem 1.4(a)). -/
def mbar1 (κ : ℝ) : ℝ := 1 - min (1 / (16 * Real.pi ^ 2)) (κ ^ 2 / 2048)

/-- Λ(κ) := {m̄ ∈ (0,1) : c*(κ,m̄) = c₀}, the set of far-field densities with linear determinacy. -/
def Lam (κ : ℝ) : Set ℝ := {m | m ∈ Ioo (0:ℝ) 1 ∧ cstar κ m = 2 * Real.sqrt (1 - m)}

/-- m̄_pp(κ) := inf((0,1) ∖ Λ(κ)). -/
def mpp (κ : ℝ) : ℝ := sInf (Ioo (0:ℝ) 1 \ Lam κ)

/-! ### Basic facts -/

lemma bddBelow_Sm {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) : BddBelow (Sm κ m) :=
  ⟨2 * Real.sqrt (1 - m), fun _ hc => nonexist (⟨κ, m, hκ, hm.1, hm.2⟩ : Params) hc⟩

/-- Theorem 1.1(vi) in the (κ,m̄)-notation: c* ∈ 𝒮 and c* ≥ c₀. -/
theorem cstar_spec {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    cstar κ m ∈ Sm κ m ∧ 2 * Real.sqrt (1 - m) ≤ cstar κ m :=
  let h := part_vi (⟨κ, m, hκ, hm.1, hm.2⟩ : Params)
  ⟨h.1.1, h.2⟩

lemma two_mem_Sm {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) : (2:ℝ) ∈ Sm κ m := by
  have hc0 : (⟨κ, m, hκ, hm.1, hm.2⟩ : Params).c0 < 2 := by
    show 2 * Real.sqrt (1 - m) < 2
    have : Real.sqrt (1 - m) < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith [hm.1]
    linarith
  exact part_iii (⟨κ, m, hκ, hm.1, hm.2⟩ : Params) hc0 (cKappa_lt_two hκ)

lemma cstar_le_two {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) : cstar κ m ≤ 2 :=
  csInf_le (bddBelow_Sm hκ hm) (two_mem_Sm hκ hm)

lemma c0m_pos {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) : 0 < 2 * Real.sqrt (1 - m) := by
  have : 0 < Real.sqrt (1 - m) := Real.sqrt_pos.mpr (by linarith [hm.2])
  linarith

/-! ### Theorem 1.4(a) / Proposition 9.3 -/

/-- Proposition 9.3: no speed in [c₀, βc₀] is admissible, and hence c* > βc₀. -/
theorem pushed_a_core (p : Params) {β : ℝ} (hβ : 1 ≤ β)
    (h1 : 16 * Real.pi ^ 2 * β ^ 2 * p.r ≤ 1) (h2 : 2048 * β ^ 4 * p.r ≤ p.κ ^ 2) :
    (∀ c ∈ Icc p.c0 (β * p.c0), c ∉ S p) ∧ β * p.c0 < sInf (S p) := by
  have hgap : ∀ c ∈ Icc p.c0 (β * p.c0), c ∉ S p := by
    intro c hc
    have hcpos : 0 < c := lt_of_lt_of_le p.c0_pos hc.1
    obtain ⟨hlt, hδ⟩ := uniform_window p hβ h1 h2 hc.1 hc.2
    exact (window_criterion p hcpos (η := 1 / 4) (T := 2 * Real.pi) (by norm_num) (by norm_num)
      (by positivity)).2 hlt hδ
  refine ⟨hgap, ?_⟩
  obtain ⟨hmem, hge⟩ := part_vi p
  by_contra hle
  exact hgap _ ⟨hge, not_lt.mp hle⟩ hmem.1

/-- Theorem 1.4(a) (prose form): for β ≥ 1 and 1-m̄ ≤ min{1/(16π²β²), κ²/(2048β⁴)},
𝒮 ∩ [c₀, βc₀] = ∅ and c* > βc₀. -/
theorem theorem14a (p : Params) {β : ℝ} (hβ : 1 ≤ β)
    (h : p.r ≤ min (1 / (16 * Real.pi ^ 2 * β ^ 2)) (p.κ ^ 2 / (2048 * β ^ 4))) :
    (S p ∩ Icc p.c0 (β * p.c0) = ∅) ∧ β * p.c0 < sInf (S p) := by
  have hb : 0 < β := by linarith
  have hpi := Real.pi_pos
  have h1 : 16 * Real.pi ^ 2 * β ^ 2 * p.r ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 16 * Real.pi ^ 2 * β ^ 2)).mp (le_trans h (min_le_left _ _))
    linarith
  have h2 : 2048 * β ^ 4 * p.r ≤ p.κ ^ 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 2048 * β ^ 4)).mp (le_trans h (min_le_right _ _))
    linarith
  obtain ⟨hg, hs⟩ := pushed_a_core p hβ h1 h2
  refine ⟨?_, hs⟩
  rw [eq_empty_iff_forall_notMem]
  rintro c ⟨hc1, hc2⟩
  exact hg c hc2 hc1

lemma mbar1_lt_one {κ : ℝ} (hκ : 0 < κ) : mbar1 κ < 1 := by
  unfold mbar1
  have : 0 < min (1 / (16 * Real.pi ^ 2)) (κ ^ 2 / 2048) :=
    lt_min (by positivity [Real.pi_pos]) (by positivity)
  linarith

lemma mbar1_pos (κ : ℝ) : 0 < mbar1 κ := by
  unfold mbar1
  have h1 : min (1 / (16 * Real.pi ^ 2)) (κ ^ 2 / 2048) ≤ 1 / (16 * Real.pi ^ 2) := min_le_left _ _
  have hp : (9:ℝ) ≤ Real.pi ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 2; linarith
  have h2 : 1 / (16 * Real.pi ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  linarith

/-- Theorem 1.4(a), consequence β = 1: c* > c₀ for every m̄ ∈ [m̄₁(κ), 1). -/
theorem theorem14a_mbar1 (p : Params) (h : mbar1 p.κ ≤ p.mb) : p.c0 < sInf (S p) := by
  have hr : p.r ≤ min (1 / (16 * Real.pi ^ 2 * (1:ℝ) ^ 2)) (p.κ ^ 2 / (2048 * (1:ℝ) ^ 4)) := by
    unfold mbar1 at h; unfold Params.r; simp only [one_pow, mul_one]; linarith
  have := (theorem14a p (le_refl 1) hr).2
  simpa using this

/-- Theorem 1.4(a), explicit lower bound: for m̄ ≥ m̄₁(κ),
c* > min{1/(2π), (κ/(8√2))^{1/2} (1-m̄)^{1/4}}. -/
theorem theorem14a_explicit (p : Params) (h : mbar1 p.κ ≤ p.mb) :
    min (1 / (2 * Real.pi))
        (Real.sqrt (p.κ / (8 * Real.sqrt 2)) * Real.sqrt (Real.sqrt p.r)) < sInf (S p) := by
  have hr := p.r_pos
  have hs := p.lam_pos
  have hs2 := p.lam_sq
  have hκ := p.hκ
  have hpi := Real.pi_pos
  have hcdef : p.c0 = 2 * p.lam := rfl
  have hlam : p.lam = Real.sqrt p.r := rfl
  set s := p.lam with hsdef
  have hrr : p.r ≤ min (1 / (16 * Real.pi ^ 2)) (p.κ ^ 2 / 2048) := by
    unfold mbar1 at h; unfold Params.r; linarith
  have hr1 : 16 * Real.pi ^ 2 * p.r ≤ 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 16 * Real.pi ^ 2)).mp (le_trans hrr (min_le_left _ _))
    linarith
  have hr2 : 2048 * p.r ≤ p.κ ^ 2 := by
    have := (le_div_iff₀ (by positivity : (0:ℝ) < 2048)).mp (le_trans hrr (min_le_right _ _))
    linarith
  set t := Real.sqrt 2 with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have ht2 : t ^ 2 = 2 := sqrt2_sq
  set b := Real.sqrt (p.κ / (8 * t)) * Real.sqrt s with hb
  have hb0 : 0 ≤ b := by positivity
  have hb2 : b ^ 2 = p.κ / (8 * t) * s := by
    rw [hb, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hs.le]
  have hrs : Real.sqrt (Real.sqrt p.r) = Real.sqrt s := by rw [hlam]
  rw [hrs]
  -- κ ≥ 32 t s
  have hκs : 32 * t * s ≤ p.κ := by
    refine (sq_le_sq₀ (by positivity) hκ.le).mp ?_
    have e : (32 * t * s) ^ 2 = 2048 * p.r := by
      rw [← hs2]; have : (32 * t * s) ^ 2 = 1024 * t ^ 2 * s ^ 2 := by ring
      rw [this, ht2]; ring
    rw [e]; exact hr2
  -- 2s ≤ b
  have h2sb : 2 * s ≤ b := by
    refine (sq_le_sq₀ (by positivity) hb0).mp ?_
    rw [hb2]
    have : 4 * s ^ 2 ≤ p.κ / (8 * t) * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hκs hs.le]
    nlinarith
  have h4s : 4 * Real.pi * s ≤ 1 := by
    have hx0 : 0 ≤ 4 * Real.pi * s := by positivity
    refine (sq_le_one_iff₀ hx0).mp ?_
    have e : (4 * Real.pi * s) ^ 2 = 16 * Real.pi ^ 2 * p.r := by rw [← hs2]; ring
    rw [e]; exact hr1
  set β := min (1 / (4 * Real.pi * s)) (b / (2 * s)) with hβ
  have hβ1 : 1 ≤ β := by
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [le_div_iff₀ (by positivity)]; linarith
  have hβa : β ≤ 1 / (4 * Real.pi * s) := min_le_left _ _
  have hβb : β ≤ b / (2 * s) := min_le_right _ _
  have hβ0 : 0 < β := by linarith
  have hx : 4 * Real.pi * β * s ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hβa (by positivity : (0:ℝ) ≤ 4 * Real.pi * s)
    have e : 1 / (4 * Real.pi * s) * (4 * Real.pi * s) = 1 := by field_simp
    nlinarith
  have hq1 : 16 * Real.pi ^ 2 * β ^ 2 * p.r ≤ 1 := by
    have e : 16 * Real.pi ^ 2 * β ^ 2 * p.r = (4 * Real.pi * β * s) ^ 2 := by rw [← hs2]; ring
    rw [e]
    have : 0 ≤ 4 * Real.pi * β * s := by positivity
    nlinarith
  have h2bs : 2 * β * s ≤ b := by
    have := mul_le_mul_of_nonneg_right hβb (by positivity : (0:ℝ) ≤ 2 * s)
    have e : b / (2 * s) * (2 * s) = b := by field_simp
    nlinarith
  have hq2 : 2048 * β ^ 4 * p.r ≤ p.κ ^ 2 := by
    have h4 : (2 * β * s) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by positivity) h2bs 4
    have hb4 : b ^ 4 = (p.κ / (8 * t) * s) ^ 2 := by rw [← hb2]; ring
    have e1 : (2 * β * s) ^ 4 = 16 * β ^ 4 * p.r ^ 2 := by rw [← hs2]; ring
    have e2 : (p.κ / (8 * t) * s) ^ 2 = p.κ ^ 2 * p.r / 128 := by
      rw [← hs2, mul_pow, div_pow, mul_pow, ht2]; ring
    rw [hb4, e1, e2] at h4
    have : 2048 * β ^ 4 * p.r * p.r ≤ p.κ ^ 2 * p.r := by nlinarith
    exact le_of_mul_le_mul_right this hr
  have hmain := (pushed_a_core p hβ1 hq1 hq2).2
  have e3 : β * p.c0 = min (1 / (2 * Real.pi)) b := by
    rw [hcdef, hβ, show min (1 / (4 * Real.pi * s)) (b / (2 * s)) * (2 * s)
        = min (1 / (4 * Real.pi * s) * (2 * s)) (b / (2 * s) * (2 * s)) from
        min_mul_of_nonneg _ _ (by positivity)]
    congr 1
    · field_simp; ring
    · field_simp
  rw [e3] at hmain
  exact hmain

/-- Theorem 1.4(a), last claim: c*/c₀ → ∞ as m̄ ↑ 1. -/
theorem cstar_ratio_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun m => cstar κ m / (2 * Real.sqrt (1 - m))) (𝓝[<] 1) atTop := by
  rw [tendsto_atTop]
  intro B
  set B' := max B 1 with hB'
  have hB1 : 1 ≤ B' := le_max_right _ _
  have hB0 : 0 < B' := by linarith
  set ε := min (1 / (16 * Real.pi ^ 2 * B' ^ 2)) (κ ^ 2 / (2048 * B' ^ 4)) with hε
  have hpi := Real.pi_pos
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε < 1 := by
    have h1 : ε ≤ 1 / (16 * Real.pi ^ 2 * B' ^ 2) := min_le_left _ _
    have hp : (9:ℝ) ≤ Real.pi ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 2; linarith
    have hB2 : 1 ≤ B' ^ 2 := one_le_pow₀ hB1
    have h2 : 1 / (16 * Real.pi ^ 2 * B' ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    linarith
  filter_upwards [Ioo_mem_nhdsLT (show 1 - ε < 1 by linarith)] with m hm
  have hm0 : 0 < m := by linarith [hm.1]
  have hmI : m ∈ Ioo (0:ℝ) 1 := ⟨hm0, hm.2⟩
  have hr : (⟨κ, m, hκ, hm0, hm.2⟩ : Params).r ≤ min (1 / (16 * Real.pi ^ 2 * B' ^ 2)) (κ ^ 2 / (2048 * B' ^ 4)) := by
    show 1 - m ≤ ε
    linarith [hm.1]
  have := (theorem14a ⟨κ, m, hκ, hm0, hm.2⟩ hB1 hr).2
  rw [le_div_iff₀ (c0m_pos hmI)]
  have h3 : B * (2 * Real.sqrt (1 - m)) ≤ B' * (2 * Real.sqrt (1 - m)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (c0m_pos hmI).le
  exact le_trans h3 this.le

/-! ### Corollary 8.4 = Theorem 1.5(b) -/

/-- (a) c* is non-increasing on (0,1). -/
theorem cstar_anti {κ : ℝ} (hκ : 0 < κ) {m₁ m₂ : ℝ} (h₁ : m₁ ∈ Ioo (0:ℝ) 1) (h₂ : m₂ ∈ Ioo (0:ℝ) 1)
    (hle : m₁ ≤ m₂) : cstar κ m₂ ≤ cstar κ m₁ :=
  csInf_le_csInf (bddBelow_Sm hκ h₂) ⟨_, (cstar_spec hκ h₁).1⟩
    (part_ii (⟨κ, m₁, hκ, h₁.1, h₁.2⟩ : Params) h₂.1 h₂.2 hle)

/-- (a) c* is lower semicontinuous on (0,1). -/
theorem cstar_lsc {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    LowerSemicontinuousAt (cstar κ) m := by
  intro y hy
  by_contra hne
  have hfr : ∃ᶠ x in 𝓝 m, ¬ y < cstar κ x := not_eventually.mp hne
  have hfr2 := hfr.and_eventually (Ioo_mem_nhds hm.1 hm.2)
  obtain ⟨u, hu, hu2⟩ := Filter.exists_seq_forall_of_frequently hfr2
  have hbd : ∀ j, cstar κ (u j) ∈ Icc (0:ℝ) 2 := fun j =>
    ⟨le_trans (c0m_pos (hu2 j).2).le (cstar_spec hκ (hu2 j).2).2, cstar_le_two hκ (hu2 j).2⟩
  obtain ⟨L, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (0:ℝ) 2) hbd
  have hum : Tendsto (u ∘ φ) atTop (𝓝 m) := hu.comp hφ.tendsto_atTop
  have hc0t : Tendsto (fun j => 2 * Real.sqrt (1 - (u ∘ φ) j)) atTop (𝓝 (2 * Real.sqrt (1 - m))) :=
    ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub hum)).const_mul 2
  have hLlow : 2 * Real.sqrt (1 - m) ≤ L :=
    le_of_tendsto_of_tendsto' hc0t hlim (fun j => (cstar_spec hκ (hu2 (φ j)).2).2)
  have hLy : L ≤ y := le_of_tendsto hlim (Eventually.of_forall fun j => not_lt.mp (hu2 (φ j)).1)
  have hLS : L ∈ Sm κ m :=
    S_joint_closed hκ (mj := u ∘ φ) (fun j => (hu2 (φ j)).2) hm hum
      (cj := fun j => cstar κ (u (φ j))) (fun j => (cstar_spec hκ (hu2 (φ j)).2).1) hlim
      (lt_of_lt_of_le (c0m_pos hm) hLlow)
  have := csInf_le (bddBelow_Sm hκ hm) hLS
  have h' : cstar κ m ≤ L := this
  linarith

/-- (a) c* is right-continuous on (0,1) (lower semicontinuity + monotonicity). -/
theorem cstar_right_cont {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    ContinuousWithinAt (cstar κ) (Ici m) m := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · exact (cstar_lsc hκ hm a ha).filter_mono nhdsWithin_le_nhds
  · filter_upwards [Ico_mem_nhdsGE hm.2] with x hx
    exact lt_of_le_of_lt (cstar_anti hκ hm ⟨lt_of_lt_of_le hm.1 hx.1, hx.2⟩ hx.1) hb

/-- (b) Λ(κ) is relatively closed in (0,1): Λ(κ) = C ∩ (0,1) for a closed C. -/
theorem Lam_closed {κ : ℝ} (hκ : 0 < κ) : ∃ C : Set ℝ, IsClosed C ∧ Lam κ = C ∩ Ioo 0 1 := by
  refine ⟨closure (Lam κ), isClosed_closure, ?_⟩
  ext m
  constructor
  · intro h; exact ⟨subset_closure h, h.1⟩
  · rintro ⟨hc, hm⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hc
    refine ⟨hm, ?_⟩
    have hmem : ∀ j, 2 * Real.sqrt (1 - u j) ∈ Sm κ (u j) := fun j => by
      have := (cstar_spec hκ (hu j).1).1
      rwa [(hu j).2] at this
    have hc0t : Tendsto (fun j => 2 * Real.sqrt (1 - u j)) atTop (𝓝 (2 * Real.sqrt (1 - m))) :=
      ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub hlim)).const_mul 2
    have hS := S_joint_closed hκ (mj := u) (fun j => (hu j).1) hm hlim hmem hc0t (c0m_pos hm)
    have h1 : cstar κ m ≤ 2 * Real.sqrt (1 - m) := csInf_le (bddBelow_Sm hκ hm) hS
    exact le_antisymm h1 (cstar_spec hκ hm).2

/-- (b) Λ(κ) ⊇ (0, 2/(κ+2)]. -/
theorem Lam_contains {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm0 : 0 < m) (hm : m ≤ 2 / (κ + 2)) :
    m ∈ Lam κ := by
  have hm1 : m < 1 := by
    have : 2 / (κ + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  refine ⟨⟨hm0, hm1⟩, ?_⟩
  set p : Params := ⟨κ, m, hκ, hm0, hm1⟩ with hp
  have hS : S p = Ici p.c0 := by
    rcases lt_or_eq_of_le hm with h | h
    · exact part_iv p h
    · exact (borderline p h).2
  show sInf (S p) = p.c0
  rw [hS, csInf_Ici]

/-- (b) Λ(κ) ∩ [m̄₁(κ), 1) = ∅. -/
theorem Lam_disjoint {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm : mbar1 κ ≤ m) (hm1 : m < 1) :
    m ∉ Lam κ := by
  intro h
  have hm0 : 0 < m := lt_of_lt_of_le (mbar1_pos κ) hm
  have := theorem14a_mbar1 (⟨κ, m, hκ, hm0, hm1⟩ : Params) hm
  have h2 : cstar κ m = 2 * Real.sqrt (1 - m) := h.2
  have h3 : sInf (S (⟨κ, m, hκ, hm0, hm1⟩ : Params)) = 2 * Real.sqrt (1 - m) := h2
  have h4 : (⟨κ, m, hκ, hm0, hm1⟩ : Params).c0 = 2 * Real.sqrt (1 - m) := rfl
  linarith

/-- (b) 2/(κ+2) ≤ m̄_pp(κ) < m̄₁(κ), and linear determinacy holds at m̄_pp(κ) itself. -/
theorem mpp_spec {κ : ℝ} (hκ : 0 < κ) :
    2 / (κ + 2) ≤ mpp κ ∧ mpp κ < mbar1 κ ∧ mpp κ ∈ Lam κ := by
  have hk2 : 0 < 2 / (κ + 2) := by positivity
  have hmb : mbar1 κ ∈ Ioo (0:ℝ) 1 ∪ ∅ := Or.inl ⟨mbar1_pos κ, mbar1_lt_one hκ⟩
  have hPmem : mbar1 κ ∈ Ioo (0:ℝ) 1 \ Lam κ :=
    ⟨⟨mbar1_pos κ, mbar1_lt_one hκ⟩, Lam_disjoint hκ le_rfl (mbar1_lt_one hκ)⟩
  have hbdd : BddBelow (Ioo (0:ℝ) 1 \ Lam κ) := ⟨0, fun x hx => hx.1.1.le⟩
  have hle1 : mpp κ ≤ mbar1 κ := csInf_le hbdd hPmem
  have hge : 2 / (κ + 2) ≤ mpp κ := by
    refine le_csInf ⟨_, hPmem⟩ (fun x hx => ?_)
    by_contra hlt
    exact hx.2 (Lam_contains hκ hx.1.1 (le_of_lt (not_le.mp hlt)))
  have hmI : mpp κ ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le hk2 hge, lt_of_le_of_lt hle1 (mbar1_lt_one hκ)⟩
  have hmL : mpp κ ∈ Lam κ := by
    by_contra hnot
    obtain ⟨C, hC, hLC⟩ := Lam_closed hκ
    have hnC : mpp κ ∉ C := fun hc => hnot (by rw [hLC]; exact ⟨hc, hmI⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC.isOpen_compl _ hnC
    set δ := min (ε / 2) (mpp κ / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith [hmI.1])
    have hx : mpp κ - δ ∈ Ioo (0:ℝ) 1 \ Lam κ := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have := min_le_right (ε / 2) (mpp κ / 2); linarith [hmI.1]
      · linarith [hmI.2]
      · intro hL
        rw [hLC] at hL
        apply hball (show mpp κ - δ ∈ Metric.ball (mpp κ) ε from ?_) hL.1
        rw [Metric.mem_ball, Real.dist_eq]
        have := min_le_left (ε / 2) (mpp κ / 2)
        rw [abs_of_neg (by linarith)]; linarith
    have h' : mpp κ ≤ mpp κ - δ := csInf_le hbdd hx
    linarith
  refine ⟨hge, ?_, hmL⟩
  refine lt_of_le_of_ne hle1 (fun h => ?_)
  rw [h] at hmL
  exact hPmem.2 hmL

/-! ### Section 10: Theorem 1.3(ii) and Theorem 1.5(c) -/

/-- Theorem 1.3 (conclusion): 𝒮(κ, 1) = (0, ∞). -/
theorem S_degenerate {κ : ℝ} (hκ : 0 < κ) : Sm κ 1 = Ioi 0 := by
  ext c
  constructor
  · rintro ⟨hc, -⟩; exact hc
  · intro hc
    obtain ⟨⟨N, M, hw, -⟩, -⟩ := degenerate_wave hκ (c := c) hc
    exact ⟨hc, N, M, hw⟩

/-- Theorem 1.3 (conclusion): c₀ = 2√(1-1) = 0 is the infimum of 𝒮(κ,1), is not attained, and
there is no minimal speed. -/
theorem no_min_degenerate {κ : ℝ} (hκ : 0 < κ) :
    sInf (Sm κ 1) = 2 * Real.sqrt (1 - 1) ∧ ¬ ∃ c, IsLeast (Sm κ 1) c := by
  rw [S_degenerate hκ]
  refine ⟨by simp, ?_⟩
  rintro ⟨c, hc, hlow⟩
  have hc0 : (0:ℝ) < c := hc
  have : c / 2 ∈ Ioi (0:ℝ) := by simp only [mem_Ioi]; linarith
  have := hlow this
  linarith

/-- Theorem 10.7 ⇒ Theorem 1.5(c): c*(κ, m̄) → 0 as m̄ ↑ 1 (so c*(κ,·) is also left-continuous at
m̄ = 1 with the value c*(κ,1) = inf 𝒮(κ,1) = 0). -/
theorem cstar_tendsto_zero {κ : ℝ} (hκ : 0 < κ) : Tendsto (cstar κ) (𝓝[<] 1) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with m hm
    exact lt_of_lt_of_le ha (le_trans (c0m_pos hm).le (cstar_spec hκ hm).2) |> fun h => by
      have := (cstar_spec hκ hm).2; have := c0m_pos hm; linarith
  · obtain ⟨mc, hmc0, hmc1, h⟩ := degenerate_limit hκ (c := b / 2) (half_pos hb)
    filter_upwards [Ioo_mem_nhdsLT hmc1] with m hm
    have hmI : m ∈ Ioo (0:ℝ) 1 := ⟨lt_trans hmc0 hm.1, hm.2⟩
    have := csInf_le (bddBelow_Sm hκ hmI) (h m hm.1.le hm.2)
    have h' : cstar κ m ≤ b / 2 := this
    linarith

theorem cstar_one {κ : ℝ} (hκ : 0 < κ) : cstar κ 1 = 0 := by
  unfold cstar; rw [S_degenerate hκ, csInf_Ioi]

/-- Theorem 1.5(c) in one line: c*(κ,·) is left-continuous at m̄ = 1. -/
theorem cstar_left_cont_one {κ : ℝ} (hκ : 0 < κ) : ContinuousWithinAt (cstar κ) (Iio 1) 1 := by
  rw [ContinuousWithinAt, cstar_one hκ]; exact cstar_tendsto_zero hκ

/-- Theorems 1.4(a) + 1.5(c): c₀ ≪ c* → 0 as m̄ ↑ 1. -/
theorem cstar_slow_to_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun m => cstar κ m / (2 * Real.sqrt (1 - m))) (𝓝[<] 1) atTop ∧
      Tendsto (cstar κ) (𝓝[<] 1) (𝓝 0) :=
  ⟨cstar_ratio_tendsto hκ, cstar_tendsto_zero hκ⟩

end CStar
