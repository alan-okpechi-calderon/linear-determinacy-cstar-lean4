/-
  CStarSpine/Beyond.lean

  MAT26 additions to the revised manuscript, assembled on top of the spine:
    * Theorem thm:beyond  : m̄ ≤ m̄^#(κ) = 52/(25κ+52)  ⇒  c₀ ∈ 𝒮(κ,m̄) and 𝒮(κ,m̄) = [c₀,∞)
    * Corollary cor:beyond(a)–(d)
    * Proposition 8.5 / Theorem 1.5(d): the threshold function Φ(c) = min{m̄ : c ∈ 𝒮(κ,m̄)},
      parts (a), (c), (d) (in the sharpened form of cor:beyond(d)) and (f).
  Everything here is proved with ZERO \`sorry\` of its own.  It depends on Deep.lean only through
  beyond_barriers, exists_profile_of_barriers, forward, nonexist, cont_monotone (via part_ii,
  part_iii), S_joint_closed, degenerate_limit and window_criterion (via theorem14a_explicit);
  the pure inequalities come from BeyondCore.lean, which is sorry-free and Deep-free.
-/
import CStarSpine.Final
import CStarSpine.BeyondCore

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace CStar

/-- c^#(κ) < c_κ (Theorem thm:beyond). Sorry-free. -/
lemma cSharp_lt_cKappa {κ : ℝ} (hκ : 0 < κ) : cSharp κ < cKappa κ := cSharp_lt_two_sqrt hκ

/-! ### Theorem thm:beyond -/

/-- Theorem thm:beyond, first claim: if m̄ ≤ m̄^#(κ) then c₀ ∈ 𝒮(κ, m̄). -/
theorem beyond_in_S (p : Params) (h : p.mb ≤ mSharp p.κ) : p.c0 ∈ S p := by
  have hb : p.κ * p.mb ≤ 52 / 25 * p.r := (le_mSharp_iff p.hκ).mp h
  obtain ⟨nup, nup1, nup2, nlo, nlo1, nlo2, Ku, Kl, hu, hl, hord, hanti, htop, hne⟩ :=
    beyond_barriers p hb
  obtain ⟨n, hn, -⟩ := exists_profile_of_barriers p p.c0_pos hu hl hord hanti htop hne
  exact forward p p.c0_pos hn

/-- Monotonicity of 𝒮 in m̄ (Theorem 1.1(ii)) in the (κ, m̄)-notation. -/
lemma Sm_mono {κ : ℝ} (hκ : 0 < κ) {m₁ m₂ : ℝ} (h0 : 0 < m₁) (h1 : m₂ < 1) (h : m₁ ≤ m₂)
    {c : ℝ} (hc : c ∈ Sm κ m₁) : c ∈ Sm κ m₂ :=
  part_ii (⟨κ, m₁, hκ, h0, lt_of_le_of_lt h h1⟩ : Params) (lt_of_lt_of_le h0 h) h1 h hc

/-- Every c ≥ 2 is an admissible speed (Theorem 1.1(iii)). -/
lemma ge_two_mem_Sm {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) {c : ℝ} (hc : 2 ≤ c) :
    c ∈ Sm κ m := by
  have hc0 : (⟨κ, m, hκ, hm.1, hm.2⟩ : Params).c0 < 2 := by
    show 2 * Real.sqrt (1 - m) < 2
    have : Real.sqrt (1 - m) < 1 := by
      rw [Real.sqrt_lt' one_pos]; linarith [hm.1]
    linarith
  exact part_iii (⟨κ, m, hκ, hm.1, hm.2⟩ : Params) (lt_of_lt_of_le hc0 hc)
    (lt_of_lt_of_le (cKappa_lt_two hκ) hc)

lemma beyond_mem_Sm {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm0 : 0 < m) (h : m ≤ mSharp κ) :
    2 * Real.sqrt (1 - m) ∈ Sm κ m :=
  beyond_in_S ⟨κ, m, hκ, hm0, lt_of_le_of_lt h (mSharp_lt_one hκ)⟩ h

/-- 2√(1 - (1 - c²/4)) = c for c ≥ 0. -/
lemma two_sqrt_one_sub {c : ℝ} (hc : 0 ≤ c) : 2 * Real.sqrt (1 - (1 - c ^ 2 / 4)) = c := by
  have : 1 - (1 - c ^ 2 / 4) = (c / 2) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by linarith)]; ring

/-- **Theorem thm:beyond**: if 0 < m̄ ≤ m̄^#(κ) = 52/(25κ+52), then 𝒮(κ, m̄) = [c₀, ∞). -/
theorem thm_beyond (p : Params) (h : p.mb ≤ mSharp p.κ) : S p = Ici p.c0 := by
  ext c; constructor
  · exact fun hc => nonexist p hc
  · intro hc
    rcases eq_or_lt_of_le (mem_Ici.mp hc) with h1 | h1
    · rw [← h1]; exact beyond_in_S p h
    · rcases le_or_gt 2 c with h2 | h2
      · exact ge_two_mem_Sm p.hκ ⟨p.hm0, p.hm1⟩ h2
      · have hcpos : 0 < c := lt_trans p.c0_pos h1
        have hmb0 : 0 < 1 - c ^ 2 / 4 := by nlinarith
        have hmblt : 1 - c ^ 2 / 4 < p.mb := (elem_b2 hcpos p.hm1).mp h1
        have := beyond_mem_Sm p.hκ hmb0 (le_trans hmblt.le h)
        rw [two_sqrt_one_sub hcpos.le] at this
        exact Sm_mono p.hκ hmb0 p.hm1 hmblt.le this

/-- Theorem thm:beyond, threshold part: m̄^#(κ) > 2/(κ+2) and c^#(κ) < c_κ. Sorry-free. -/
theorem thm_beyond_thresholds {κ : ℝ} (hκ : 0 < κ) :
    2 / (κ + 2) < mSharp κ ∧ cSharp κ < cKappa κ ∧ 1 - cSharp κ ^ 2 / 4 = mSharp κ :=
  ⟨two_div_lt_mSharp hκ, cSharp_lt_cKappa hκ, one_sub_cSharp_sq hκ⟩

/-! ### Corollary cor:beyond(a): Λ(κ) ⊇ (0, m̄^#], m̄_pp(κ) ≥ m̄^# > 2/(κ+2) -/

theorem Lam_contains_sharp {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm0 : 0 < m) (hm : m ≤ mSharp κ) :
    m ∈ Lam κ := by
  have hm1 : m < 1 := lt_of_le_of_lt hm (mSharp_lt_one hκ)
  refine ⟨⟨hm0, hm1⟩, ?_⟩
  set p : Params := ⟨κ, m, hκ, hm0, hm1⟩ with hp
  have hS : S p = Ici p.c0 := thm_beyond p hm
  show sInf (S p) = p.c0
  rw [hS, csInf_Ici]

/-- **Corollary cor:beyond(a)**: m̄_pp(κ) ≥ m̄^#(κ) = 52/(25κ+52) > 2/(κ+2); the
pulled-to-pushed transition occurs strictly above the barrier threshold, for every κ > 0. -/
theorem mpp_ge_mSharp {κ : ℝ} (hκ : 0 < κ) : mSharp κ ≤ mpp κ ∧ 2 / (κ + 2) < mpp κ := by
  have hPmem : mbar1 κ ∈ Ioo (0:ℝ) 1 \ Lam κ :=
    ⟨⟨mbar1_pos κ, mbar1_lt_one hκ⟩, Lam_disjoint hκ le_rfl (mbar1_lt_one hκ)⟩
  have hge : mSharp κ ≤ mpp κ := by
    refine le_csInf ⟨_, hPmem⟩ (fun x hx => ?_)
    by_contra hlt
    exact hx.2 (Lam_contains_sharp hκ hx.1.1 (le_of_lt (not_le.mp hlt)))
  exact ⟨hge, lt_of_lt_of_le (two_div_lt_mSharp hκ) hge⟩

/-! ### Proposition 8.5 / Theorem 1.5(d): the threshold function Φ -/

/-- A_c := {m̄ ∈ (0,1) : c ∈ 𝒮(κ, m̄)} (Proposition 8.5). -/
def Ac (κ c : ℝ) : Set ℝ := {m | m ∈ Ioo (0:ℝ) 1 ∧ c ∈ Sm κ m}

/-- Φ(c) := inf A_c (= min A_c by Proposition 8.5(a), \`Phi_spec\`). -/
def Phi (κ c : ℝ) : ℝ := sInf (Ac κ c)

lemma Ac_lower {κ : ℝ} (hκ : 0 < κ) {c : ℝ} {m : ℝ} (hm : m ∈ Ac κ c) :
    1 - c ^ 2 / 4 ≤ m := by
  have h' : 2 * Real.sqrt (1 - m) ≤ c :=
    nonexist (⟨κ, m, hκ, hm.1.1, hm.1.2⟩ : Params) hm.2
  have hs := Real.sq_sqrt (show 0 ≤ 1 - m by linarith [hm.1.2])
  have hs0 := Real.sqrt_nonneg (1 - m)
  have := mul_self_le_mul_self (by positivity) h'
  nlinarith

/-- **Proposition 8.5(a)**: for 0 < c < 2, A_c is non-empty, Φ(c) = min A_c is attained,
1 - c²/4 ≤ Φ(c) < 1, and for m̄ ∈ (0,1): c ∈ 𝒮(κ, m̄) ⇔ m̄ ≥ Φ(c). -/
theorem Phi_spec {κ : ℝ} (hκ : 0 < κ) {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    Phi κ c ∈ Ac κ c ∧ 1 - c ^ 2 / 4 ≤ Phi κ c ∧ Phi κ c < 1 ∧
      ∀ m ∈ Ioo (0:ℝ) 1, (c ∈ Sm κ m ↔ Phi κ c ≤ m) := by
  obtain ⟨mc, hmc0, hmc1, hmc⟩ := degenerate_limit hκ hc0
  have hne : mc ∈ Ac κ c := ⟨⟨hmc0, hmc1⟩, hmc mc le_rfl hmc1⟩
  have hbdd : BddBelow (Ac κ c) := ⟨1 - c ^ 2 / 4, fun m hm => Ac_lower hκ hm⟩
  have hlow : 1 - c ^ 2 / 4 ≤ Phi κ c := le_csInf ⟨mc, hne⟩ (fun m hm => Ac_lower hκ hm)
  have hup : Phi κ c ≤ mc := csInf_le hbdd hne
  have hpos : 0 < 1 - c ^ 2 / 4 := by nlinarith
  have hmem : Phi κ c ∈ Ac κ c := by
    obtain ⟨u, -, hu, humem⟩ := exists_seq_tendsto_sInf ⟨mc, hne⟩ hbdd
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    exact S_joint_closed hκ (m := Phi κ c) (mj := u) (fun j => (humem j).1)
      ⟨by linarith, by linarith⟩ hu (cj := fun _ => c) (fun j => (humem j).2)
      tendsto_const_nhds hc0
  refine ⟨hmem, hlow, by linarith, fun m hm => ⟨fun h => csInf_le hbdd ⟨hm, h⟩, fun h => ?_⟩⟩
  exact Sm_mono hκ hmem.1.1 hm.2 h hmem.2

/-- **Proposition 8.5(c)**, last claim: m̄ ∈ Λ(κ) ⇔ Φ(2√(1-m̄)) = m̄. -/
theorem Lam_iff_Phi {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    m ∈ Lam κ ↔ Phi κ (2 * Real.sqrt (1 - m)) = m := by
  have hc0 := c0m_pos hm
  have hc2 : 2 * Real.sqrt (1 - m) < 2 := by
    have : Real.sqrt (1 - m) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith [hm.1]
    linarith
  obtain ⟨-, hlow, -, hiff⟩ := Phi_spec hκ hc0 hc2
  have hsq : (2 * Real.sqrt (1 - m)) ^ 2 = 4 * (1 - m) := by
    rw [mul_pow, Real.sq_sqrt (by linarith [hm.2])]; norm_num
  rw [hsq] at hlow
  constructor
  · intro h
    have hS : 2 * Real.sqrt (1 - m) ∈ Sm κ m := by
      have := (cstar_spec hκ hm).1; rwa [h.2] at this
    have := (hiff m hm).mp hS
    linarith
  · intro h
    have hS := (hiff m hm).mpr h.le
    refine ⟨hm, le_antisymm (csInf_le (bddBelow_Sm hκ hm) hS) (cstar_spec hκ hm).2⟩

/-! ### Corollary cor:beyond(b)–(d) -/

/-- **Corollary cor:beyond(b)**: Φ(c) = 1 - c²/4 for every c ∈ [c^#(κ), 2). -/
theorem Phi_eq_of_ge_cSharp {κ : ℝ} (hκ : 0 < κ) {c : ℝ} (h1 : cSharp κ ≤ c) (h2 : c < 2) :
    Phi κ c = 1 - c ^ 2 / 4 := by
  have hc0 : 0 < c := lt_of_lt_of_le (cSharp_pos hκ) h1
  have hm0 : 0 < 1 - c ^ 2 / 4 := by nlinarith
  have hm1 : 1 - c ^ 2 / 4 < 1 := by nlinarith
  have hmS : 1 - c ^ 2 / 4 ≤ mSharp κ := by
    rw [← one_sub_cSharp_sq hκ]
    have := mul_self_le_mul_self (cSharp_pos hκ).le h1
    nlinarith
  have hS := beyond_mem_Sm hκ hm0 hmS
  rw [two_sqrt_one_sub hc0.le] at hS
  obtain ⟨-, hlow, -, hiff⟩ := Phi_spec hκ hc0 h2
  exact le_antisymm ((hiff _ ⟨hm0, hm1⟩).mp hS) hlow

/-- **Corollary cor:beyond(b)**, second claim: Φ is strictly decreasing on [c^#(κ), 2). -/
theorem Phi_strictAntiOn {κ : ℝ} (hκ : 0 < κ) : StrictAntiOn (Phi κ) (Ico (cSharp κ) 2) := by
  intro a ha b hb hab
  rw [Phi_eq_of_ge_cSharp hκ ha.1 ha.2, Phi_eq_of_ge_cSharp hκ hb.1 hb.2]
  have := cSharp_pos hκ
  have ha0 : 0 < a := lt_of_lt_of_le this ha.1
  nlinarith

/-- **Corollary cor:beyond(c)**, first claim: [max{c₀, c^#(κ)}, ∞) ⊆ 𝒮(κ, m̄) for every m̄ ∈ (0,1). -/
theorem mem_Sm_of_ge_max {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) {c : ℝ}
    (hc : max (2 * Real.sqrt (1 - m)) (cSharp κ) ≤ c) : c ∈ Sm κ m := by
  rcases le_or_gt 2 c with h2 | h2
  · exact ge_two_mem_Sm hκ hm h2
  · have hc1 : 2 * Real.sqrt (1 - m) ≤ c := le_trans (le_max_left _ _) hc
    have hc2 : cSharp κ ≤ c := le_trans (le_max_right _ _) hc
    have hc0 : 0 < c := lt_of_lt_of_le (cSharp_pos hκ) hc2
    have hPhi := Phi_eq_of_ge_cSharp hκ hc2 h2
    obtain ⟨-, -, -, hiff⟩ := Phi_spec hκ hc0 h2
    refine (hiff m hm).mpr ?_
    rw [hPhi]
    have hs := Real.sq_sqrt (show 0 ≤ 1 - m by linarith [hm.2])
    have := mul_self_le_mul_self (by positivity) hc1
    nlinarith

/-- **Corollary cor:beyond(c)**: c*(κ, m̄) ≤ max{c₀, c^#(κ)}. -/
theorem cstar_le_max {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1) :
    cstar κ m ≤ max (2 * Real.sqrt (1 - m)) (cSharp κ) :=
  csInf_le (bddBelow_Sm hκ hm) (mem_Sm_of_ge_max hκ hm le_rfl)

/-- **Corollary cor:beyond(c)**: c*(κ, m̄) ≤ c^#(κ) < c_κ whenever m̄ ≥ m̄^#(κ). -/
theorem cstar_le_cSharp {κ : ℝ} (hκ : 0 < κ) {m : ℝ} (hm : m ∈ Ioo (0:ℝ) 1)
    (h : mSharp κ ≤ m) : cstar κ m ≤ cSharp κ ∧ cSharp κ < cKappa κ := by
  have hc0 : 2 * Real.sqrt (1 - m) ≤ cSharp κ := by
    rw [cSharp_eq hκ]
    have := Real.sqrt_le_sqrt (show 1 - m ≤ 1 - mSharp κ by linarith)
    linarith
  have := cstar_le_max hκ hm
  rw [max_eq_right hc0] at this
  exact ⟨this, cSharp_lt_cKappa hκ⟩

/-- **Corollary cor:beyond(d)** (sharpening Proposition 8.5(d)): 𝒮(κ, m̄) = [c*(κ, m̄), ∞) for
every m̄ ∈ (0,1) if and only if Φ is non-increasing on (0, c^#(κ)]. -/
theorem halfLine_iff_Phi_antitone {κ : ℝ} (hκ : 0 < κ) :
    (∀ m ∈ Ioo (0:ℝ) 1, Sm κ m = Ici (cstar κ m)) ↔ AntitoneOn (Phi κ) (Ioc 0 (cSharp κ)) := by
  have hS2 := cSharp_lt_two hκ
  constructor
  · intro H a ha b hb hab
    have ha2 : a < 2 := lt_of_le_of_lt ha.2 hS2
    have hb2 : b < 2 := lt_of_le_of_lt hb.2 hS2
    obtain ⟨hA, -, -, -⟩ := Phi_spec hκ ha.1 ha2
    obtain ⟨-, -, -, hiffb⟩ := Phi_spec hκ hb.1 hb2
    have haS : a ∈ Ici (cstar κ (Phi κ a)) := by rw [← H _ hA.1]; exact hA.2
    have hbS : b ∈ Sm κ (Phi κ a) := by
      rw [H _ hA.1]; exact le_trans (mem_Ici.mp haS) hab
    exact (hiffb _ hA.1).mp hbS
  · intro H m hm
    ext c'
    constructor
    · intro hc; exact csInf_le (bddBelow_Sm hκ hm) hc
    · intro hc'
      have hc' : cstar κ m ≤ c' := hc'
      obtain ⟨hcS, hc0le⟩ := cstar_spec hκ hm
      set c := cstar κ m with hcdef
      have hc0 : 0 < c := lt_of_lt_of_le (c0m_pos hm) hc0le
      rcases le_or_gt 2 c' with h2 | h2
      · exact ge_two_mem_Sm hκ hm h2
      have hc2 : c < 2 := lt_of_le_of_lt hc' h2
      have hc'0 : 0 < c' := lt_of_lt_of_le hc0 hc'
      obtain ⟨-, hlowc, -, hiffc⟩ := Phi_spec hκ hc0 hc2
      obtain ⟨-, -, -, hiffc'⟩ := Phi_spec hκ hc'0 h2
      have hPc : Phi κ c ≤ m := (hiffc m hm).mp hcS
      refine (hiffc' m hm).mpr (le_trans ?_ hPc)
      rcases le_or_gt c' (cSharp κ) with h3 | h3
      · exact H ⟨hc0, le_trans hc' h3⟩ ⟨hc'0, h3⟩ hc'
      · rw [Phi_eq_of_ge_cSharp hκ h3.le h2]
        rcases le_or_gt (cSharp κ) c with h4 | h4
        · rw [Phi_eq_of_ge_cSharp hκ h4 hc2]; nlinarith
        · have e := one_sub_cSharp_sq hκ
          have hS0 := cSharp_pos hκ
          nlinarith

/-- **Proposition 8.5(f)** / Theorem 1.5(d), small-c bound: if 0 < c ≤ min{1/(2π), κ/(16√2)},
then 1 - Φ(c) < 128 c⁴/κ². -/
theorem Phi_small {κ : ℝ} (hκ : 0 < κ) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ min (1 / (2 * Real.pi)) (κ / (16 * Real.sqrt 2))) :
    1 - Phi κ c < 128 * c ^ 4 / κ ^ 2 := by
  have hpi := Real.pi_gt_three
  have hpi0 := Real.pi_pos
  have hcA : c ≤ 1 / (2 * Real.pi) := le_trans hc (min_le_left _ _)
  have hcB : c ≤ κ / (16 * Real.sqrt 2) := le_trans hc (min_le_right _ _)
  have hs2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hcA' : c * (2 * Real.pi) ≤ 1 := (le_div_iff₀ (by positivity)).mp hcA
  have hcB' : c * (16 * Real.sqrt 2) ≤ κ := (le_div_iff₀ (by positivity)).mp hcB
  have hc2 : c < 2 := by nlinarith
  obtain ⟨hmem, hlow, hlt1, -⟩ := Phi_spec hκ hc0 hc2
  set m := Phi κ c with hmdef
  have hm : m ∈ Ioo (0:ℝ) 1 := hmem.1
  have hS : c ∈ Sm κ m := hmem.2
  have hm1 : mbar1 κ ≤ m := by
    by_contra hlt
    rw [not_le] at hlt
    unfold mbar1 at hlt
    have hmin : min (1 / (16 * Real.pi ^ 2)) (κ ^ 2 / 2048) < c ^ 2 / 4 := by linarith
    rcases min_lt_iff.mp hmin with hA | hB
    · have : c ^ 2 / 4 ≤ 1 / (16 * Real.pi ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [mul_self_le_mul_self (by positivity) hcA']
      linarith
    · have : c ^ 2 / 4 ≤ κ ^ 2 / 2048 := by
        have h := mul_self_le_mul_self (by positivity) hcB'
        nlinarith
      linarith
  set p : Params := ⟨κ, m, hκ, hm.1, hm.2⟩ with hp
  have hmain := theorem14a_explicit p hm1
  have hcs : sInf (S p) ≤ c := csInf_le (bddBelow_Sm hκ hm) hS
  have hlt := lt_of_lt_of_le hmain hcs
  rcases min_lt_iff.mp hlt with hA | hB
  · linarith
  · set b := Real.sqrt (p.κ / (8 * Real.sqrt 2)) * Real.sqrt (Real.sqrt p.r) with hb
    have hb0 : 0 ≤ b := by positivity
    have hr0 : 0 ≤ p.r := p.r_pos.le
    have hb4 : b ^ 4 = κ ^ 2 * (1 - m) / 128 := by
      have e1 : Real.sqrt (p.κ / (8 * Real.sqrt 2)) ^ 4 = (κ / (8 * Real.sqrt 2)) ^ 2 := by
        rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
      have e2 : Real.sqrt (Real.sqrt p.r) ^ 4 = 1 - m := by
        rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
          Real.sq_sqrt hr0]; rfl
      rw [hb, mul_pow, e1, e2, div_pow, mul_pow, hs2]; ring
    have h4 : b ^ 4 < c ^ 4 := pow_lt_pow_left₀ hB hb0 (by norm_num)
    rw [hb4] at h4
    rw [lt_div_iff₀ (by positivity)]
    nlinarith

end CStar
