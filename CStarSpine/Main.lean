/-
  CStarSpine/Main.lean
  Assembly of Theorem A, Proposition 4.3 (interval [c₀,c₁]), Theorem B, Theorem 1.1.
  The *_of versions take the analytic ingredients as hypotheses and are machine-checked with
  no sorry: they verify the logical derivation in §5.4. The unconditional versions depend on
  the sorry'd statements in Deep.lean.
-/
import CStarSpine.Deep

open Real Set Filter Topology

noncomputable section

namespace CStar

lemma c0_eq (p : Params) : p.c0 = 2 * Real.sqrt p.r := rfl

/-- Theorem B, logical skeleton (machine-checked). -/
theorem theoremB_of (p : Params) (hB : p.κ * p.mb ≤ p.r)
    (hA : p.c0 ∈ S p) (hnon : ∀ c ∈ S p, p.c0 ≤ c)
    (hint : ∀ c, p.c0 < c → p.κ * p.mb ≤ c * lamMinus c p.r → c ∈ S p) :
    S p = Ici p.c0 := by
  ext c
  constructor
  · intro h; exact hnon c h
  · intro h
    rcases (show p.c0 = c ∨ p.c0 < c from eq_or_lt_of_le h) with h | h
    · rw [← h]; exact hA
    · apply hint c h
      have h0 := p.c0_pos; have hsq := p.c0_sq
      have := r_lt_c_mul_lamMinus p.r_pos (by linarith : 0 < c) (by nlinarith)
      linarith

/-- Proposition 4.3 / Theorem 1.1(iv), logical skeleton (machine-checked):
in the band r < κm̄ < 2r, every c ∈ (c₀, c₁] satisfies the supercritical barrier condition. -/
theorem interval_of (p : Params) (h1 : p.r < p.κ * p.mb) (h2 : p.κ * p.mb < 2 * p.r)
    (hA : p.c0 ∈ S p)
    (hint : ∀ c, p.c0 < c → p.κ * p.mb ≤ c * lamMinus c p.r → c ∈ S p) :
    p.c0 < c1 (p.κ * p.mb) p.r ∧ Icc p.c0 (c1 (p.κ * p.mb) p.r) ⊆ S p := by
  refine ⟨by rw [c0_eq]; exact c1_gt_c0 p.r_pos h1 h2, ?_⟩
  intro c ⟨hc1, hc2⟩
  rcases eq_or_lt_of_le hc1 with h | h
  · rw [← h]; exact hA
  · exact hint c h ((le_c_mul_lamMinus_iff p.r_pos h1 h2 (by rw [← c0_eq]; exact h)).mpr hc2)

/-- Theorem A, logical skeleton (machine-checked). -/
theorem theoremA_of (p : Params) (hA : p.c0 ∈ S p) (hnon : ∀ c ∈ S p, p.c0 ≤ c) :
    IsLeast (S p) p.c0 := ⟨hA, hnon⟩

/-! ### Unconditional statements (depend on sorry in Deep.lean) -/

theorem critical_in_S (p : Params) (hA : p.κ * p.mb < 2 * p.r) : p.c0 ∈ S p := by
  obtain ⟨nup, nup1, nup2, nlo, nlo1, nlo2, Ku, Kl, hu, hl, hord, hanti, htop, hne⟩ :=
    critical_barriers p hA
  obtain ⟨n, hn, -⟩ := exists_profile_of_barriers p p.c0_pos hu hl hord hanti htop hne
  exact forward p p.c0_pos hn

theorem super_in_S (p : Params) {c : ℝ} (hc : p.c0 < c) (hk : p.κ * p.mb ≤ c * lamMinus c p.r) :
    c ∈ S p := by
  obtain ⟨nup, nup1, nup2, nlo, nlo1, nlo2, Ku, Kl, hu, hl, hord, hanti, htop, hne⟩ :=
    super_barriers p hc hk
  have hc0 : 0 < c := lt_trans p.c0_pos hc
  obtain ⟨n, hn, -⟩ := exists_profile_of_barriers p hc0 hu hl hord hanti htop hne
  exact forward p hc0 hn

/-- Theorem A: if m̄ < 2/(κ+2) then min 𝒮 = c₀. -/
theorem theoremA (p : Params) (h : p.mb < 2 / (p.κ + 2)) : IsLeast (S p) p.c0 :=
  theoremA_of p (critical_in_S p ((thresholdA_iff p).mpr h)) (fun c hc => nonexist p hc)

/-- Theorem B: if m̄ ≤ 1/(κ+1) then 𝒮 = [c₀, ∞). -/
theorem theoremB (p : Params) (h : p.mb ≤ 1 / (p.κ + 1)) : S p = Ici p.c0 := by
  have hB := (thresholdB_iff p).mpr h
  exact theoremB_of p hB (critical_in_S p (by linarith [p.r_pos]))
    (fun c hc => nonexist p hc) (fun c hc hk => super_in_S p hc hk)

/-- Theorem 1.1(iv): on 1/(κ+1) < m̄ < 2/(κ+2), [c₀, c₁] ⊆ 𝒮 with c₁ > c₀. -/
theorem theorem11_iv (p : Params) (h1 : 1 / (p.κ + 1) < p.mb) (h2 : p.mb < 2 / (p.κ + 2)) :
    p.c0 < c1 (p.κ * p.mb) p.r ∧ Icc p.c0 (c1 (p.κ * p.mb) p.r) ⊆ S p := by
  have hB : p.r < p.κ * p.mb := by
    by_contra hc; exact absurd ((thresholdB_iff p).mp (le_of_not_gt hc)) (not_le.mpr h1)
  have hA := (thresholdA_iff p).mpr h2
  exact interval_of p hB hA (critical_in_S p hA) (fun c hc hk => super_in_S p hc hk)

end CStar
