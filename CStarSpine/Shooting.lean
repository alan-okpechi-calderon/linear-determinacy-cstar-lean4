/-
  CStarSpine/Shooting.lean
  Section 6 and §7 (Theorem 1.1 (ii)-(v), Corollary 1.2): algebra (machine-checked) and the
  logical assembly (machine-checked *_of versions, plus unconditional versions that depend on
  the sorry'd statements in Deep.lean).
-/
import CStarSpine.Main

open Real Set Filter Topology

noncomputable section
set_option linter.unusedSectionVars false

namespace CStar

/-! ### c_κ and Lemma A.1 -/

/-- c_κ = 2√(κ/(κ+2)) -/
def cKappa (κ : ℝ) : ℝ := 2 * Real.sqrt (κ / (κ + 2))

lemma cKappa_sq {κ : ℝ} (hκ : 0 < κ) : cKappa κ ^ 2 = 4 * (κ / (κ + 2)) := by
  unfold cKappa; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num

lemma cKappa_pos {κ : ℝ} (hκ : 0 < κ) : 0 < cKappa κ := by unfold cKappa; positivity

lemma cKappa_lt_two {κ : ℝ} (hκ : 0 < κ) : cKappa κ < 2 := by
  have h := cKappa_sq hκ; have h0 := cKappa_pos hκ
  have : κ / (κ + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
  nlinarith

/-- Lemma A.1(a): m̄ < 2/(κ+2) ⇔ c₀ > c_κ. -/
lemma elem_a (p : Params) : p.mb < 2 / (p.κ + 2) ↔ cKappa p.κ < p.c0 := by
  have hκ := p.hκ
  have h1 := cKappa_sq hκ; have h2 := p.c0_sq
  have hk0 := cKappa_pos hκ; have hc0 := p.c0_pos
  rw [← sq_lt_sq₀ hk0.le hc0.le, h1, h2]
  unfold Params.r
  rw [lt_div_iff₀ (by linarith), mul_div_assoc', div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Lemma A.1(a), complementary form: m̄ ≥ 2/(κ+2) ⇔ c₀ ≤ c_κ. -/
lemma elem_a' (p : Params) : 2 / (p.κ + 2) ≤ p.mb ↔ p.c0 ≤ cKappa p.κ := by
  rw [← not_lt, ← not_lt, elem_a]

/-- Lemma A.1(b): for 0 < c < 2, m_b := 1 - c²/4 ∈ (0,1); m_b < 2/(κ+2) ⇔ c > c_κ. -/
lemma elem_b1 {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    1 - c ^ 2 / 4 < 2 / (κ + 2) ↔ cKappa κ < c := by
  have h1 := cKappa_sq hκ; have hk0 := cKappa_pos hκ
  rw [← sq_lt_sq₀ hk0.le hc.le, h1, lt_div_iff₀ (by linarith), mul_div_assoc',
    div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Lemma A.1(b): c > 2√(1-m̄) ⇔ m_b < m̄. -/
lemma elem_b2 {mb c : ℝ} (hc : 0 < c) (hm : mb < 1) :
    2 * Real.sqrt (1 - mb) < c ↔ 1 - c ^ 2 / 4 < mb := by
  have hs := Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - mb)
  have hs0 := Real.sqrt_nonneg (1 - mb)
  rw [← sq_lt_sq₀ (by positivity) hc.le, mul_pow, hs]
  constructor <;> intro h <;> linarith

/-- For 0 < c, the linear speed at far-field density 1 - c²/4 is c. -/
lemma linear_speed_mb_b {c : ℝ} (hc : 0 < c) : 2 * Real.sqrt (1 - (1 - c ^ 2 / 4)) = c := by
  rw [show 1 - (1 - c ^ 2 / 4) = (c / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring

/-! ### Lemma 6.1/6.2 and the Riccati lemma A.5: elementary parts -/

/-- On W the only equilibrium of (6.1) in [0,ε]², ε < 1/2, is (0,0) (proof of Lemma 6.2(d)). -/
lemma onW_equilibrium {u m q ε : ℝ} (hq : 0 < q) (hε : ε < 1 / 2) (hm0 : 0 ≤ m) (hmε : m ≤ ε)
    (h1 : u * q = 0) (h2 : m * (1 - m) * (1 - u) = 0) : u = 0 ∧ m = 0 := by
  have hu : u = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h hq.ne'
  refine ⟨hu, ?_⟩
  rw [hu] at h2; simp at h2
  rcases h2 with h | h
  · exact h
  · linarith

/-- λ₋(g) = (c - √(c²-4g))/2 for 0 < g ≤ c²/4 (Section 6 notation). -/
lemma lamMinusG_root {c g : ℝ} (hg : 4 * g ≤ c ^ 2) :
    lamMinus c g ^ 2 - c * lamMinus c g + g = 0 := by
  unfold lamMinus; nlinarith [Real.sq_sqrt (by linarith : (0:ℝ) ≤ c ^ 2 - 4 * g)]

lemma lamMinusG_pos {c g : ℝ} (hc : 0 < c) (hg0 : 0 < g) (hg : 4 * g ≤ c ^ 2) :
    0 < lamMinus c g ∧ lamMinus c g ≤ c / 2 := by
  unfold lamMinus
  have h1 : Real.sqrt (c ^ 2 - 4 * g) < c := by rw [Real.sqrt_lt' hc]; linarith
  exact ⟨by linarith, by linarith [Real.sqrt_nonneg (c ^ 2 - 4 * g)]⟩

/-- g ↦ λ₋(g) is strictly increasing on (0, c²/4]. -/
lemma lamMinusG_strictMono {c g₁ g₂ : ℝ} (h12 : g₁ < g₂) (hg : 4 * g₂ ≤ c ^ 2) :
    lamMinus c g₁ < lamMinus c g₂ := by
  unfold lamMinus
  have := Real.sqrt_lt_sqrt (by linarith) (by linarith : c ^ 2 - 4 * g₂ < c ^ 2 - 4 * g₁)
  linarith

/-- Lemma A.5(i) algebra: with v = λ₋(γ) and g ≥ γ, v² - cv + g ≥ 0 (v is a subsolution). -/
lemma riccati_sub {c γ g : ℝ} (hγ : 4 * γ ≤ c ^ 2) (hg : γ ≤ g) :
    0 ≤ lamMinus c γ ^ 2 - c * lamMinus c γ + g := by
  have := lamMinusG_root hγ; linarith

/-- Lemma A.5(ii) algebra: if c² < 4γ then w² - cw + γ ≥ γ - c²/4 > 0 for every w. -/
lemma riccati_no_root {c γ : ℝ} (h : c ^ 2 < 4 * γ) (w : ℝ) :
    0 < γ - c ^ 2 / 4 ∧ γ - c ^ 2 / 4 ≤ w ^ 2 - c * w + γ := by
  constructor
  · linarith
  · nlinarith [sq_nonneg (w - c / 2)]

/-! ### Phase variables (s, Q, L) and the comparison algebra (Lemma 6.4) -/

/-- dQ/ds = -c + s(1-s)(1-m)/Q -/
def rhsQ (c s Q m : ℝ) : ℝ := -c + s * (1 - s) * (1 - m) / Q
/-- dL/ds = (κ/c)(1-s)/Q -/
def rhsL (κ c s Q : ℝ) : ℝ := κ / c * (1 - s) / Q

/-- Cooperativity (1): for s ∈ [0,1], Q > 0, the Q-equation increases with -L (i.e. decreases
in m = σ(L)). -/
lemma rhsQ_anti_m {c s Q m m' : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hQ : 0 < Q) (h : m ≤ m') :
    rhsQ c s Q m' ≤ rhsQ c s Q m := by
  unfold rhsQ
  have : s * (1 - s) * (1 - m') ≤ s * (1 - s) * (1 - m) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hs0 (by linarith))
  have := div_le_div_of_nonneg_right this hQ.le
  linarith

/-- Cooperativity (2): the (-L)-equation increases with Q. -/
lemma neg_rhsL_mono_Q {κ c s Q Q' : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hs1 : s ≤ 1)
    (hQ : 0 < Q) (h : Q ≤ Q') : -rhsL κ c s Q ≤ -rhsL κ c s Q' := by
  unfold rhsL
  have h0 : 0 ≤ κ / c * (1 - s) := mul_nonneg (div_pos hκ hc).le (by linarith)
  have := div_le_div_of_nonneg_left h0 hQ h
  linarith

/-- σ is strictly increasing, so m = σ(L) is ordered like L. -/
lemma sigma_strictMono : StrictMono sigma := by
  intro a b hab
  unfold sigma
  apply one_div_lt_one_div_of_lt (by positivity)
  have := Real.exp_lt_exp.mpr (by linarith : -b < -a)
  linarith

/-- Lemma 6.4: the identity (1-m₁)Q₂ - (1-m₂)Q₁ = -(1-m₁)D + (m₂-m₁)Q₁, D = Q₁ - Q₂. -/
lemma compare_identity (m₁ m₂ Q₁ Q₂ : ℝ) :
    (1 - m₁) * Q₂ - (1 - m₂) * Q₁ = -(1 - m₁) * (Q₁ - Q₂) + (m₂ - m₁) * Q₁ := by ring

/-- Lemma 6.4: D' = -a D + b with a = s(1-s)(1-m₁)/(Q₁Q₂), b = s(1-s)(m₂-m₁)/Q₂. -/
lemma compare_D_eq {c s Q₁ Q₂ m₁ m₂ : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) :
    rhsQ c s Q₁ m₁ - rhsQ c s Q₂ m₂
      = -(s * (1 - s) * (1 - m₁) / (Q₁ * Q₂)) * (Q₁ - Q₂) + s * (1 - s) * (m₂ - m₁) / Q₂ := by
  unfold rhsQ; field_simp; try ring

/-- Lemma 6.4: a > 0 and, where m₂ > m₁, b > 0. -/
lemma compare_signs {s Q₁ Q₂ m₁ m₂ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hQ1 : 0 < Q₁)
    (hQ2 : 0 < Q₂) (hm1 : m₁ < 1) (hm : m₁ < m₂) :
    0 < s * (1 - s) * (1 - m₁) / (Q₁ * Q₂) ∧ 0 < s * (1 - s) * (m₂ - m₁) / Q₂ := by
  have h1 : 0 < 1 - s := by linarith
  have h2 : 0 < 1 - m₁ := by linarith
  have h3 : 0 < m₂ - m₁ := by linarith
  constructor <;> positivity

/-- Lemma 6.4: (L₂ - L₁)' = (κ/c)(1-s)D/(Q₁Q₂), positive where D > 0 and s < 1. -/
lemma compare_L_eq {κ c s Q₁ Q₂ : ℝ} (h1 : Q₁ ≠ 0) (h2 : Q₂ ≠ 0) :
    rhsL κ c s Q₂ - rhsL κ c s Q₁ = κ / c * ((1 - s) * (Q₁ - Q₂)) / (Q₁ * Q₂) := by
  unfold rhsL; field_simp; try ring

lemma compare_L_pos {κ c s Q₁ Q₂ : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hs1 : s < 1)
    (hQ1 : 0 < Q₁) (hQ2 : 0 < Q₂) (hD : Q₂ < Q₁) : 0 < rhsL κ c s Q₂ - rhsL κ c s Q₁ := by
  rw [compare_L_eq hQ1.ne' hQ2.ne']
  have : 0 < (1 - s) * (Q₁ - Q₂) := mul_pos (by linarith) (by linarith)
  have : 0 < κ / c := div_pos hκ hc
  positivity

/-! ### Assembly of Theorem 1.1 (iii)-(iv) and Corollary 1.2 (machine-checked *_of) -/

lemma withMb_c0 (p : Params) (m : ℝ) (h0 : 0 < m) (h1 : m < 1) :
    (withMb p m h0 h1).c0 = 2 * Real.sqrt (1 - m) := rfl

/-- Theorem 1.1(iii), logical skeleton: (max{c₀,c_κ}, ∞) ⊆ 𝒮, from Theorem 6.9, Theorem A and
Proposition 4.3 (each supplied as a hypothesis, for every far-field density with this κ). -/
theorem part_iii_of (p : Params)
    (hcont : ∀ (m₁ m₂ : ℝ) (a0 : 0 < m₁) (a1 : m₁ < 1) (b0 : 0 < m₂) (b1 : m₂ < 1),
      m₁ < m₂ → ∀ c, c ∈ S (withMb p m₁ a0 a1) → c ∈ S (withMb p m₂ b0 b1))
    (hA : ∀ (m : ℝ) (h0 : 0 < m) (h1 : m < 1), m < 2 / (p.κ + 2) →
      (withMb p m h0 h1).c0 ∈ S (withMb p m h0 h1))
    (hint : ∀ (m : ℝ) (h0 : 0 < m) (h1 : m < 1) (c : ℝ), (withMb p m h0 h1).c0 < c →
      p.κ * m ≤ c * lamMinus c (1 - m) → c ∈ S (withMb p m h0 h1))
    {c : ℝ} (hc0 : p.c0 < c) (hck : cKappa p.κ < c) : c ∈ S p := by
  have hκ := p.hκ
  have hcpos : 0 < c := lt_trans p.c0_pos hc0
  have hp : p = withMb p p.mb p.hm0 p.hm1 := rfl
  by_cases h2 : 2 ≤ c
  · -- m_b := ½ min{m̄, 1/(κ+1)}
    set mb' := min p.mb (1 / (p.κ + 1)) / 2 with hmb'
    have hmin0 : 0 < min p.mb (1 / (p.κ + 1)) := lt_min p.hm0 (by positivity)
    have hle1 : min p.mb (1 / (p.κ + 1)) ≤ p.mb := min_le_left _ _
    have hle2 : min p.mb (1 / (p.κ + 1)) ≤ 1 / (p.κ + 1) := min_le_right _ _
    have h0 : 0 < mb' := by positivity
    have hlt : mb' < p.mb := by linarith [p.hm0]
    have h1 : mb' < 1 := lt_trans hlt p.hm1
    have hκb : p.κ * mb' ≤ 1 - mb' := by
      have : (p.κ + 1) * (1 / (p.κ + 1)) = 1 := by field_simp
      nlinarith
    have hr0 : 0 < 1 - mb' := by linarith
    have hsq : Real.sqrt (1 - mb') < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
    have hcc : (withMb p mb' h0 h1).c0 < c := by rw [withMb_c0]; linarith
    have hS : c ∈ S (withMb p mb' h0 h1) := by
      apply hint mb' h0 h1 c hcc
      have := r_lt_c_mul_lamMinus hr0 hcpos (by nlinarith)
      linarith
    rw [hp]; exact hcont mb' p.mb h0 h1 p.hm0 p.hm1 hlt c hS
  · rw [not_le] at h2
    set mb' := 1 - c ^ 2 / 4 with hmb'
    have h0 : 0 < mb' := by nlinarith
    have h1 : mb' < 1 := by nlinarith
    have hlt : mb' < p.mb := (elem_b2 hcpos p.hm1).mp hc0
    have hband : mb' < 2 / (p.κ + 2) := (elem_b1 hκ hcpos).mpr hck
    have hS : c ∈ S (withMb p mb' h0 h1) := by
      have := hA mb' h0 h1 hband
      have e : (withMb p mb' h0 h1).c0 = c := by
        rw [withMb_c0, hmb', linear_speed_mb_b hcpos]
      rwa [e] at this
    rw [hp]; exact hcont mb' p.mb h0 h1 p.hm0 p.hm1 hlt c hS

/-- Theorem 1.1(iv), logical skeleton: m̄ < 2/(κ+2) ⇒ 𝒮 = [c₀, ∞). -/
theorem part_iv_of (p : Params) (hband : p.mb < 2 / (p.κ + 2))
    (hnon : ∀ c ∈ S p, p.c0 ≤ c) (hA0 : p.c0 ∈ S p)
    (hiii : ∀ c, p.c0 < c → cKappa p.κ < c → c ∈ S p) : S p = Ici p.c0 := by
  have hk := (elem_a p).mp hband
  ext c; constructor
  · exact hnon c
  · intro h
    rcases eq_or_lt_of_le (show p.c0 ≤ c from h) with h | h
    · rw [← h]; exact hA0
    · exact hiii c h (lt_trans hk h)

/-- Corollary 1.2 (second half), logical skeleton: m̄ ≥ 2/(κ+2) ⇒
(c_κ, ∞) ⊆ 𝒮 ⊆ [c₀, ∞) and c₀ ≤ c_κ < 2. -/
theorem corollary_large_of (p : Params) (hge : 2 / (p.κ + 2) ≤ p.mb)
    (hnon : ∀ c ∈ S p, p.c0 ≤ c)
    (hiii : ∀ c, p.c0 < c → cKappa p.κ < c → c ∈ S p) :
    Ioi (cKappa p.κ) ⊆ S p ∧ S p ⊆ Ici p.c0 ∧ p.c0 ≤ cKappa p.κ ∧ cKappa p.κ < 2 := by
  have hk := (elem_a' p).mp hge
  refine ⟨fun c hc => hiii c (lt_of_le_of_lt hk hc) hc, fun c hc => hnon c hc, hk,
    cKappa_lt_two p.hκ⟩

/-! ### Unconditional statements (depend on sorry in Deep.lean) -/

theorem part_ii (p : Params) {mh : ℝ} (h0 : 0 < mh) (h1 : mh < 1) (h : p.mb ≤ mh) :
    S p ⊆ S (withMb p mh h0 h1) := by
  intro c hc
  rcases eq_or_lt_of_le h with h | h
  · subst h; exact hc
  · exact cont_monotone p p.hm0 p.hm1 h0 h1 h (c := c) hc

theorem part_iii (p : Params) {c : ℝ} (hc0 : p.c0 < c) (hck : cKappa p.κ < c) : c ∈ S p :=
  part_iii_of p (fun _ _ a0 a1 b0 b1 h c hc => cont_monotone p a0 a1 b0 b1 h hc)
    (fun m h0 h1 hb => critical_in_S _ ((thresholdA_iff _).mpr hb))
    (fun m h0 h1 c hc hk => super_in_S _ hc hk) hc0 hck

/-- Theorem 1.1(iv): full middle-band closure, 𝒮 = [c₀, ∞) for all m̄ < 2/(κ+2). -/
theorem part_iv (p : Params) (hband : p.mb < 2 / (p.κ + 2)) : S p = Ici p.c0 :=
  part_iv_of p hband (fun c hc => nonexist p hc)
    (critical_in_S p ((thresholdA_iff p).mpr hband)) (fun c h1 h2 => part_iii p h1 h2)

/-- Theorem 1.1(v) = Theorem 6.10. -/
theorem part_v (p : Params) {c : ℝ} (hc : 0 < c) {N₁ M₁ N₂ M₂ : ℝ → ℝ}
    (h₁ : IsWeakTW p N₁ M₁ c) (h₂ : IsWeakTW p N₂ M₂ c) :
    (∃ ξ₀, ∀ ξ, N₂ ξ = N₁ (ξ + ξ₀) ∧ M₂ ξ = M₁ (ξ + ξ₀)) ∧ StrictAnti N₁ ∧ StrictMono M₁ :=
  uniqueness p hc h₁ h₂

theorem corollary_large (p : Params) (hge : 2 / (p.κ + 2) ≤ p.mb) :
    Ioi (cKappa p.κ) ⊆ S p ∧ S p ⊆ Ici p.c0 ∧ p.c0 ≤ cKappa p.κ ∧ cKappa p.κ < 2 :=
  corollary_large_of p hge (fun c hc => nonexist p hc) (fun c h1 h2 => part_iii p h1 h2)

end CStar
