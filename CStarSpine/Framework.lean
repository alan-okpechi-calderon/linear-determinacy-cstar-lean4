/-
  CStarSpine/Framework.lean
  The operator T, upper/lower solutions with corners (Lemma 3.3 hypotheses), travelling-wave
  profiles, weak travelling waves (Definition 2.1), the speed set S, and small helper lemmas.
  Definitions only plus fully proved helpers; deep analytic statements live in Deep.lean.
-/
import CStarSpine.Green

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace CStar

/-- (T u)(z) = ∫ G(z-s) H[u](s) ds  (equation (3.2)). -/
def T (p : Params) (c : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ := ∫ s, G c (z - s) * H p c u s

/-- Upper solution with finitely many corners, in the sense of Lemma 3.3:
continuous, admissible, C² off the corner set K with bounded first and second derivatives
(given explicitly as w1, w2), residual ℛ[w] = w'' + c w' + F[w] ≤ 0 off K, and at each corner the
one-sided limits of w' exist with w'(z_k⁺) ≤ w'(z_k⁻). -/
structure IsUpperSol (p : Params) (c : ℝ) (w w1 w2 : ℝ → ℝ) (K : Finset ℝ) : Prop where
  adm : Admissible w
  cont : Continuous w
  d1 : ∀ z ∉ K, HasDerivAt w (w1 z) z
  d2 : ∀ z ∉ K, HasDerivAt w1 (w2 z) z
  bdd1 : ∃ B, ∀ z ∉ K, |w1 z| ≤ B
  bdd2 : ∃ B, ∀ z ∉ K, |w2 z| ≤ B
  resid : ∀ z ∉ K, w2 z + c * w1 z + F p c w z ≤ 0
  jump : ∀ zk ∈ K, ∃ a b, Tendsto w1 (𝓝[>] zk) (𝓝 a) ∧ Tendsto w1 (𝓝[<] zk) (𝓝 b) ∧ a ≤ b

/-- Lower solution with corners (Lemma 3.3(2)): residual ≥ 0, w'(z_k⁺) ≥ w'(z_k⁻). -/
structure IsLowerSol (p : Params) (c : ℝ) (w w1 w2 : ℝ → ℝ) (K : Finset ℝ) : Prop where
  adm : Admissible w
  cont : Continuous w
  d1 : ∀ z ∉ K, HasDerivAt w (w1 z) z
  d2 : ∀ z ∉ K, HasDerivAt w1 (w2 z) z
  bdd1 : ∃ B, ∀ z ∉ K, |w1 z| ≤ B
  bdd2 : ∃ B, ∀ z ∉ K, |w2 z| ≤ B
  resid : ∀ z ∉ K, 0 ≤ w2 z + c * w1 z + F p c w z
  jump : ∀ zk ∈ K, ∃ a b, Tendsto w1 (𝓝[>] zk) (𝓝 a) ∧ Tendsto w1 (𝓝[<] zk) (𝓝 b) ∧ b ≤ a

/-- A travelling-wave profile of the reduced problem (2.8) with all the properties of
Propositions 3.4 and 3.5. -/
structure IsProfile (p : Params) (c : ℝ) (n : ℝ → ℝ) : Prop where
  smooth : ∀ k : ℕ, ContDiff ℝ k n
  adm : Admissible n
  ode : ∀ z, deriv (deriv n) z + c * deriv n z + F p c n z = 0
  lim_bot : Tendsto n atBot (𝓝 1)
  lim_top : Tendsto n atTop (𝓝 0)
  m_bot : Tendsto (mOf p c n) atBot (𝓝 0)
  m_top : Tendsto (mOf p c n) atTop (𝓝 p.mb)
  d_bot : Tendsto (deriv n) atBot (𝓝 0)
  d_top : Tendsto (deriv n) atTop (𝓝 0)
  bounds : ∀ z, 0 < n z ∧ n z < 1 ∧ deriv n z < 0 ∧ 0 < mOf p c n z ∧ mOf p c n z < p.mb
  m_incr : ∀ z, 0 < deriv (mOf p c n) z

/-- Definition 2.1 (weak travelling wave). Local absolute continuity of N is encoded by the
existence of a locally integrable N' with N(b) - N(a) = ∫_a^b N'. -/
def IsWeakTW (p : Params) (N M : ℝ → ℝ) (c : ℝ) : Prop :=
  Continuous N ∧ Continuous M ∧ (∀ ξ, N ξ ∈ Icc (0:ℝ) 1) ∧ (∀ ξ, M ξ ∈ Icc (0:ℝ) 1) ∧
  ∃ N' : ℝ → ℝ, LocallyIntegrable N' ∧ (∀ a b, N b - N a = ∫ x in a..b, N' x) ∧
    MemLp (fun ξ => (1 - M ξ) * N' ξ) 2 ∧
    (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ ξ, ((c * N ξ + (1 - M ξ) * N' ξ) * deriv φ ξ - (1 - N ξ) * N ξ * φ ξ) = 0) ∧
    (∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ ξ, M ξ * (c * deriv ψ ξ + p.κ * N ξ * ψ ξ) = 0) ∧
    Tendsto N atBot (𝓝 1) ∧ Tendsto M atBot (𝓝 0) ∧
    Tendsto N atTop (𝓝 0) ∧ Tendsto M atTop (𝓝 p.mb)

/-- 𝒮(κ, m̄) = {c > 0 : a weak travelling wave of speed c exists}. -/
def S (p : Params) : Set ℝ := {c | 0 < c ∧ ∃ N M, IsWeakTW p N M c}

/-- Definition 2.1 for a general far-field density m̄ ∈ ℝ (used for m̄ = 1, which is outside the
`Params` type, and for the sequences m̄ⱼ of Theorem 8.3). Same body as `IsWeakTW`. -/
def IsWeakTWGen (κ mb : ℝ) (N M : ℝ → ℝ) (c : ℝ) : Prop :=
  Continuous N ∧ Continuous M ∧ (∀ ξ, N ξ ∈ Icc (0:ℝ) 1) ∧ (∀ ξ, M ξ ∈ Icc (0:ℝ) 1) ∧
  ∃ N' : ℝ → ℝ, LocallyIntegrable N' ∧ (∀ a b, N b - N a = ∫ x in a..b, N' x) ∧
    MemLp (fun ξ => (1 - M ξ) * N' ξ) 2 ∧
    (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ ξ, ((c * N ξ + (1 - M ξ) * N' ξ) * deriv φ ξ - (1 - N ξ) * N ξ * φ ξ) = 0) ∧
    (∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ ξ, M ξ * (c * deriv ψ ξ + κ * N ξ * ψ ξ) = 0) ∧
    Tendsto N atBot (𝓝 1) ∧ Tendsto M atBot (𝓝 0) ∧
    Tendsto N atTop (𝓝 0) ∧ Tendsto M atTop (𝓝 mb)

/-- 𝒮(κ, m̄) for arbitrary real (κ, m̄): speeds c > 0 of weak travelling waves. -/
def Sm (κ mb : ℝ) : Set ℝ := {c | 0 < c ∧ ∃ N M, IsWeakTWGen κ mb N M c}

lemma isWeakTW_iff_gen (p : Params) (N M : ℝ → ℝ) (c : ℝ) :
    IsWeakTW p N M c ↔ IsWeakTWGen p.κ p.mb N M c := Iff.rfl

lemma S_eq_Sm (p : Params) : S p = Sm p.κ p.mb := rfl

/-! ### Helpers -/

lemma integrableOn_Ioi_of_cont {w : ℝ → ℝ} (hw : Continuous w) {a : ℝ}
    (ha : IntegrableOn w (Ioi a)) (z : ℝ) : IntegrableOn w (Ioi z) := by
  have h1 : IntegrableOn w (Ioc (min z a) a) := (hw.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  apply (h1.union ha).mono_set
  intro x hx; simp only [mem_Ioi] at hx
  by_cases hxa : x ≤ a
  · left; exact ⟨lt_of_le_of_lt (min_le_left _ _) hx, hxa⟩
  · right; exact lt_of_not_ge hxa

lemma hasDerivAt_of_eqOn {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) {z a : ℝ} (hz : z ∈ U)
    (h : EqOn f g U) (hg : HasDerivAt g a z) : HasDerivAt f a z :=
  hg.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hz) h)

lemma tendsto_right_of_eqOn {f g : ℝ → ℝ} {z0 : ℝ} (hg : ContinuousAt g z0)
    (h : ∀ x, z0 < x → f x = g x) : Tendsto f (𝓝[>] z0) (𝓝 (g z0)) := by
  apply (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using (h x hx).symm

lemma tendsto_left_of_eqOn {f g : ℝ → ℝ} {z0 : ℝ} (hg : ContinuousAt g z0)
    (h : ∀ x, x < z0 → f x = g x) : Tendsto f (𝓝[<] z0) (𝓝 (g z0)) := by
  apply (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using (h x hx).symm

/-- If u z = 1 then F[u](z) = 0; if u z = 0 then F[u](z) = 0. -/
lemma F_of_one (p : Params) (c : ℝ) (u : ℝ → ℝ) (z : ℝ) (h : u z = 1) : F p c u z = 0 := by
  unfold F; rw [h]; ring
lemma F_of_zero (p : Params) (c : ℝ) (u : ℝ → ℝ) (z : ℝ) (h : u z = 0) : F p c u z = 0 := by
  unfold F; rw [h]; ring

end CStar
