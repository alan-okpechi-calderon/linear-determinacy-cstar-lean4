/-
  CStarSpine/Deep.lean

  PURPOSE.  This file isolates every analytic step of the manuscript (RSPA-2026-1364, revised
  version, including the MAT26 additions Theorem thm:beyond and Corollary cor:beyond) that is NOT
  yet machine-checked.  Each such step is a Lean statement whose proof is the single placeholder
  \`sorry\`; nothing else in the spine contains a \`sorry\`.

  WHAT A \`sorry\` HERE MEANS.  In every case the manuscript contains a complete pen-and-paper
  proof; the placeholder records missing *Mathlib infrastructure* (the local unstable-manifold
  theorem, continuous dependence of ODE solutions on data and parameters, Sturm/Riccati comparison,
  Barbalat's lemma in the form used, distributional regularity of the weak formulation,
  piecewise-C² integration by parts against the Green kernel, and the packaging of explicit
  piecewise barriers).  None of the 15 statements below is an open problem of the paper.  The
  problems the manuscript leaves open (Section 11: Open problem 1(a)–(d) on the structure of 𝒮 and
  the pulled–pushed transition, Open problem 2 on the PDE dynamics, Open problem 3 on speed
  selection at m̄ = 1) are only *stated*, as \`Prop\` definitions, in OpenProblems.lean; they are
  neither proved nor assumed anywhere.

  AXIOM HYGIENE.  The spine declares no \`axiom\`.  \`#print axioms\` (see Audit.lean) therefore
  reports, for every declaration, only Lean's three standard axioms (propext, Classical.choice,
  Quot.sound) plus \`sorryAx\` exactly when the declaration (transitively) uses one of the 15
  statements below.

  THE 15 SORRY STATEMENTS (exactly 15 occurrences of \`sorry\` in this file), by manuscript location
    Section 3     (Lemma 3.3, Props 3.4–3.5): kink_upper, kink_lower, exists_profile_of_barriers
    Section 4     (barriers):                 critical_barriers  (Prop 4.1),
                                              super_barriers     (Prop 4.2),
                                              beyond_barriers    (Theorem thm:beyond, new end of §4)
    Section 5     (equivalence, bounds):      forward (Prop 5.1), nonexist (Thm 5.4),
                                              forward_motion_gen (Prop 5.3 / Thm 1.3(i))
    Section 6     (shooting at fixed c):      cont_monotone (Thm 6.9), uniqueness (Thm 6.10)
    Section 8     (closedness):               S_joint_closed (Thm 8.3)
    Section 9     (window criterion):         window_criterion (Prop 9.1)
    Section 10    (m̄ = 1 and m̄ ↑ 1):          degenerate_wave (Thm 1.3(ii), Props 10.4–10.5),
                                              degenerate_limit (Thm 10.7 / Thm 1.5(c))
  Derived here without a \`sorry\` of their own: forward_motion (from forward_motion_gen) and
  S_closed (Theorem 8.1, the case m̄ⱼ = m̄ of S_joint_closed).

  THE NEW STATEMENT beyond_barriers (MAT26).  Only the *packaging* of the explicit barrier pair of
  Theorem thm:beyond is left as a \`sorry\`, in exactly the same form as critical_barriers.  Every
  inequality that makes the construction work is machine-checked with zero \`sorry\` in
  BeyondCore.lean (beyond_core = eq:beyond-suff3, beyond_suff2, beyond_suff = eq:beyond-suff,
  the monotonicity of g(τ) = τ-1+e^{-τ}, g(τ)/τ², g(u)/u, the bound m̄ g(Y/m̄) ≥ γY², y₂ = 4-2√2,
  k̄ = 1+113/2500, the curvature margin 49/50, and the thresholds m̄^#, c^#).  All consequences
  (Theorem thm:beyond, Corollary cor:beyond, Proposition 8.5 / Theorem 1.5(d)) are derived with
  zero \`sorry\` of their own in Beyond.lean.

  NOT ENCODED (stated here so that nothing is claimed silently): Proposition 8.5(b) (lower
  semicontinuity of Φ) and 8.5(e); Proposition 11.1 (PDE a-priori bounds); and the locally uniform
  convergence statement in Theorem 10.7 / Theorem 1.5(c), which concerns the desingularised orbit
  family X_θ that is not part of this spine.  The threshold function Φ of Proposition 8.5 /
  Theorem 1.5(d) IS now encoded (Beyond.lean: Phi, Phi_spec, Lam_iff_Phi, Phi_small, and
  Corollary cor:beyond).
-/
import CStarSpine.Framework

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace CStar

/-! ## Part I. Existence at c ≥ c₀ (Sections 3–4): barriers and monotone iteration -/

/-- **Lemma 3.3(1)** (upper solutions with corners): if `h` says that `w` is an upper solution
with finitely many concave corners `K`, then `T w ≤ w` pointwise.

*Sorry:* integration by parts of the Green kernel `G` against a function that is only piecewise
C² (finitely many corners).  Mathlib's interval-integral integration by parts does not package
the piecewise case with one-sided derivatives.  Checked elsewhere: the kernel identities
(Green.lean) and the pointwise order/monotonicity of the nonlocal term (Reaction.lean). -/
theorem kink_upper (p : Params) {c : ℝ} (hc : 0 < c) {w w1 w2 : ℝ → ℝ} {K : Finset ℝ}
    (h : IsUpperSol p c w w1 w2 K) : ∀ z, T p c w z ≤ w z := by
  sorry

/-- **Lemma 3.3(2)** (lower solutions with corners): the mirror image of `kink_upper`, i.e.
`w ≤ T w` for a lower solution with convex corners.

*Sorry:* the same piecewise integration by parts as in `kink_upper`. -/
theorem kink_lower (p : Params) {c : ℝ} (hc : 0 < c) {w w1 w2 : ℝ → ℝ} {K : Finset ℝ}
    (h : IsLowerSol p c w w1 w2 K) : ∀ z, w z ≤ T p c w z := by
  sorry

/-- **Propositions 3.4 and 3.5** (monotone iteration between barriers): given an upper solution
`nup` and a lower solution `nlo` with `nlo ≤ nup`, `nup` nonincreasing with limit 0 at +∞ and
`nlo` not identically 0, there is a profile `n` of the reduced problem (C^∞, limits at ±∞,
strictly decreasing; see `IsProfile`) squeezed between them.

*Sorry:* convergence of the iterates `T^k nup` by monotone/dominated convergence,
regularity of the limit through convolution with `G`, Barbalat's lemma for the limits of `n'`,
and Picard–Lindelöf uniqueness for the non-autonomous system for `(n, p)`.  Checked
elsewhere (Reaction.lean): order preservation and monotonicity in `z` of `H`, bounds on `H`,
continuity and monotonicity of `m_u`. -/
theorem exists_profile_of_barriers (p : Params) {c : ℝ} (hc : 0 < c)
    {nup nup1 nup2 nlo nlo1 nlo2 : ℝ → ℝ} {Ku Kl : Finset ℝ}
    (hup : IsUpperSol p c nup nup1 nup2 Ku) (hlo : IsLowerSol p c nlo nlo1 nlo2 Kl)
    (hord : ∀ z, nlo z ≤ nup z) (hanti : Antitone nup) (htop : Tendsto nup atTop (𝓝 0))
    (hne : ∃ z, nlo z ≠ 0) :
    ∃ n, IsProfile p c n ∧ ∀ z, nlo z ≤ n z ∧ n z ≤ nup z := by
  sorry

/-- **Proposition 4.1** (barriers at the critical speed `c = c₀`, for `κ m̄ < 2 r`, i.e.
`m̄ < 2/(κ+2)`): existence of an explicit upper/lower pair with `nlo ≤ nup`, `nup` nonincreasing
with limit 0, and `nlo` not identically 0.

*Sorry:* only the packaging of the explicit barriers (piecewise `HasDerivAt`, one-sided
limits at the corners, integrability).  Checked elsewhere: the analytic cores, namely the
Lemma 2.2(c) criterion (`F_le_ru_of`), the threshold algebra (`thresholdA_iff`) and
`r = λ²`, `c₀² = 4 r`. -/
theorem critical_barriers (p : Params) (hA : p.κ * p.mb < 2 * p.r) :
    ∃ (nup nup1 nup2 nlo nlo1 nlo2 : ℝ → ℝ) (Ku Kl : Finset ℝ),
      IsUpperSol p p.c0 nup nup1 nup2 Ku ∧ IsLowerSol p p.c0 nlo nlo1 nlo2 Kl ∧
      (∀ z, nlo z ≤ nup z) ∧ Antitone nup ∧ Tendsto nup atTop (𝓝 0) ∧ ∃ z, nlo z ≠ 0 := by
  sorry

/-- **Proposition 4.2** (barriers at a supercritical speed `c > c₀` with
`κ m̄ ≤ c λ₋(c)`): the same conclusion as `critical_barriers`, for speed `c`.

*Sorry:* the same packaging as in `critical_barriers`.  Checked elsewhere: `P(λ₋) = 0`,
`P < 0` on `(λ₋, λ₊)` (Params.lean), `F_le_ru_of`, and the tail integral
`∫_z^∞ e^{-λ₋ t} dt` via Mathlib's `integral_exp_mul_Ioi`. -/
theorem super_barriers (p : Params) {c : ℝ} (hc : p.c0 < c)
    (hk : p.κ * p.mb ≤ c * lamMinus c p.r) :
    ∃ (nup nup1 nup2 nlo nlo1 nlo2 : ℝ → ℝ) (Ku Kl : Finset ℝ),
      IsUpperSol p c nup nup1 nup2 Ku ∧ IsLowerSol p c nlo nlo1 nlo2 Kl ∧
      (∀ z, nlo z ≤ nup z) ∧ Antitone nup ∧ Tendsto nup atTop (𝓝 0) ∧ ∃ z, nlo z ≠ 0 := by
  sorry

/-- **Theorem thm:beyond** (barriers at the critical speed \`c = c₀\` *beyond* the barrier
threshold of Proposition 4.1): for \`κ m̄ ≤ (52/25) r\`, i.e. \`m̄ ≤ m̄^#(κ) = 52/(25κ+52)\`
(\`le_mSharp_iff\` in BeyondCore.lean), there is an upper/lower pair at \`c₀ = 2√(1-m̄)\` with
\`nlo ≤ nup\`, \`nup\` nonincreasing with limit 0 and \`nlo\` not identically 0.  Since
\`2 < 52/25\`, this strictly extends \`critical_barriers\`.

The barriers (manuscript, proof of Theorem thm:beyond): \`β = 1/8\`, \`y₂ = 4 - 2√2\`,
\`z₂ = 200/λ\`, \`A = λ y₂ e^{200}/200\`, \`Y = A z e^{-λz}\`, \`nup = 1\` on \`z < z₂\` and
\`nup = φ := Y - βY²\` on \`z ≥ z₂\` (one concave corner at \`z₂\`); \`nlo\` is the lower solution of
Proposition 4.1 (whose verification does not use \`κ m̄ < 2r\`).

*Sorry:* only the packaging, as for \`critical_barriers\`: piecewise \`HasDerivAt\`, the
one-sided limits at the corner, \`𝓛[z²e^{-2λz}] = (λ²z² - 4λz + 2)e^{-2λz}\`, the tail bound
\`I_φ ≤ ∫_z^∞ Y = (Y/λ)(1 + 1/x)\`, and the ordering \`nlo ≤ nup\`.  Checked elsewhere with zero
\`sorry\` (BeyondCore.lean): the residual criterion eq:beyond-suff (\`beyond_suff\`), its reductions
eq:beyond-suff2/3 (\`beyond_suff2\`, \`beyond_core\`), \`y2_root\`, \`y2_bounds\`, \`k_bounds\`,
\`curvature_margin\`, \`gammaB_gt\`; and (Reaction.lean) the Lemma 2.2(c) criterion \`F_le_ru_of\`. -/
theorem beyond_barriers (p : Params) (hA : p.κ * p.mb ≤ 52 / 25 * p.r) :
    ∃ (nup nup1 nup2 nlo nlo1 nlo2 : ℝ → ℝ) (Ku Kl : Finset ℝ),
      IsUpperSol p p.c0 nup nup1 nup2 Ku ∧ IsLowerSol p p.c0 nlo nlo1 nlo2 Kl ∧
      (∀ z, nlo z ≤ nup z) ∧ Antitone nup ∧ Tendsto nup atTop (𝓝 0) ∧ ∃ z, nlo z ≠ 0 := by
  sorry

/-! ## Part II. Equivalence with weak travelling waves; forward motion (Section 5) -/

/-- **Proposition 5.1** (reduced problem ⇒ weak travelling wave): for `c > 0`, every profile
`n` of the reduced problem (with the properties of Proposition 3.5) yields, after the change
of variables `ξ(y) = ∫₀^y (1 - m)`, a weak travelling wave of speed `c`, including the
`L²` bound on `(1 - M) N'`.  Stated as membership `c ∈ 𝒮`.

*Sorry:* the change of variables, the chain rule for a composition with a `C^∞` diffeomorphism
of `ℝ`, and integration against test functions in the weak formulation. -/
theorem forward (p : Params) {c : ℝ} (hc : 0 < c) {n : ℝ → ℝ} (hn : IsProfile p c n) :
    c ∈ S p := by
  sorry

/-- **Theorem 5.4** (no weak travelling wave below `c₀`): `𝒮(κ, m̄) ⊆ [c₀, ∞)`.  The proof
uses the regularity of Proposition 5.2 and the Sturm comparison of Lemma A.4.

*Sorry:* distributional regularity of weak travelling waves (Proposition 5.2) and Sturm
comparison are not available in Mathlib. -/
theorem nonexist (p : Params) {c : ℝ} (hc : c ∈ S p) : p.c0 ≤ c := by
  sorry

/-- **Proposition 5.3** (waves move forward) and **Theorem 1.3(i)**, for every
`m̄ ∈ (0, 1]`: if `(N, M, c)` satisfies items 1–2 of Definition 2.1 and the far-field
conditions with `(0, m̄)` as right-hand limit (this is `IsWeakTWGen κ mb N M c`), then
`c > 0`.  (`𝒮` imposes `c > 0` by definition; this statement is about the weak-wave notion
itself.)

*Sorry:* the distributional ODE regularity (`c M' = κ N M` and `w' = -(1 - N) N` in `𝒟'`)
and the energy argument at the first zero of `N`.  The consequence for `m̄ = 1` is derived in
Final.lean (`S_degenerate`). -/
theorem forward_motion_gen {κ mb : ℝ} (hκ : 0 < κ) (h0 : 0 < mb) (h1 : mb ≤ 1)
    {N M : ℝ → ℝ} {c : ℝ} (h : IsWeakTWGen κ mb N M c) : 0 < c := by
  sorry

/-- **Proposition 5.3 for `m̄ ∈ (0, 1)`** (the `Params` case).  *Derived* from
`forward_motion_gen` (no `sorry` of its own): `IsWeakTW p` is definitionally
`IsWeakTWGen p.κ p.mb` (see `isWeakTW_iff_gen`). -/
theorem forward_motion (p : Params) {N M : ℝ → ℝ} {c : ℝ} (h : IsWeakTW p N M c) : 0 < c :=
  forward_motion_gen p.hκ p.hm0 p.hm1.le h

/-! ## Part III. Shooting at fixed speed (Section 6) -/

/-- The parameters `p` with the far-field density replaced by `m` (same `κ`). -/
def withMb (p : Params) (m : ℝ) (h0 : 0 < m) (h1 : m < 1) : Params := ⟨p.κ, m, p.hκ, h0, h1⟩

/-- **Theorem 6.9** (monotonicity in the far-field density; this is Theorem 1.1(ii)): if
`m̄₁ < m̄₂` and `c ∈ 𝒮(κ, m̄₁)`, then `c ∈ 𝒮(κ, m̄₂)`.

*Sorry:* needs the local unstable-manifold theorem (Lemma 6.1; absent from Mathlib), continuous
dependence on initial data, the singular comparison Lemma 6.4 (variation of constants), the
Riccati/decay and trapping Lemmas 6.5–6.6, and the intermediate-value argument (Steps 1–5 of the
proof).  Checked elsewhere (Shooting.lean): the algebraic cores of the argument. -/
theorem cont_monotone (p : Params) {mb₁ mb₂ : ℝ} (a0 : 0 < mb₁) (a1 : mb₁ < 1)
    (b0 : 0 < mb₂) (b1 : mb₂ < 1) (h : mb₁ < mb₂) {c : ℝ}
    (hc : c ∈ S (withMb p mb₁ a0 a1)) : c ∈ S (withMb p mb₂ b0 b1) := by
  sorry

/-- **Theorem 6.10** (uniqueness; this is Theorem 1.1(v)): for `c > 0`, any two weak
travelling waves of speed `c` are translates of each other, and `N₁` is strictly decreasing and
`M₁` strictly increasing.

*Sorry:* the same unstable-manifold/comparison machinery as `cont_monotone`, plus the change of
variables `ξ(y) = ∫₀^y (1 - m)`. -/
theorem uniqueness (p : Params) {c : ℝ} (hc : 0 < c) {N₁ M₁ N₂ M₂ : ℝ → ℝ}
    (h₁ : IsWeakTW p N₁ M₁ c) (h₂ : IsWeakTW p N₂ M₂ c) :
    (∃ ξ₀, ∀ ξ, N₂ ξ = N₁ (ξ + ξ₀) ∧ M₂ ξ = M₁ (ξ + ξ₀)) ∧ StrictAnti N₁ ∧ StrictMono M₁ := by
  sorry

/-! ## Part IV. Closedness of 𝒮, joint in (m̄, c) (Section 8) -/

/-- **Theorem 8.3** (joint closedness; this is Theorem 1.5(a)): if `κ > 0`, `m̄ⱼ → m̄` in
`(0, 1)`, `cⱼ ∈ 𝒮(κ, m̄ⱼ)` and `cⱼ → c ∈ (0, ∞)`, then `c ∈ 𝒮(κ, m̄)`.  Stated for
`Sm κ m = {c > 0 | ∃ N M, IsWeakTWGen κ m N M c}`, which agrees with `S` on `Params`
(`S_eq_Sm`).

*Sorry:* compactness of the `n(0) = 1/2`-normalised desingularised orbits in the box
`[0,1] × [-1/(2c), 0] × [0, m̄']`, continuous dependence on data *and parameters*, Barbalat's
lemma (Lemma A.3), Sturm comparison (Lemma A.4), Lemmas 6.2(d) and 6.7, and Theorem 6.9.
Checked elsewhere (Final.lean): every consequence, namely Corollary 8.4 = Theorem 1.5(b). -/
theorem S_joint_closed {κ : ℝ} (hκ : 0 < κ) {mj : ℕ → ℝ} {m : ℝ} (hmj : ∀ j, 0 < mj j ∧ mj j < 1)
    (hm : 0 < m ∧ m < 1) (hlim : Tendsto mj atTop (𝓝 m)) {cj : ℕ → ℝ}
    (hcj : ∀ j, cj j ∈ Sm κ (mj j)) {c : ℝ} (hc : Tendsto cj atTop (𝓝 c)) (hc0 : 0 < c) :
    c ∈ Sm κ m := by
  sorry

/-- **Theorem 8.1** (closedness of `𝒮` in `(0, ∞)`; used for Theorem 1.1(vi)): the special case
`m̄ⱼ = m̄` of Theorem 8.3.  *Derived* from `S_joint_closed` with the constant sequence
`m̄ⱼ = p.mb` (no `sorry` of its own). -/
theorem S_closed (p : Params) (u : ℕ → ℝ) (hu : ∀ j, u j ∈ S p) {c : ℝ}
    (hlim : Tendsto u atTop (𝓝 c)) (hc : 0 < c) : c ∈ S p :=
  S_joint_closed p.hκ (mj := fun _ => p.mb) (fun _ => ⟨p.hm0, p.hm1⟩) ⟨p.hm0, p.hm1⟩
    tendsto_const_nhds hu hlim hc

/-! ## Part V. The window criterion (Section 9) -/

/-- **Proposition 9.1** (window criterion).  Let `c > 0`, `η ∈ (0, 1)`, `T > 0` and
`r = 1 - m̄`.  (i) If `c² < 4 (1 - η) r` then `c ∉ 𝒮`.  (ii) If `c² ≥ 4 (1 - η) r` and
`π²/T² ≤ δ` with
`w₊ = (c + √(c² - 4(1-η)r))/2`, `K = κ η e^{-w₊ T}/(c w₊)`, `E = (m̄/r) e^{-K}`,
`δ = (1-η)/(1+E) - c²/4`, then `c ∉ 𝒮`.

The quantities `w₊, K, E, δ` are written out inline so that this file stays self-contained;
they are definitionally the `wPlus, Kw, Ew, deltaW` of Closure.lean (this is how the
consumers in Pushed.lean and Final.lean use the statement).

*Sorry:* the Riccati upper bound `w ≤ w₊` on a half-line and the Sturm/sine integration by
parts (Lemma A.4).  Checked elsewhere: all the inequality algebra (Closure.lean, `deltaW_ge_of`),
the three numerical points of Theorem 1.4(b) (Pushed.lean) and the uniform choice
`η = 1/4, T = 2π` of Proposition 9.3 (Uniform.lean, `uniform_window`). -/
theorem window_criterion (p : Params) {c η T : ℝ} (hc : 0 < c) (hη0 : 0 < η) (hη1 : η < 1)
    (hT : 0 < T) :
    (c ^ 2 < 4 * (1 - η) * p.r → c ∉ S p) ∧
    (4 * (1 - η) * p.r ≤ c ^ 2 →
      Real.pi ^ 2 / T ^ 2 ≤
        (1 - η) / (1 + p.mb / p.r * Real.exp (-(p.κ * η *
          Real.exp (-((c + Real.sqrt (c ^ 2 - 4 * (1 - η) * p.r)) / 2 * T)) /
          (c * ((c + Real.sqrt (c ^ 2 - 4 * (1 - η) * p.r)) / 2))))) - c ^ 2 / 4 →
      c ∉ S p) := by
  sorry

/-! ## Part VI. The fully degenerate matrix m̄ = 1 and the limit m̄ ↑ 1 (Section 10) -/

/-- **Theorem 1.3(ii)** = **Propositions 10.4–10.5** (the case `m̄ = 1`), for `κ, c > 0`.
(a) There is a weak travelling wave of speed `c` between `(1, 0)` and `(0, 1)`; it is
`C^∞`, satisfies `0 < N < 1`, `N' < 0`, `0 < M < 1`, `M' > 0` (in particular it is not
a sharp front), and `N'/N → -1/c`, `(1 - M)/N → κ` as `ξ → +∞`.  (b) Every weak
travelling wave of speed `c` with `m̄ = 1` is a translate of it.

*Sorry:* the shooting/continuation argument for the planar non-autonomous system: Lemmas 10.1–10.3
(no-overshoot comparison, openness and monotonicity of the overshoot/stall sets, Riccati
asymptotics of orbits in `D`) and Propositions 10.4–10.5 (uniqueness of the orbit `θ_D`).
Needs Picard–Lindelöf with continuous dependence and Sturm/Riccati comparison, which Mathlib
does not package.  Checked elsewhere (Final.lean): `S_degenerate` (`𝒮(κ, 1) = (0, ∞)`) and
`no_min_degenerate` (infimum `0` not attained, no minimal speed). -/
theorem degenerate_wave {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    (∃ N M : ℝ → ℝ, IsWeakTWGen κ 1 N M c ∧ (∀ k : ℕ, ContDiff ℝ k N) ∧
      (∀ k : ℕ, ContDiff ℝ k M) ∧
      (∀ ξ, 0 < N ξ ∧ N ξ < 1 ∧ deriv N ξ < 0 ∧ 0 < M ξ ∧ M ξ < 1 ∧ 0 < deriv M ξ) ∧
      Tendsto (fun ξ => deriv N ξ / N ξ) atTop (𝓝 (-1 / c)) ∧
      Tendsto (fun ξ => (1 - M ξ) / N ξ) atTop (𝓝 κ)) ∧
    (∀ N₁ M₁ N₂ M₂ : ℝ → ℝ, IsWeakTWGen κ 1 N₁ M₁ c → IsWeakTWGen κ 1 N₂ M₂ c →
      ∃ ξ₀, ∀ ξ, N₂ ξ = N₁ (ξ + ξ₀) ∧ M₂ ξ = M₁ (ξ + ξ₀)) := by
  sorry

/-- **Theorem 10.7** = **Theorem 1.5(c)** (existence part): for every `c > 0` there is
`m̄_c < 1` with `c ∈ 𝒮(κ, m̄)` for all `m̄ ∈ [m̄_c, 1)`.

*Sorry:* Lemma 10.1 (no overshoot), continuous dependence at `θ_D` and Theorem 6.9 (all
ODE machinery absent from Mathlib).  The locally uniform convergence of the waves to the
`m̄ = 1` wave, also asserted in Theorem 10.7, is *not* encoded: it concerns the desingularised
orbit family `X_θ`, which is not part of this spine.  Checked elsewhere (Final.lean): the
consequence `c*(κ, m̄) → 0` as `m̄ ↑ 1` (`cstar_tendsto_zero`). -/
theorem degenerate_limit {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    ∃ mc : ℝ, 0 < mc ∧ mc < 1 ∧ ∀ m : ℝ, mc ≤ m → m < 1 → c ∈ Sm κ m := by
  sorry

end CStar
