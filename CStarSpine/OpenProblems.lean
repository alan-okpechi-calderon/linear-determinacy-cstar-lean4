/-
  CStarSpine/OpenProblems.lean
  The problems left open in Section 11 (Discussion and open problems) of the revised manuscript,
  as Prop definitions.  NOT proved, NOT assumed as axioms; nothing in the spine depends on them.

  Open problem 1 now reads (INSERT 2 of MAT26/chunks.tex): proved are 𝒮(κ,m̄) = [c₀,∞) for
  m̄ ≤ m̄^#(κ) = 52/(25κ+52) (Beyond.lean: thm_beyond), Φ(c) = 1 - c²/4 on [c^#(κ),2)
  (Phi_eq_of_ge_cSharp), 1 - Φ(c) < 128c⁴/κ² for small c (Phi_small), Λ(κ) ⊇ (0, m̄^#(κ)]
  (Lam_contains_sharp) and (0,1) ∖ Λ(κ) ⊇ [m̄₁(κ),1) (Final.lean: Lam_disjoint).  Open are:
    (a) Φ non-increasing on (0, c^#(κ)]  ⇔ (Corollary cor:beyond(d)) every 𝒮(κ,m̄) is a half-line;
    (b) Λ(κ) = (0, m̄_pp(κ)], i.e. the pushed densities form the single interval (m̄_pp(κ),1);
    (c) the exact value of m̄_pp(κ) (only m̄^#(κ) ≤ m̄_pp(κ) < m̄₁(κ) is proved);
    (d) continuity of c*(κ,·) and the rate of c* → 0 as m̄ ↑ 1.

  Removed relative to earlier versions (now theorems):
    * the borderline m̄ = 2/(κ+2)                      → Pushed.lean : borderline
    * the pushed band near m̄ = 1 (c* > c₀)             → Final.lean  : theorem14a_mbar1
    * the fully degenerate case m̄ = 1 (Theorem 1.3)   → Final.lean  : S_degenerate, no_min_degenerate
    * c*(κ, m̄) → 0 as m̄ ↑ 1 (Theorem 1.5(c))         → Final.lean  : cstar_tendsto_zero
    * former Open problem 1(c), m̄_pp(κ) > 2/(κ+2)      → Beyond.lean : mpp_ge_mSharp
                                                         (restated and discharged below)
  The earlier question "does c* stay bounded away from 0 as m̄ ↑ 1" is *disproved*
  (cstar_tendsto_zero) and is therefore not listed.
-/
import CStarSpine.Beyond

open Real Set

noncomputable section

namespace CStar

/-- Open problem 1(a): is Φ(κ,·) non-increasing on (0, c^#(κ)] for every κ > 0? -/
def OpenProblem1a_PhiAntitone : Prop :=
  ∀ κ : ℝ, 0 < κ → AntitoneOn (Phi κ) (Ioc 0 (cSharp κ))

/-- Open problem 1(a), equivalent form: is 𝒮(κ, m̄) = [c*(κ, m̄), ∞) for every (κ, m̄)?
(Known for m̄ ≤ m̄^#(κ) = 52/(25κ+52).) -/
def OpenProblem1a_IntervalStructure : Prop :=
  ∀ κ m : ℝ, 0 < κ → m ∈ Ioo (0:ℝ) 1 → Sm κ m = Ici (cstar κ m)

/-- The two forms of Open problem 1(a) are equivalent (Corollary cor:beyond(d)).
This relates the two open statements; it proves neither. -/
theorem openProblem1a_iff : OpenProblem1a_IntervalStructure ↔ OpenProblem1a_PhiAntitone := by
  constructor
  · intro H κ hκ
    exact (halfLine_iff_Phi_antitone hκ).mp (fun m hm => H κ m hκ hm)
  · intro H κ m hκ hm
    exact (halfLine_iff_Phi_antitone hκ).mpr (H κ hκ) m hm

/-- Open problem 1(b): is the set of pushed densities an interval, (0,1) ∖ Λ(κ) = (m̄_pp(κ), 1)?
(Not implied by 1(a).) -/
def OpenProblem1b_PushedIsInterval : Prop :=
  ∀ κ : ℝ, 0 < κ → Ioo (0:ℝ) 1 \ Lam κ = Ioo (mpp κ) 1

/-- Open problem 1(c) (exact value of m̄_pp(κ); only m̄^#(κ) ≤ m̄_pp(κ) < m̄₁(κ) is proved):
no closed-form candidate is conjectured, so this is not formalised.  Placeholder marker only. -/
def OpenProblem1c_ExactValue : Prop := True

/-- Open problem 1(d), qualitative part: is c*(κ, ·) continuous on (0,1)? (It is non-increasing,
right-continuous and lower semicontinuous: Corollary 8.4. The rate of c* → 0 as m̄ ↑ 1 is not
formalised.) -/
def OpenProblem1d_Continuity : Prop :=
  ∀ κ : ℝ, 0 < κ → ContinuousOn (cstar κ) (Ioo (0:ℝ) 1)

/-- FORMER Open problem 1(c) (strict transition), now settled by Corollary cor:beyond(a). -/
def FormerOpenProblem1c_StrictTransition : Prop :=
  ∀ κ : ℝ, 0 < κ → 2 / (κ + 2) < mpp κ

/-- Corollary cor:beyond(a) settles former Open problem 1(c) (depends on Deep.lean through
beyond_barriers and the other sorry'd analytic statements; no sorry of its own). -/
theorem formerOpenProblem1c_solved : FormerOpenProblem1c_StrictTransition :=
  fun _ hκ => (mpp_ge_mSharp hκ).2

/-- Open problem 2 (PDE dynamics: spreading speed, convergence to the waves, stability,
well-posedness of the degenerate cross-diffusion system): not formalised. Placeholder marker only;
carries no mathematical content. -/
def OpenProblem2_PDEDynamics : Prop := True

/-- Open problem 3 (speed selection of the PDE dynamics when m̄ = 1; the travelling-wave side is
settled by Theorem 1.3): not formalised. Placeholder marker only. -/
def OpenProblem3_SpeedSelection : Prop := True

end CStar
