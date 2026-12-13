/-
  CStarSpine/Pushed.lean
  Unconditional assembly of Theorem 1.1(vi), the borderline case, Theorem 1.3 (forward motion)
  and Theorem 1.4 at the three explicit points. The exact numerical inequalities are
  machine-checked; the final theorems depend on sorry'd analytic steps in Deep.lean.
-/
import CStarSpine.Closure

open Real Set Filter Topology Finset

noncomputable section

namespace CStar

theorem closedPos (p : Params) : SClosedPos p := fun u hu c hlim hc => S_closed p u hu hlim hc

theorem S_nonempty (p : Params) : (S p).Nonempty :=
  ⟨max p.c0 (cKappa p.κ) + 1, part_iii p (by linarith [le_max_left p.c0 (cKappa p.κ)])
    (by linarith [le_max_right p.c0 (cKappa p.κ)])⟩

/-- Theorem 1.1(vi): the minimal wave speed exists and c* ≥ c₀. -/
theorem part_vi (p : Params) : IsLeast (S p) (sInf (S p)) ∧ p.c0 ≤ sInf (S p) :=
  min_exists_of p (closedPos p) (fun c hc => nonexist p hc) (S_nonempty p)

/-- Theorem 1.1(iv) at the borderline m̄ = 2/(κ+2): 𝒮 = [c₀, ∞), c₀ attained. -/
theorem borderline (p : Params) (h : p.mb = 2 / (p.κ + 2)) : p.c0 ∈ S p ∧ S p = Ici p.c0 :=
  borderline_of p h (closedPos p) (fun c hc => nonexist p hc) (fun c h1 h2 => part_iii p h1 h2)

/-- Theorem 1.3 / Proposition 5.4 for m̄ ∈ (0,1): every weak travelling wave moves forward. -/
theorem theorem13 (p : Params) {N M : ℝ → ℝ} {c : ℝ} (h : IsWeakTW p N M c) : 0 < c :=
  forward_motion p h

/-- Parameter point 1 of Theorem 1.4: (κ, m̄) = (1, 0.99). -/
def Pt1 : Params := ⟨1, 0.99, by norm_num, by norm_num, by norm_num⟩

/-- Exact window inequality δ(c₁) ≥ π²/T² at point 1 (c₁ = 0.2039, η = 0.5, T = 6). -/
theorem window_ineq_1 : Real.pi ^ 2 / (6:ℝ) ^ 2 ≤ deltaW Pt1 0.2039 0.5 6 := by
  refine deltaW_ge_of Pt1 (sHi := 14688503/100000000) (XHi := 286439/100000) (KLo := 305063/62500) (YLo := 658817/5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · simp only [Pt1, Params.r]; norm_num
  · refine le_trans (exp_le_taylor_sq (by norm_num) (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · simp only [Pt1]; norm_num
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 25)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · simp only [Pt1, Params.r]; norm_num

lemma c0_le_c1_1 : Pt1.c0 < 0.2039 := by
  show 2 * Real.sqrt (1 - 0.99) < 0.2039
  have : Real.sqrt (1 - 0.99) < 0.2039 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Theorem 1.4 at point 1, conditional on the window criterion (machine-checked). -/
theorem theorem14_pt1_of
    (hwin : ∀ c, 0 < c → 4 * (1 - (0.5:ℝ)) * Pt1.r ≤ c ^ 2 →
      Real.pi ^ 2 / (6:ℝ) ^ 2 ≤ deltaW Pt1 c 0.5 6 → c ∉ S Pt1) :
    ∀ c ∈ Icc Pt1.c0 0.2039, c ∉ S Pt1 :=
  cor_window_of Pt1 (by norm_num) (by norm_num) (by norm_num) hwin (c0_le_c1_1).le
    window_ineq_1

/-- Theorem 1.4 at point 1 (depends on sorry: window criterion, closedness, nonexist, part_iii). -/
theorem theorem14_pt1 :
    (∀ c ∈ Icc Pt1.c0 0.2039, c ∉ S Pt1) ∧
    IsLeast (S Pt1) (sInf (S Pt1)) ∧ (0.2039:ℝ) < sInf (S Pt1) := by
  have hgap := theorem14_pt1_of (fun c hc harg hδ =>
    (window_criterion Pt1 hc (by norm_num) (by norm_num) (by norm_num)).2 harg hδ)
  obtain ⟨h1, h2, -⟩ := theorem14_of Pt1 (c0_le_c1_1) hgap (closedPos Pt1)
    (fun c hc => nonexist _ hc) (S_nonempty Pt1)
  exact ⟨hgap, h1, h2⟩


/-- Parameter point 2 of Theorem 1.4: (κ, m̄) = (10, 0.96). -/
def Pt2 : Params := ⟨10, 0.96, by norm_num, by norm_num, by norm_num⟩

/-- Exact window inequality δ(c₁) ≥ π²/T² at point 2 (c₁ = 0.4278, η = 0.35, T = 5). -/
theorem window_ineq_2 : Real.pi ^ 2 / (5:ℝ) ^ 2 ≤ deltaW Pt2 0.4278 0.35 5 := by
  refine deltaW_ge_of Pt2 (sHi := 28109223/100000000) (XHi := 1470991/250000) (KLo := 1961449/500000) (YLo := 505467/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · simp only [Pt2, Params.r]; norm_num
  · refine le_trans (exp_le_taylor_sq (by norm_num) (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · simp only [Pt2]; norm_num
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 25)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · simp only [Pt2, Params.r]; norm_num

lemma c0_le_c1_2 : Pt2.c0 < 0.4278 := by
  show 2 * Real.sqrt (1 - 0.96) < 0.4278
  have : Real.sqrt (1 - 0.96) < 0.4278 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Theorem 1.4 at point 2, conditional on the window criterion (machine-checked). -/
theorem theorem14_pt2_of
    (hwin : ∀ c, 0 < c → 4 * (1 - (0.35:ℝ)) * Pt2.r ≤ c ^ 2 →
      Real.pi ^ 2 / (5:ℝ) ^ 2 ≤ deltaW Pt2 c 0.35 5 → c ∉ S Pt2) :
    ∀ c ∈ Icc Pt2.c0 0.4278, c ∉ S Pt2 :=
  cor_window_of Pt2 (by norm_num) (by norm_num) (by norm_num) hwin (c0_le_c1_2).le
    window_ineq_2

/-- Theorem 1.4 at point 2 (depends on sorry: window criterion, closedness, nonexist, part_iii). -/
theorem theorem14_pt2 :
    (∀ c ∈ Icc Pt2.c0 0.4278, c ∉ S Pt2) ∧
    IsLeast (S Pt2) (sInf (S Pt2)) ∧ (0.4278:ℝ) < sInf (S Pt2) := by
  have hgap := theorem14_pt2_of (fun c hc harg hδ =>
    (window_criterion Pt2 hc (by norm_num) (by norm_num) (by norm_num)).2 harg hδ)
  obtain ⟨h1, h2, -⟩ := theorem14_of Pt2 (c0_le_c1_2) hgap (closedPos Pt2)
    (fun c hc => nonexist _ hc) (S_nonempty Pt2)
  exact ⟨hgap, h1, h2⟩


/-- Parameter point 3 of Theorem 1.4: (κ, m̄) = (100, 0.85). -/
def Pt3 : Params := ⟨100, 0.85, by norm_num, by norm_num, by norm_num⟩

/-- Exact window inequality δ(c₁) ≥ π²/T² at point 3 (c₁ = 0.7891, η = 0.2, T = 4.5). -/
theorem window_ineq_3 : Real.pi ^ 2 / (4.5:ℝ) ^ 2 ≤ deltaW Pt3 0.7891 0.2 4.5 := by
  refine deltaW_ge_of Pt3 (sHi := 37772849/100000000) (XHi := 13809602/1000000) (KLo := 1572931/500000) (YLo := 58099/2500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · simp only [Pt3, Params.r]; norm_num
  · refine le_trans (exp_le_taylor_four (by norm_num) (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · simp only [Pt3]; norm_num
  · refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 25)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · simp only [Pt3, Params.r]; norm_num

lemma c0_le_c1_3 : Pt3.c0 < 0.7891 := by
  show 2 * Real.sqrt (1 - 0.85) < 0.7891
  have : Real.sqrt (1 - 0.85) < 0.7891 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Theorem 1.4 at point 3, conditional on the window criterion (machine-checked). -/
theorem theorem14_pt3_of
    (hwin : ∀ c, 0 < c → 4 * (1 - (0.2:ℝ)) * Pt3.r ≤ c ^ 2 →
      Real.pi ^ 2 / (4.5:ℝ) ^ 2 ≤ deltaW Pt3 c 0.2 4.5 → c ∉ S Pt3) :
    ∀ c ∈ Icc Pt3.c0 0.7891, c ∉ S Pt3 :=
  cor_window_of Pt3 (by norm_num) (by norm_num) (by norm_num) hwin (c0_le_c1_3).le
    window_ineq_3

/-- Theorem 1.4 at point 3 (depends on sorry: window criterion, closedness, nonexist, part_iii). -/
theorem theorem14_pt3 :
    (∀ c ∈ Icc Pt3.c0 0.7891, c ∉ S Pt3) ∧
    IsLeast (S Pt3) (sInf (S Pt3)) ∧ (0.7891:ℝ) < sInf (S Pt3) := by
  have hgap := theorem14_pt3_of (fun c hc harg hδ =>
    (window_criterion Pt3 hc (by norm_num) (by norm_num) (by norm_num)).2 harg hδ)
  obtain ⟨h1, h2, -⟩ := theorem14_of Pt3 (c0_le_c1_3) hgap (closedPos Pt3)
    (fun c hc => nonexist _ hc) (S_nonempty Pt3)
  exact ⟨hgap, h1, h2⟩

end CStar
