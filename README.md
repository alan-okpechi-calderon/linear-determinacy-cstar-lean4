# Linear determinacy of the minimal wave speed: Lean 4 proof spine and verification scripts

Companion repository for the paper

> **Linear determinacy of the minimal wave speed in a model of tumour invasion with degenerate, cross-dependent diffusion**

which studies travelling waves of the tumour-invasion model of Colson et al. (2021),
`N_t = ((1-M) N_x)_x + N(1-N)`, `M_t = -kappa M N`, and shows that the minimal wave speed
`c*` is linearly determined (`c* = c_0 = 2 sqrt(1 - mbar)`) for `mbar <= 52/(25 kappa + 52)`.

**Author:** Alan Okpechi Calderón  
**Affiliation:** Independent Researcher  
**Contact:** Okpechicalderon@gmail.com  
**License:** MIT

## Preprint

- **PDF (43 pages, release `v1.1.1`, archived on Zenodo at [doi:10.5281/zenodo.25143699](https://doi.org/10.5281/zenodo.25143699)):** [`paper/linear-determinacy-cstar.pdf`](paper/linear-determinacy-cstar.pdf)
- **LaTeX source:** [`paper/linear-determinacy-cstar.tex`](paper/linear-determinacy-cstar.tex) (with [`paper/regime-diagram.pdf`](paper/regime-diagram.pdf))

The proofs in the paper are complete and self-contained. Neither the Lean development nor the
scripts below are needed to follow them.

## Verification scripts (`scripts/`)

| Script | What it does | Run | Needs |
|---|---|---|---|
| [`scripts/verify_table3.py`](scripts/verify_table3.py) | Recomputes every entry of **Table 3** (the rational certificates behind Theorem 1.4(b)) in exact rational arithmetic (`fractions.Fraction`). It applies the rounding directions of steps 1–6 in the proof, compares each value digit for digit with the printed table, and checks `sbar^2 >= Xi`, `c1 >= c0` and `delta_lower > pibar_W` (printed as `pibar_ell` by the script). Margins: 9.412e-4, 1.957e-4, 1.130e-4. | `python3 scripts/verify_table3.py` | Python 3 (standard library only), under a second |
| [`scripts/shooting_sanity.py`](scripts/shooting_sanity.py) | Independent double-precision shooting code (**not a proof**). It reproduces representative numerical values of Section 9: `c*(1, 0.9) ~ 0.69250`, `1 - Phi(0.30) ~ 1.30e-4`, `1 - Phi(0.36) ~ 1.79e-3`, and pulled behaviour at `mbar = 52/77, 0.70, 0.75` against pushed behaviour at `mbar = 0.80` (kappa = 1). | `python3 scripts/shooting_sanity.py` | Python 3, numpy, scipy; a few minutes |

Both scripts exit with status 0 when every check passes. In the paper, the Table 3 quantity `Xi = c1^2 - 4(1-eta) r` was called `A` in earlier drafts, and the window length, now the script letter `\mathscr{W}` in the paper, was called `ell` (and earlier `T`).

## What is formalized

This is a **partial** formalization. It machine-checks the algebraic, logical and
rational-certificate steps of the proof spine. The deep ODE/PDE analytic steps (monotone
iteration, barriers, equivalence with weak travelling waves, window criterion, continuation
and closedness arguments, the case `mbar = 1`) are *stated* in `CStarSpine/Deep.lean` and left
as exactly **15** explicit `sorry` placeholders. The proofs in the paper do not depend on the Lean development.

Audit summary (`#print axioms` applied by `Audit.lean`):

| Quantity | Count |
|---|---|
| Declarations audited | **214** |
| Depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) | **138** |
| Depend additionally on `sorryAx` (downstream of a `sorry`) | 76 |
| `sorry` placeholders, all in `CStarSpine/Deep.lean` | **15** |
| Custom axioms | **0** |

## Correspondence between the paper and the Lean declarations

Namespace `CStar`; files in `CStarSpine/`. A declaration is **sorry-free** if it depends only on the three
standard axioms. It is **conditional** if it is proved in Lean from the statements in `Deep.lean`, so it is complete only modulo those placeholders. Theorem numbers refer to the current preprint.

| Result in the paper | File: declarations | Status |
|---|---|---|
| Theorem 4.4: inequalities (4.3)–(4.5), `mbar# > 2/(kappa+2)`, `c# < c_kappa` | `BeyondCore.lean`: `beyond_core`, `beyond_suff`; `Beyond.lean`: `thm_beyond_thresholds`, `cSharp_lt_cKappa` | sorry-free |
| Proposition 9.3 (uniform window) | `Uniform.lean`: `uniform_window` | sorry-free |
| Theorem 1.4(b): rational inequalities of Table 3 | `Pushed.lean`: `window_ineq_1`, `window_ineq_2`, `window_ineq_3` | sorry-free |
| Corollary 9.2: monotonicity of delta in c | `Closure.lean`: `deltaW_anti`, `cor_window_of` | sorry-free |
| Theorems 4.4 and 8.6, Corollary 8.7, Proposition 8.5(a),(c),(d),(f) | `Beyond.lean`: `thm_beyond`, `mpp_ge_mSharp`, `cstar_le_cSharp`, `Phi_spec`, `Phi_eq_of_ge_cSharp`, `halfLine_iff_Phi_antitone`, `Phi_small` | conditional |
| Theorem 1.4(a),(b) | `Final.lean`: `theorem14a`; `Pushed.lean`: `theorem14_pt1`, `theorem14_pt2`, `theorem14_pt3` | conditional |
| Open problem 1(a) and Corollary 8.7(d) | `OpenProblems.lean`: `openProblem1a_iff` | conditional |
| Theorem 8.1 (closedness, the case `mbar_j = mbar` of Theorem 8.3) | `Deep.lean`: `S_closed` (derived from `S_joint_closed`, **no `sorry` of its own**) | conditional |
| Proposition 5.3 / Theorem 1.3(i) | `Deep.lean`: `forward_motion` (derived from `forward_motion_gen`, **no `sorry` of its own**) | conditional |

### The 15 `sorry` placeholders (all in `CStarSpine/Deep.lean`)

| # | Declaration | Result in the paper |
|---|---|---|
| 1 | `kink_upper` | Lemma 3.3 (upper solutions with corners) |
| 2 | `kink_lower` | Lemma 3.3 (lower solutions with corners) |
| 3 | `exists_profile_of_barriers` | Propositions 3.4–3.5 (monotone iteration, limits) |
| 4 | `critical_barriers` | Proposition 4.1 |
| 5 | `super_barriers` | Proposition 4.2 |
| 6 | `beyond_barriers` | barrier pair of Theorem 4.4 (only the packaging; all inequalities are sorry-free in `BeyondCore.lean`) |
| 7 | `forward` | Proposition 5.1 |
| 8 | `nonexist` | Theorem 5.4 |
| 9 | `forward_motion_gen` | Proposition 5.3 / Theorem 1.3(i) |
| 10 | `cont_monotone` | Theorem 6.9 |
| 11 | `uniqueness` | Theorem 6.10 |
| 12 | `S_joint_closed` | Theorem 8.3 |
| 13 | `window_criterion` | Proposition 9.1 |
| 14 | `degenerate_wave` | Theorem 1.3(ii), Propositions 10.4–10.5 |
| 15 | `degenerate_limit` | Theorem 10.7 / Theorem 1.5(c) |

**Note on the count.** Appendix B of the first public preprint (commit `80cf3e2`) listed **16** `Deep.lean` declarations next to "15 `sorry`". The extra
name was `S_closed`, which is derived from `S_joint_closed` and has no `sorry` of its own. The count of placeholders has always
been 15, matching `Audit.lean` and `grep -c sorry` on the proof bodies of `Deep.lean`.

## Layout

| File | Content |
|---|---|
| `CStarSpine/Params.lean`, `Reaction.lean`, `Green.lean`, `Framework.lean` | parameters, reaction term, linear spreading data, framework |
| `CStarSpine/Deep.lean` | the 15 stated analytic steps (`sorry`) |
| `CStarSpine/Main.lean`, `Shooting.lean`, `Closure.lean` | main logical derivation, shooting and window criterion, closure arguments |
| `CStarSpine/Pushed.lean`, `Uniform.lean`, `Final.lean` | pushed-front certificates, uniform window near `mbar = 1`, final theorem assembly |
| `CStarSpine/BeyondCore.lean`, `Beyond.lean`, `OpenProblems.lean` | the `mbar#` / `c#` threshold theorem, `Phi`, reduced open problem |
| `Audit.lean` | `#print axioms` for all audited declarations |
| `scripts/` | exact-rational Table 3 check and shooting sanity check |
| `paper/` | preprint PDF and LaTeX source |

## Build (Lean)

Toolchain: `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1` (commit `0df444a3`; pinned in `lakefile.toml` and `lake-manifest.json`).
Install [elan](https://github.com/leanprover/elan), then:

```bash
lake exe cache get && lake build && lake env lean Audit.lean
```

`lake build` completes with 8,721 jobs and no errors (including Mathlib modules).
`lake env lean Audit.lean` prints the axiom dependencies of the 214 audited declarations.
Note that `Audit.lean` sits at the repository root, not inside `CStarSpine/`.

## Versions

- **v1.0.0** (commit `9afffb3`): the Lean sources cited in the paper. The Lean files have not changed since.
- **v1.1.0**: earlier tagged version (Section 8.3 restructuring and verified citations).
- **v1.1.1**: the version cited in the paper, archived on Zenodo at [doi:10.5281/zenodo.25143699](https://doi.org/10.5281/zenodo.25143699). Adds the 43-page preprint (`paper/`) and the verification scripts (`scripts/`); Lean sources identical to v1.0.0.
- **main**: may move after v1.1.1; cite the tag or the Zenodo DOI, not the branch.

## Citation

If you use this development, please cite release `v1.1.1` of this repository (Zenodo archive [doi:10.5281/zenodo.25143699](https://doi.org/10.5281/zenodo.25143699)) together with the paper above.

## License

MIT, see [LICENSE](LICENSE).
