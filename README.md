# Linear determinacy of the minimal wave speed: Lean 4 proof spine

Lean 4 companion development for the paper

> **Linear determinacy of the minimal wave speed in a model of tumour invasion with degenerate, cross-dependent diffusion**

which studies travelling waves of the tumour-invasion model of Colson et al. (2021),
`N_t = ((1-M) N_x)_x + N(1-N)`, `M_t = -kappa M N`, and shows that the minimal wave speed
`c*` is linearly determined (`c* = c_0 = 2 sqrt(1 - mbar)`) in an explicit parameter range.

**Author:** Alan Okpechi Calderón  
**Affiliation:** Independent Researcher  
**Contact:** Okpechicalderon@gmail.com  
**License:** MIT

## Preprint

- **PDF (40 pages):** [`paper/linear-determinacy-cstar.pdf`](paper/linear-determinacy-cstar.pdf)
- **LaTeX source:** [`paper/linear-determinacy-cstar.tex`](paper/linear-determinacy-cstar.tex) (with [`paper/regime-diagram.pdf`](paper/regime-diagram.pdf))

## What is formalized

This is a **partial** formalization. It machine-checks the algebraic, logical and
rational-certificate steps of the proof spine; the deep ODE/PDE analytic steps (monotone
iteration, barriers, equivalence with weak travelling waves, window criterion, continuation
and closedness arguments, the case `mbar = 1`) are *stated* in `CStarSpine/Deep.lean` and left
as explicit `sorry` placeholders. The proofs in the paper do not depend on the Lean development.

Audit summary (`#print axioms` applied by `Audit.lean`):

| Quantity | Count |
|---|---|
| Declarations audited | **214** |
| Depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) | **138** |
| Depend additionally on `sorryAx` (downstream of a `sorry`) | 76 |
| `sorry` placeholders, all in `CStarSpine/Deep.lean` | **15** |
| Custom axioms | **0** |

`CStarSpine/BeyondCore.lean`, `CStarSpine/Uniform.lean` and the rational window inequalities in
`CStarSpine/Pushed.lean` are `sorry`-free.

## Layout

| File | Content |
|---|---|
| `CStarSpine/Params.lean`, `Reaction.lean`, `Green.lean`, `Framework.lean` | parameters, reaction term, linear spreading data, framework |
| `CStarSpine/Deep.lean` | the 15 stated analytic steps (`sorry`) |
| `CStarSpine/Main.lean`, `Shooting.lean`, `Closure.lean` | main logical derivation, shooting and window criterion, closure arguments |
| `CStarSpine/Pushed.lean`, `Uniform.lean`, `Final.lean` | pushed-front certificates, uniform window near `mbar = 1`, final theorem assembly |
| `CStarSpine/BeyondCore.lean`, `Beyond.lean`, `OpenProblems.lean` | the `mbar#` / `c#` threshold theorem, `Phi`, reduced open problem |
| `Audit.lean` | `#print axioms` for all audited declarations |

## Build

Toolchain: `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1` (pinned in `lakefile.toml` and `lake-manifest.json`).
Install [elan](https://github.com/leanprover/elan), then:

```bash
lake exe cache get && lake build && lake env lean Audit.lean
```

`lake build` completes with 8,721 jobs and no errors (including Mathlib modules).
`lake env lean Audit.lean` prints the axiom dependencies of the 214 audited declarations.
Note that `Audit.lean` sits at the repository root, not inside `CStarSpine/`.

## Citation

If you use this development, please cite the release `v1.0.0` of this repository together with the paper above.

## License

MIT, see [LICENSE](LICENSE).
