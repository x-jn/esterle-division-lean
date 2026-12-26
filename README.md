# Incomparable division subspaces for shifts on Banach spaces of analytic functions

**Jianuo Xu** · 26 December 2026 · [Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Source ZIP](dist/esterle-division-hexagon.zip) · [Hexagon 2612.08076](https://hexagonmath.org/2612.08076)

## Result

Let $E$ be a nonzero complex Banach space continuously embedded in the holomorphic functions on the open unit disc with the compact-open topology. Suppose that $S h=zh$ and $B h=(h-h(0))/z$ are bounded on $E$ and both spectral radii are one.

**Every such space contains a continuum of pairwise incomparable hyperinvariant division subspaces.** The generators form a norm-continuous family indexed by Cantor space. For each generator $v$, the norm-closed polynomial orbit and the closed commutant orbit are

$$[v]_E=\overline{\operatorname{span}}\{S^n v:n\geq0\},\qquad C(v)=\overline{\{Tv:T\in\mathcal L(E),\ TS=ST\}}.$$

Both are proper, invariant and admit division by every interior zero, including the derivative value at the removed zero. No generator belongs to the closed commutant orbit of another generator. The larger orbits can all lie strictly inside a prescribed closed hyperinvariant subspace containing a zero-free function. They can simultaneously avoid a given norm-compact set missing zero and restrict point evaluations to arbitrarily small norms on a prescribed compact subset of the disc.

A second construction gives a strictly descending chain of hyperinvariant division subspaces with zero intersection. No basis or separability hypothesis is needed. The family theorem is in [Family.lean](lean/Esterle/Family.lean) and the chain theorem in [Descent.lean](lean/Esterle/Descent.lean).

[Esterle](https://arxiv.org/abs/2005.02695) posed the existence question. [Esterle and Volberg](https://www.numdam.org/item/ASENS_2002_4_35_2_185_0/) studied the weighted Hardy case. [Xu, version 2](https://hexagonmath.org/2612.07899v2) used a bilateral representation in that case. [Version 3, Section 9](https://hexagonmath.org/2612.07899v3) answers the general existence question and gives a related variational argument. The [proof of Atzmon, Godefroy and Kalton](https://doi.org/10.1023/B:POST.0000042837.92132.73) also yields qualitative noncyclicity. We develop the selection method to compare whole families of solutions. The formal proofs here use Mathlib directly.

## Why the separating vector exists

In any analytic Banach space $X$ with a bounded forward shift and at least one zero-free function, choose $a$ with $f(a)\ne0$ and a different point $b$ in the disc. Put $g=(z-b)f/((a-b)f(a))$. The set of zero-free functions taking value one at $a$ is closed by Hurwitz's theorem. Applying a metric form of [Ekeland's principle](https://doi.org/10.1016/0022-247X(74)90025-0) to distance from $g$ selects $v$ in this set. For a polynomial $p$ vanishing at $a$, a small positive step to $(1+tp)v$ stays in the set. Convexity of the norm cancels $t$ before any limit is taken. The resulting estimate is

$$\|v-g\|\leq 3\|u-g\|\qquad (u\in [v]_X,\ u(a)=1).$$

Since $g$ vanishes at $b$, this excludes $g$, hence $f$, from the orbit. For division in $E$, correct approximating polynomial multiples to vanish at $\lambda$ and apply the bounded operator $(I-\lambda B)^{-1}B$.

## Lean 4

[Challenge](lean/Challenge.lean) states all six comparison targets in Mathlib terms. [Solution](lean/Solution.lean) proves the same statements without importing Challenge. The only placeholders are in the independent statement file. [Acceptance](lean/Acceptance.lean) checks the proof dependencies and applies the theorems to the analytic Wiener algebra. See the [coverage table](docs/coverage.tsv), [verification notes](docs/verification.md) and [formalization metadata](lean/formalization.yaml).

| Paper | Declaration in `EsterleRegistry` |
| --- | --- |
| Theorem 1.1, Cantor family | `cantor_division` |
| Theorem 1.2, decreasing chain | `vanishing_chain` |
| Theorem 1.3, existence | `esterle_division` |
| Theorem 1.3, prescribed exclusion | `division_avoiding` |
| Theorem 1.4, forward shift only | `forward_avoidance` |
| Proposition 2.2, quantitative estimate | `quantitative_separation` |

The [model](lean/Esterle/Problem.lean) uses bounded point evaluations separating vectors on the open disc, analytic evaluation functions and bounds uniform on compact sets. These are precisely the data of a continuous linear injection into the compact-open function space. Values outside the disc are immaterial. The [forward model](lean/Esterle/Forward.lean) omits the backward shift and all spectral hypotheses. The proofs of [polynomial separation](lean/Esterle/Extremal.lean) do not require polynomial density, coefficient estimates or a basis. The comparison of spectral conventions in Lemma 3.1 and the applications in Section 7 are proved in the manuscript only.

### Reproduction

Use elan with the committed toolchain and Lake manifest. With a populated Mathlib cache the cache command can be omitted.

```sh
cd lean
lake exe cache get
lake build
lake env lean Acceptance.lean
```

For the paper, unpack the [ZIP](dist/esterle-division-hexagon.zip) in an empty directory and run `pdflatex -no-shell-escape -halt-on-error main.tex` twice. The bibliography is included.

## Production and license

Jianuo Xu directed the project. OpenAI Codex developed the argument, wrote the paper and Lean files and ran the automated checks. Codex checked the correspondence between the mathematical statements and the Lean declarations. No independent human review is claimed.

Copyright © 2026 Jianuo Xu. Original work is released under [CC BY 4.0](LICENSE). Cited works and the external Lean and Mathlib dependencies retain their own licenses.
