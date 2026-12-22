# On conditioning a self-similar growth-fragmentation by its intrinsic area

[![CI](https://github.com/igor-kortchemski/growth-fragmentation-area/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/growth-fragmentation-area/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

The CI badge shows the build of the current `main`: the library, the three Challenges and their
Solutions, and the axioms of the 18 theorems. On 22 December 2026, the full preflight of
[Palomar](https://github.com/PalomarRegistry), a registry of Lean formalizations, passed on commit
`6202456` for all three entries: [A](https://github.com/igor-kortchemski/growth-fragmentation-area/actions/runs/50943651528), [B](https://github.com/igor-kortchemski/growth-fragmentation-area/actions/runs/50943664366), [C](https://github.com/igor-kortchemski/growth-fragmentation-area/actions/runs/50943676452). Later commits change documentation only. Details are in the
[report](FORMALIZATION_REPORT.md#verification).

This is a Lean 4 and Mathlib formalization of *On conditioning a self-similar growth-fragmentation
by its intrinsic area* by Jean Bertoin, Nicolas Curien and Igor Kortchemski, *Annales de l'Institut
Henri Poincaré, Probabilités et Statistiques* 57 (2021), no. 2, 1136–1156,
[doi:10.1214/20-AIHP1110](https://doi.org/10.1214/20-AIHP1110)
([arXiv:1908.07830v1](https://arxiv.org/abs/1908.07830v1)). **All 16 numbered results of the paper
are stated in Lean and proved, together with two companion statements on the canonical measure.
Four printed statements are corrected ([below](#main-results)). No result cited by the paper is
assumed. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no
`sorry` outside the Challenges.**
Links: [statements](GrowthFragmentationArea/Statements) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

## Main results

A self-similar growth-fragmentation $\mathbf X$ with index $\alpha$ is driven by a Lévy process
$\xi$ with no positive jumps, whose Lévy measure has infinite mass, and by its cumulant $\kappa$,
which has two roots $0<\omega_-<\omega_+$ (Cramér's condition). The intrinsic area $\mathcal A$ is
the terminal value of the additive martingale at $\omega_-$, and $\mathcal P_1(\mathcal A>r)\sim
c\,r^{-\omega_+/\omega_-}$. The paper shows that $\mathcal A$ has a smooth positive density $a$ with
a local tail $a(r)\sim c(\omega_+/\omega_-)r^{-1-\omega_+/\omega_-}$ (Theorems 1.1 and 1.2), through
recursive distributional equations at first-passage times (Section 3). The densities
$a(\mathcal B(n),r)$ of the weighted sums over the birth masses of generation $n+1$ are martingales
(Theorem 4.1), which define the conditional laws $\mathcal P_1(\cdot\mid\mathcal A=r)$ by tilting
(Corollary 4.2). The paper studies them as $r\to\infty$ (Corollary 4.5) and under the canonical
measure $\mathcal N^-_0$, for $\alpha<0$ (Lemma 4.6 and Proposition 4.7).

Names are in the namespace `GrowthFragmentationArea`. The statements are in
[Statements](GrowthFragmentationArea/Statements) and the theorems in
[Results.lean](GrowthFragmentationArea/Results.lean). The table lists the main results; each is
compared in one of three Palomar entries.

| Entry | Paper | Lean | Statement |
| --- | --- | --- | --- |
| A | Theorem 1.1 | [`theorem1_1`](GrowthFragmentationArea/Statements/Sections13.lean) | $\mathcal P_1(\mathcal A\in dr)=a(r)\,dr$, $a=0$ on $(-\infty,0]$, $a$ smooth on $(0,\infty)$, every $a^{(n)}\to0$ at $0^+$ and at $\infty$ |
| A | Theorem 1.2 | [`theorem1_2`](GrowthFragmentationArea/Statements/Sections13.lean) | $a(r)\sim c\,(\omega_+/\omega_-)\,r^{-1-\omega_+/\omega_-}$, and $a(r)>0$ for every $r>0$ |
| A | Lemmas 3.1–3.4 | [`lemma3_1`](GrowthFragmentationArea/Statements/Sections13.lean) to [`lemma3_4`](GrowthFragmentationArea/Statements/Sections13.lean) | size-biased law of $\mathcal A$ under $\mathcal Q^-_1$; decomposition at the first passage above $x$; moment and small-$x$ estimates; discretisation at the supremum (corrected) |
| A | Lemma 3.5, Corollaries 3.6, 3.7 | [`lemma3_5`](GrowthFragmentationArea/Statements/Sections13.lean), [`corollary3_6`](GrowthFragmentationArea/Statements/Sections13.lean), [`corollary3_7`](GrowthFragmentationArea/Statements/Sections13.lean) | $\mathcal A_x=\sum_ix_i^{\omega_-}\mathcal A_i$ has a density $a(x,\cdot)$, continuous in $x\in\ell^{\omega_-}_+$; $r^{1+\omega_+/\omega_-}a(x,r)$ tends to (3.6), or has liminf at least (3.7), $c(\omega_+/\omega_-)\sum_jx_j^{\omega_+}$ |
| B | Theorem 4.1 | [`theorem4_1`](GrowthFragmentationArea/Statements/Section4.lean) | $(a(\mathcal B(n),r))_n$ is a $\mathcal G(n)$-martingale with mean $a(r)>0$ |
| B | Corollary 4.2, Lemma 4.3, Corollary 4.4 | [`corollary4_2`](GrowthFragmentationArea/Statements/Section4.lean), [`lemma4_3`](GrowthFragmentationArea/Statements/Section4.lean), [`corollary4_4`](GrowthFragmentationArea/Statements/Section4.lean) | $\mathcal P_1(\cdot\mid\mathcal A=r)$ exists, is measurable in $r$ and disintegrates $\mathcal P_1$; its scaling in the initial mass; $\mathcal X^{(\mathcal A^{-1/\omega_-})}$ as a mixture |
| B | Corollary 4.5 | [`corollary4_5`](GrowthFragmentationArea/Statements/Section4.lean) | as $r\to\infty$, $a(\mathcal B(n),r)/a(r)\to\mathcal M^+(n)$ in $L^1$, and $\mathcal P_1(\cdot\mid\mathcal A=r)$ on $\mathcal G(n)$ tends to $\mathcal M^+(n)\,\mathcal P_1$ uniformly over events (corrected) |
| C | Lemma 4.6 | [`lemma4_6`](GrowthFragmentationArea/Statements/Section4.lean) | for $\alpha<0$, $\mathcal N^-_0(\mathcal A>r)=c\,(\omega_+/\omega_\Delta)\,r^{-\omega_\Delta/\omega_-}$, $\omega_\Delta=\omega_+-\omega_-$ (corrected) |
| C | Proposition 4.7 | [`proposition4_7`](GrowthFragmentationArea/Statements/Section4.lean) | $\mathcal N^-_0=c\,(\omega_+/\omega_-)\int_0^\infty\mathcal N^-_0(\cdot\mid\mathcal A=r)\,r^{-1-\omega_\Delta/\omega_-}\,dr$ (corrected) |

Entry C also compares two companion statements, which the paper uses without stating them: the
canonical measure $\mathcal N^-_0$ exists and is unique (`existsCanonicalMeasure`), and its Eve cell
has the law $n^-_0$ of the paper (`canonicalEveMarginal`). The
[report](FORMALIZATION_REPORT.md#result-correspondence) lists all 18 theorems with their hypotheses.

**Corrections.** Four printed statements are corrected. In Lemma 3.4 the post-supremum sum includes
the jump at the time of the supremum ($t\ge0$, with $\vec\eta(0-)=0$), and the limit in (ii) is
shown to exist. Corollary 4.5 is printed as a limit for every $\mathcal G(n)$-measurable $G\ge0$; the
paper's proof gives the $L^1$ convergence of the likelihood ratios, hence the limit for bounded $G$
only, and an independent check by hand, not formalized, found an unbounded $G$ for which the limit
fails. Lean proves the $L^1$ convergence, the uniform convergence over events of $\mathcal G(n)$, the
limit for bounded $G$ and a lower bound for every $G\ge0$. The constant of Lemma 4.6 is
$c\,\omega_+/\omega_\Delta$, not $c$; in Proposition 4.7 the exponent is $-1-\omega_\Delta/\omega_-$,
not $-1+\omega_\Delta/\omega_-$, and the constants follow Lemma 4.6. See
[Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper), which also lists the
conventions fixed by the formalization.

**Proof routes.** The results that the paper cites are proved here or in the formalization of
arXiv:1605.00581 that this one builds on, among them the Fourier decay of Liu's smoothing
transforms, the positivity of the density near $0$ (Biggins and Grey), fluctuation identities of
spectrally negative Lévy processes, Luxemburg's convolution estimate and the Daniell–Kolmogorov
extension. See the [report](FORMALIZATION_REPORT.md#proofs-and-their-relation-to-the-paper).

**Compared statements.** Three Challenges,
[GrowthFragmentationAreaChallenge/A.lean](GrowthFragmentationAreaChallenge/A.lean) to
[GrowthFragmentationAreaChallenge/C.lean](GrowthFragmentationAreaChallenge/C.lean), restate the
compared results with Mathlib alone, including every definition they use. A local run of the check
of Lean's Comparator has compared each Challenge with its Solution, on 22 December 2026, on the Lean
sources of the first public commit: for every entry, the statements and all the constants they reach
match, the Solution uses only the permitted axioms, and `leanchecker` and NanoDa replay it.

Not formalized: the remarks of the paper.

## Where to start

- [GrowthFragmentationAreaChallenge/](GrowthFragmentationAreaChallenge): the three Challenges, with
  all their definitions, importing only Mathlib. Their `sorry`s are deliberate, since these files
  only state. [GrowthFragmentationAreaSolution/](GrowthFragmentationAreaSolution) exports the proved
  declarations, and [comparator/](comparator) lists the compared names of each entry.
- [Defs.lean](GrowthFragmentationArea/Defs.lean) and
  [DefsSystems.lean](GrowthFragmentationArea/DefsSystems.lean): the standing assumptions, the
  intrinsic area and its densities, marked Lévy processes, cell systems, conditioning on the area
  and the canonical measure.
- [Statements/](GrowthFragmentationArea/Statements): the 18 statements, in two files.
- [Results.lean](GrowthFragmentationArea/Results.lean): one theorem per statement, and
  [Nodes/](GrowthFragmentationArea/Nodes): the proofs.

## Verify

The project pins Lean `v4.35.0` and Mathlib `v4.35.0` (commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`). It builds on
[growth-fragmentation-martingales](https://github.com/igor-kortchemski/growth-fragmentation-martingales)
(commit `24a558e1af69858cce89df74809eee0dd562c481`), the formalization of arXiv:1605.00581, and
through it on [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) `v1.1.0`,
[percolation-looptrees](https://github.com/igor-kortchemski/percolation-looptrees),
[self-similar-markov-chains](https://github.com/igor-kortchemski/self-similar-markov-chains),
[planar-maps-growth-fragmentations](https://github.com/igor-kortchemski/planar-maps-growth-fragmentations)
and [random-stable-looptrees](https://github.com/igor-kortchemski/random-stable-looptrees). All pins
are locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/growth-fragmentation-area.git
cd growth-fragmentation-area
lake exe cache get
lake build
lake build GrowthFragmentationAreaChallenge GrowthFragmentationAreaSolution
```

Do not run `lake update`. In VS Code, open the cloned folder itself.

To compare a Challenge with its Solution, run
`python3 -I scripts/local_compare.py ../compare-out-A --config comparator/A.json` from the clone,
and likewise for `B` and `C`. Each output folder must lie outside the clone and be new or empty.
The script checks three things:
- the declarations of the configuration match, with every constant they reach;
- they use only the permitted axioms;
- the Solution replays in two kernel checkers shipped with Lean, `leanchecker` and NanoDa.

It runs without the sandbox of `lake comparator` and is not an official Palomar report. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs the builds above and checks the axioms of
the 18 theorems; it does not run the comparison.

Palomar's official full preflight, which the manual
[Palomar workflow](.github/workflows/palomar.yml) runs for one entry at a time, passed on commit `6202456` on 22 December 2026 for entries
[A](https://github.com/igor-kortchemski/growth-fragmentation-area/actions/runs/50943651528), [B](https://github.com/igor-kortchemski/growth-fragmentation-area/actions/runs/50943664366), [C](https://github.com/igor-kortchemski/growth-fragmentation-area/actions/runs/50943676452): Lean and con-ron accept every declaration, NanoDa accepts, and the Comparator check
passes. This preflight is the submitter's check, distinct from Palomar's own verification of a
submitted commit. The CI run on `6202456` passed the same day.

## How it was made

The formalization was produced on 21 and 22 December 2026 with AI coding agents under the direction
of Igor Kortchemski, a coauthor of the paper. The agents ran in Claude Code (Claude Opus and Sonnet,
as coordinator, workers and auditors) and OpenAI Codex (GPT-6.2 Sol for proofs, GPT-6.3 Astra for
proof routes, decisions on corrected readings and statement reviews), and DeepSeek and Kimi
(Moonshot AI) models wrote proofs through Open Math OS. Two reviewers of different families, GPT-6.3
Astra and Gemini Carbon High (Google), read each of the 18 statements blind and separately against
the paper, and both approved all 18 before proof work on them began. At Igor Kortchemski's request,
GPT-6.3 Astra then reviewed and ratified these approvals and the decisions on corrected readings.
The kernel checked every proof. No human line-by-line review of the proofs is claimed. The
[report](FORMALIZATION_REPORT.md#statement-review) gives the review history.

## License and citation

The Lean code and documentation are licensed under [Apache-2.0](LICENSE). The license does not cover
the paper, which is not redistributed here. Author and maintainer of the formalization: Igor
Kortchemski. To cite the mathematics, cite the paper; to cite this formalization, see
[CITATION.cff](CITATION.cff) and give the commit used. Report problems or propose changes through
the [issue tracker](https://github.com/igor-kortchemski/growth-fragmentation-area/issues) or a pull
request, keeping the pinned versions and the statements unchanged.
