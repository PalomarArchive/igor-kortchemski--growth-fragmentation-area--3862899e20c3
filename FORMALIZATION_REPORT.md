# Formalization report

Lean 4 formalization of *On conditioning a self-similar growth-fragmentation by its intrinsic area*
by Jean Bertoin, Nicolas Curien and Igor Kortchemski. Names are in the namespace
`GrowthFragmentationArea`. Notation is that of the paper, with $\omega_\Delta=\omega_+-\omega_-$ and
$c$ the constant of the tail $\mathcal P_1(\mathcal A>r)\sim c\,r^{-\omega_+/\omega_-}$ (the paper's
display (1)).

## Scope and versions

- **Paper formalized:** arXiv:1908.07830v1. The published version, Ann. Inst. H. Poincaré Probab.
  Statist. 57 (2021), no. 2, 1136–1156, doi:10.1214/20-AIHP1110, has the same numbering.
- **In scope:** the 16 numbered results: Theorems 1.1 and 1.2; Lemmas 3.1, 3.2, 3.3, 3.4 and 3.5,
  Corollaries 3.6 and 3.7; Theorem 4.1, Corollary 4.2, Lemma 4.3, Corollaries 4.4 and 4.5, Lemma 4.6,
  Proposition 4.7. They are proved without assuming any result cited by the paper: what the paper
  takes from other works is proved here or in the public formalization of arXiv:1605.00581 that this
  one builds on, itself self-contained.
- **Added statements:** two companion statements on the canonical measure $\mathcal N^-_0$ of
  Section 4.3, which the paper uses without stating them: its existence and uniqueness, and the law
  $n^-_0$ of its Eve cell.
- **Palomar entries:** three, A, B and C, comparing the main results only ([below](#result-correspondence)).
- **Not formalized:** the remarks (Section 3.4 has no numbered statement).
- **Lean:** toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, and the public dependencies
  pinned in `lakefile.toml` and listed under [Proofs](#proofs-and-their-relation-to-the-paper).

## Result correspondence

Each statement is a proposition `Name : Prop` in a module `GrowthFragmentationArea.Statements.*`
(`Sections13` or `Section4`), and the theorem `name : Name`, with a lowercase initial, is in
`GrowthFragmentationArea/Results.lean`. All 18 are proved. "Palomar entry" gives the entry whose
Challenge, `GrowthFragmentationAreaChallenge/X.lean`, states the result, and "—" marks a result that
is proved in the repository but compared in no entry; C1–C4 refer to the
[corrections](#corrections-to-the-paper), F1–F7 to the [conventions](#form-of-the-statements).

Every statement holds for all characteristics $c$ and reals $\omega_-,\omega_+,\alpha$ satisfying
the standing assumptions `IsStanding c ωm ωp` (F1), and for every probability space carrying the
random objects with the prescribed laws (F2). The index $\alpha$ is any real number, except in the
last four rows, where $\alpha<0$. Where $c$ appears, it is any `C` with `IsTailConstant … C`, that is
$\mathcal P_1(\mathcal A>r)/r^{-\omega_+/\omega_-}\to C$; Theorem 1.2 proves that such a $C>0$
exists, and the limit makes it unique. Where `cm` and `cp` appear, they are characteristics with
Laplace exponents $\Phi^-=\kappa(\omega_-+\cdot)$ and $\Phi^+=\kappa(\omega_++\cdot)$ on $[0,\infty)$
(`IsShiftOf`), and $\eta^\mp$ are Lévy processes with these characteristics.

| Paper | Lean | Module | Palomar entry | Statement and further hypotheses |
| --- | --- | --- | --- | --- |
| Theorem 1.1 | `theorem1_1` | `Sections13` | A | the law of $\mathcal A$ under $\mathcal P_1$ is a probability measure equal to $a(r)\,dr$, where $a$ is the derivative of its distribution function; $a=0$ on $(-\infty,0]$, $a$ is $C^\infty$ on $(0,\infty)$, and $a^{(n)}\to0$ at $0^+$ and at $\infty$ for every $n$ |
| Theorem 1.2 | `theorem1_2` | `Sections13` | A | a tail constant $c>0$ exists; for every tail constant $c$, $a(r)/r^{-1-\omega_+/\omega_-}\to c\,\omega_+/\omega_-$; $a(r)>0$ for $r>0$ |
| Lemma 3.1 | `lemma3_1` | `Sections13` | — | given a driver $\eta$ of `cm` independent of the cell drivers: the area of the system whose Eve cell is the cell process $(\Phi^-,\alpha)$ started from 1 (the law $\mathcal Q^-_1$), and every marked sum $\mathcal A^-=\sum_t\lvert\Delta e^{\eta^-}(t)\rvert^{\omega_-}\mathcal A_t$ with i.i.d. marks distributed as $\mathcal A$ and independent of $\eta^-$, have the law $r\,a(r)\,dr$; $\mathcal Q^-_1(\mathcal A>r)/r^{-\omega_\Delta/\omega_-}\to c\,\omega_+/\omega_\Delta$ |
| Lemma 3.2 | `lemma3_2` | `Sections13` | — | given marked drivers of `cm` and `cp`, for $x>0$: the law of $\mathcal A^-$ restricted to $\{t^-(x)<\infty\}$ is $\mathbb P(t^-(x)<\infty)$ times the law of $\mathcal A^+(x)+e^{x\omega_-}\mathcal A^-$, the two terms independent, where $\mathcal A^+(x)$ is the marked sum of $\eta^+$ over $[0,t^+(x))$ and $t^\pm(x)$ the first passage time of $\eta^\pm$ above $x$ (F5) |
| Lemma 3.3 | `lemma3_3` | `Sections13` | — | same setting, $1\le p<\omega_+/\omega_-$: (i) there is $K$ with $\mathbb E[\mathcal A^+(x)^p]\le Kx$ for all small $x>0$; (ii) $R^p\limsup_{x\to0^+}x^{-1}\mathbb P(\mathcal A^+(x)>R-e^{x\omega_-}\mathcal A^-\ge0)\to0$ as $R\to\infty$ |
| Lemma 3.4 | `lemma3_4` | `Sections13` | — | same setting, with $\varsigma=\sup\eta^-$, $v$ the first time it is reached and $\vec{\mathcal A}=e^{-\omega_-\varsigma}\sum_{t\ge v}\lvert\Delta e^{\eta^-}(t)\rvert^{\omega_-}\mathcal A_t$: (i) $\mathbb P(\mathcal A^->r\mid\varsigma\le x)\to\mathbb P(\vec{\mathcal A}>r)$ as $x\to0^+$, for $r>0$; (ii) for $r>0$, $x^{-1}\mathbb P(\mathcal A^+(x)>r-e^{x\omega_-}\mathcal A^-\ge0)$ has a limit $L$ as $x\to0^+$, and $r\omega_-\cdot r\,a(r)=\omega_\Delta(\mathbb P(\mathcal A^->r)-\mathbb P(\vec{\mathcal A}>r))-L$; (iii) $r^{\omega_\Delta/\omega_-}\mathbb P(\vec{\mathcal A}>r)\to0$ (C1) |
| Lemma 3.5 | `lemma3_5` | `Sections13` | — | for $x\in\ell^{\omega_-}_+\setminus\{0\}$, the law of $\mathcal A_x=\sum_ix_i^{\omega_-}\mathcal A_i$ ($\mathcal A_i$ i.i.d. copies of $\mathcal A$) equals $a(x,r)\,dr$; $a(x,\cdot)=0$ on $(-\infty,0]$, is continuous on $(0,\infty)$ and tends to $0$ at $0^+$ and at $\infty$; for every $\varepsilon>0$ there is $\delta>0$ with $\sup_{r>0}\lvert a(y,r)-a(x,r)\rvert<\varepsilon$ whenever $y\in\ell^{\omega_-}_+\setminus\{0\}$ and $\sum_i\lvert x_i^{\omega_-}-y_i^{\omega_-}\rvert<\delta$ |
| Corollary 3.6 | `corollary3_6` | `Sections13` | — | for $x\in\ell^{\omega_-}_+\setminus\{0\}$ with finitely many positive terms, $r^{1+\omega_+/\omega_-}a(x,r)\to c\,(\omega_+/\omega_-)\sum_jx_j^{\omega_+}$ |
| Corollary 3.7 | `corollary3_7` | `Sections13` | — | for every $x\in\ell^{\omega_-}_+\setminus\{0\}$, $\liminf_{r\to\infty}r^{1+\omega_+/\omega_-}a(x,r)\ge c\,(\omega_+/\omega_-)\sum_jx_j^{\omega_+}$ |
| Theorem 4.1 | `theorem4_1` | `Section4` | B | for $r>0$, $a(\mathcal B(n),r)$ is adapted to the generation filtration $\mathcal G(n)$, integrable, a martingale, with mean $a(r)$; and $a(r)>0$ |
| Corollary 4.2 | `corollary4_2` | `Section4` | B | a family $K$ with `IsAreaConditioning` (F3) exists; for every such $K$, $r\mapsto K_r(B)$ is measurable on $(0,\infty)$, and $\mathcal E_1[G(\mathcal X)f(\mathcal A)]=\int_0^\infty K_r(G)f(r)a(r)\,dr$ for all measurable $f:\mathbb R\to[0,\infty]$ and $G\ge0$ |
| Lemma 4.3 | `lemma4_3` | `Section4` | — | for every $K$ as above, $x,r>0$ and $B\in\mathcal G(n)$: $\mathcal P_x(B\mid\mathcal A=r)=x^{\omega_-}a(rx^{-\omega_-})^{-1}\mathcal E_x[a(\mathcal B(n),r)\mathbf 1_B]$, where $\mathcal P_x(\cdot\mid\mathcal A=r)$ is the image of $K_{rx^{-\omega_-}}$ by $\mathcal X\mapsto\mathcal X^{(x)}$ |
| Corollary 4.4 | `corollary4_4` | `Section4` | — | for every $K$ as above and measurable $G\ge0$: $\mathcal E_1[G(\mathcal X^{(\mathcal A^{-1/\omega_-})})]=\omega_-\int_0^\infty a(x^{-\omega_-})\,\mathcal E_x[G\mid\mathcal A=1]\,x^{-1-\omega_-}\,dx$ |
| Corollary 4.5 | `corollary4_5` | `Section4` | B | for every $K$ as above and $n\ge0$, with $\mathcal M^+(n)=\sum_{\lvert u\rvert=n+1}\mathcal X_u(0)^{\omega_+}$ and $L_r=a(\mathcal B(n),r)/a(r)$: $L_r-\mathcal M^+(n)$ is integrable for $r>0$ and $\mathcal E_1\lvert L_r-\mathcal M^+(n)\rvert\to0$; $\sup_{B\in\mathcal G(n)}\lvert K_r(B)-\mathcal E_1[\mathcal M^+(n)\mathbf 1_B]\rvert\to0$; $K_r(G)\to\mathcal E_1[G\,\mathcal M^+(n)]$ for bounded $\mathcal G(n)$-measurable $G$; $\liminf_rK_r(G)\ge\mathcal E_1[G\,\mathcal M^+(n)]$ for $\mathcal G(n)$-measurable $G\ge0$ (C2) |
| — | `existsCanonicalMeasure` | `Section4` | C | for $\alpha<0$: a measure satisfying `IsCanonicalMeasure` (F6) exists, and it is unique |
| — | `canonicalEveMarginal` | `Section4` | — | for $\alpha<0$, every canonical measure $N$, every entrance law $Q^+_0$ from 0 of the cell process $(\Phi^+,\alpha)$, $t>0$ and $B$ in the natural filtration at $t$: $N(\mathcal X_\varnothing\in B,\ \zeta_\varnothing>t)=Q^+_0[X(t)^{-\omega_\Delta}\mathbf 1_B]$, the paper's definition of $n^-_0$ |
| Lemma 4.6 | `lemma4_6` | `Section4` | — | for $\alpha<0$, every canonical measure $N$ and tail constant $c$: $N(\mathcal A>r)=c\,(\omega_+/\omega_\Delta)\,r^{-\omega_\Delta/\omega_-}$ for $r>0$, with $\mathcal A\in[0,\infty]$ (C3) |
| Proposition 4.7 | `proposition4_7` | `Section4` | C | for $\alpha<0$, $N$ and $c$ as above, with $N(\cdot\mid\mathcal A=r)$ the image of $(c\,\omega_+/\omega_\Delta)^{-1}N(\cdot\,;\mathcal A>1)$ by $\mathcal X\mapsto\mathcal X^{((r/\mathcal A)^{1/\omega_-})}$: $N(\mathcal A=0)=N(\mathcal A=\infty)=0$; $N(\cdot\mid\mathcal A=r)$ is a probability measure carried by $\{\mathcal A=r\}$, measurable in $r$; $N(B)=c\,(\omega_+/\omega_-)\int_0^\infty N(B\mid\mathcal A=r)\,r^{-1-\omega_\Delta/\omega_-}\,dr$ for measurable $B$ (C4) |

The Palomar entries register the main results only, listed in `comparator/A.json` to
`comparator/C.json`: entry A compares `theorem1_1` and `theorem1_2` (law of the intrinsic area); B
compares `theorem4_1`, `corollary4_2` and `corollary4_5` (conditioning on the area); C compares
`existsCanonicalMeasure` and `proposition4_7` (canonical measure). `existsCanonicalMeasure` is kept
so that Proposition 4.7 is not about a possibly non-existent measure. The other statements, Lemmas
3.1 to 3.5, 4.3 and 4.6, Corollaries 3.6, 3.7 and 4.4 and `canonicalEveMarginal`, are proved in the
repository, and the build and the axiom check of the CI cover them.

## Corrections to the paper

Where a printed statement is false or does not hold as printed, the Lean statement uses a corrected
form, and the corrected statement is proved in Lean. Four statements are corrected. The evidence
for each failure is stated; it is not itself proved in Lean. Corrections C2 and C4 concern
statements compared in Palomar entries B and C; C1 and C3 concern Lemmas 3.4 and 4.6, which are
proved in the repository and compared in no entry. The corrected tail of Lemma 4.6 is the constant
of the normalisation in Proposition 4.7 (compared).

1. **(C1) Lemma 3.4.** Printed: $\vec{\mathcal A}$ is built from the jumps of the post-supremum
   process $\vec\eta$ at times $t>0$, and (ii) is written with a $\limsup$. Lean: the jumps at times
   $t\ge0$, with $\vec\eta(0-)=0$, so that the jump at the time $v$ of the supremum counts when there
   is one; and the limit in (ii) is asserted to exist. Why: the paper's own decomposition, one
   paragraph earlier, indexes by $t\ge0$ with this convention, and the proof of (i) needs that jump,
   which occurs when $\eta^-$ has bounded variation and leaves its supremum by a jump. The existence
   of the limit in (ii) follows from the identity. In arXiv v1 the proof of (i) also writes $e^x$
   where $e^{x\omega_-}$ is meant, a typo with no effect on the statement.
2. **(C2) Corollary 4.5.** Printed: $\lim_{r\to\infty}\mathcal E_1(G\mid\mathcal A=r)=
   \mathcal E_1(G\,\mathcal M^+(n))$ for every $\mathcal G(n)$-measurable $G\ge0$. The paper's proof
   gives the $L^1$ convergence of $a(\mathcal B(n),r)/a(r)$ to $\mathcal M^+(n)$, hence the limit for
   bounded $G$ only, so the printed statement is not implied by the proof. It fails for some
   unbounded $G$: an independent check by hand confirmed a counterexample, which is not formalized.
   Lean proves the four conclusions of the table: the $L^1$ convergence, the uniform convergence over
   events of $\mathcal G(n)$, the limit for bounded $G$, and $\liminf\ge$ for every $G\ge0$. The
   uniform quantity $\sup_{B\in\mathcal G(n)}\lvert K_r(B)-\mathcal E_1[\mathcal M^+(n)\mathbf
   1_B]\rvert$ is not literally the total variation distance between the restrictions to
   $\mathcal G(n)$: it is at most that distance and at least half of it, so the two convergences are
   equivalent.
3. **(C3) Lemma 4.6.** Printed: $\mathcal N^-_0(\mathcal A>r)=c\,r^{-\omega_\Delta/\omega_-}$. Lean:
   $c\,(\omega_+/\omega_\Delta)\,r^{-\omega_\Delta/\omega_-}$. Why: the proof ends with Lemma 3.1 and
   scaling, and Lemma 3.1 gives $\mathcal Q^-_1(\mathcal A>R)\sim c\,(\omega_+/\omega_\Delta)
   R^{-\omega_\Delta/\omega_-}$; the factor $\omega_+/\omega_\Delta$ is lost at the last step.
4. **(C4) Proposition 4.7.** Printed: $\mathcal N^-_0=c\,(\omega_\Delta/\omega_-)\int_0^\infty
   \mathcal N^-_0(\cdot\mid\mathcal A=r)\,r^{-1+\omega_\Delta/\omega_-}\,dr$, with
   $\mathcal N^-_0(\cdot\mid\mathcal A>1)=c^{-1}\mathcal N^-_0(\cdot\,;\mathcal A>1)$. Lean: the
   exponent is $-1-\omega_\Delta/\omega_-$ (with $+$, $\int_R^\infty$ diverges while
   $\mathcal N^-_0(\mathcal A>R)<\infty$), and, with the corrected Lemma 4.6, the constant is
   $c\,\omega_+/\omega_-$ and the normalisation $(c\,\omega_+/\omega_\Delta)^{-1}$. The printed
   constant and normalisation are those of the printed Lemma 4.6; the sign of the exponent is a
   separate error. Lean adds $\mathcal N^-_0(\mathcal A\in\{0,\infty\})=0$ and the measurability in
   $r$.

## Form of the statements

These are conventions fixed by the formalization, not corrections.

- **(F1) Standing assumptions.** `IsStanding c ωm ωp`, the assumptions of the paper's Section 2:
  the characteristics $(\sigma^2,d,\Lambda)$ of the driving Lévy process (those of the formalization
  of arXiv:1605.00581, with $\Lambda\{0\}=0$, $\int(1\wedge y^2)\Lambda(dy)<\infty$ and a positive
  exponential moment on $y>1$) have no killing, $\Lambda((0,\infty))=0$ and
  $\Lambda((-\infty,0))=\infty$; $0<\omega_-<\omega_+$, $\kappa(\omega_-)=\kappa(\omega_+)=0$, $\kappa$
  has a finite right derivative at $\omega_-$, and $\kappa(\omega_++\varepsilon)<\infty$ for some
  $\varepsilon>0$. $\Psi$ is written in the cut-off convention of arXiv:1605.00581, which for
  $\Lambda$ carried by $(-\infty,0)$ is the paper's formula (5). The non-lattice property, the
  shifted characteristics and the other consequences the paper draws from these assumptions are
  proved (`Nodes/N1Bridges.lean`), not assumed.
- **(F2) Non-vacuity.** `IsStanding` is a hypothesis of the paper and is not shown satisfiable in
  Lean: that it is not vacuous rests on the paper's examples. Given it, the other objects the
  statements quantify over are shown to exist: cell drivings for all characteristics
  (`existsCellDriving`, in the formalization of arXiv:1605.00581), the shifted characteristics `cm`
  and `cp` (`IsStanding.exists_shift_lower`, `IsStanding.exists_shift_upper`), marked drivers
  (`N10.exists_isAreaMarked`), the conditioning families (Corollary 4.2) and the canonical measure
  (`existsCanonicalMeasure`).
- **(F3) Laws.** Each statement quantifies over every probability space carrying drivers with the
  prescribed laws (`IsDriver`, `IsCellDriving`, the marked drivers `IsAreaMarked`, the entrance law
  `IsEntranceLaw`), with the independence the paper assumes, so it holds for every realization. Cell
  systems are mapped to `CellSys`, the product of càdlàg path spaces with the evaluation σ-fields,
  where the jumps and the scaling $\mathcal X\mapsto\mathcal X^{(b)}$ are measurable.
- **(F4) Genealogy.** Where the paper ranks the jumps of a cell by "some deterministic procedure",
  the cells and generations are those of arXiv:1605.00581: the jumps are ranked by decreasing size
  and, for equal sizes, by decreasing time (a non-decreasing enumeration is impossible when jump sizes
  accumulate at 0), and the Ulam tree is `List ℕ`, the daughter `j :: u`, $j=0,1,\dots$, being the
  paper's $u(j+1)$, born at the jump of rank $j$. The marked sums rank the jumps inside their own time
  window.
- **(F5) Densities, conditioning and conditional laws.** $a$ and $a(x,\cdot)$ are the derivatives of
  the distribution functions of $\mathcal A$ and $\mathcal A_x$ (`distDensity`); Theorem 1.1 and
  Lemma 3.5 prove that they are densities. Theorem 1.1 also asserts that the law of $\mathcal A$ is a
  probability measure, and states the regularity as smoothness on $(0,\infty)$ with every derivative
  tending to $0$ at $0^+$ and at $\infty$, slightly more than the paper writes. Lemma 3.5 does not
  assert that the law of $\mathcal A_x$ is a probability measure: it is the image of a probability
  measure by a measurable map, so it has mass 1. `IsAreaConditioning K` says that each $K_r$, $r>0$,
  is a probability measure on cell systems with $K_r(B)=a(r)^{-1}\mathcal E_1[a(\mathcal
  B(n),r)\mathbf 1_B]$ for $B\in\mathcal G(n)$, the paper's display (29). Corollary 4.2 takes
  $f:\mathbb R\to[0,\infty]$ evaluated at the area, slightly more general than the paper's
  $f:(0,\infty)\to\mathbb R_+$, and adds the measurability in $r$. In Lemma 3.2 the conditional law
  given $t^-(x)<\infty$ is stated unnormalised, as $\mathbb P(t^-(x)<\infty)$ times that law, which
  is equivalent since that probability is positive; in Lemma 3.4(i) the conditional probability is a
  ratio of probabilities.
- **(F6) Canonical measure.** `IsCanonicalMeasure` characterizes $\mathcal N^-_0$ as the paper
  constructs it: a σ-finite measure on cell systems under which the Eve cell has a positive
  lifetime, and which on $\{\zeta_\varnothing>t\}$, for every $t>0$, is the law of the system whose
  Eve cell follows $Q^+_0$ weighted by $X(t)^{-\omega_\Delta}$ up to $t$, then the cell process
  $(\Phi^-,\alpha)$ from $X(t)$, the other cells following the ordinary dynamics. The paper states
  neither the existence nor the uniqueness of $\mathcal N^-_0$; `existsCanonicalMeasure` asserts
  both, and `canonicalEveMarginal` exports the paper's definition of $n^-_0$. The constant of Lemma
  4.6 and Proposition 4.7 is the tail constant of `IsTailConstant`, whose existence and positivity
  are proved (Theorem 1.2).
- **(F7) Values by default.** `distDensity` is $0$ where the distribution function is not
  differentiable; `area` and `sysArea` are $0$ when the area is infinite; `weightedSum`, and the
  marked sums of Lemmas 3.1 to 3.4 (computed in $[0,\infty]$, then converted to real numbers), are
  $0$ when the sum is infinite. These cases occur only on null sets or at isolated points, by the
  results themselves. Lemma 4.6 uses the area in $[0,\infty]$ (`sysAreaE`), while Proposition 4.7
  rescales with the real-valued `sysArea`; this is harmless, since $N(\mathcal A=\infty)=0$ is part
  of Proposition 4.7.

## Proofs and their relation to the paper

The proofs follow the paper, with the repairs that the corrections need, and prove the results it
cites. The following points are substantive.

- **From arXiv:1605.00581.** The tail $\mathcal P_1(\mathcal A>r)\sim c\,r^{-\omega_+/\omega_-}$
  (its Lemma 2.3), $\mathcal E_1(\mathcal A)=1$, the smoothing transform of $\mathcal A$, the spinal
  decomposition under the area-tilted law (its Proposition 4.6 and Theorem 4.7) and the entrance law
  $Q^+_0$ come from the formalization of that paper, a dependency of this one.
- **Theorem 1.1.** The decay of the characteristic function of $\mathcal A$ faster than every power,
  which the paper takes from Liu's work on smoothing transforms, is proved by a self-contained route:
  a uniform gap below one from a two-factor smoothing inequality, then a bootstrap using the negative
  moments of the largest jump. Fourier inversion gives the smooth density.
- **Theorem 1.2.** The positivity of $a$ on $(0,\infty)$, for which the paper cites Biggins and
  Grey, is proved from the smoothing transform, which gives $\mathcal P_1(\mathcal A<b)>0$ for every
  $b>0$, and the asymptotics. The proof of Theorem 1.2 does not use the tail clause of Lemma 3.1,
  which is derived from it.
- **Section 3.** The first-passage identities of spectrally negative Lévy processes, the strong
  Markov property at passage times and the Esscher transform between $\eta^-$ and $\eta^+$ are proved
  (`Nodes/N4Passage.lean`). Lemma 3.3 bounds the moments of the stopped sums by a compensation
  argument instead of the Burkholder–Davis–Gundy inequality. Lemma 3.4 is proved by restarting at the
  last level of a height grid below the supremum, instead of Bertoin's path decomposition at the
  supremum. Corollary 3.6 proves the convolution estimate it cites from Luxemburg.
- **Section 4.** Corollary 4.2 builds the conditional laws by Kolmogorov's extension, proved from
  the Ionescu-Tulcea theorem, and the disintegration by a monotone class argument. Corollary 4.5
  uses Scheffé's lemma. The canonical measure is constructed by gluing the splice measures of the
  successive times; Proposition 4.7 uses the self-similarity of the canonical measure.

Dependencies, all public and pinned in `lakefile.toml` and `lake-manifest.json`:
- `growth-fragmentation-martingales`, the formalization of arXiv:1605.00581 (commit `24a558e`),
  gives the cell systems, the genealogical martingales, the intrinsic area and the results cited
  above;
- through it, `random-trees-lean` (package `bgw`, `v1.1.0`), `planar-maps-growth-fragmentations`,
  `self-similar-markov-chains`, `percolation-looptrees` and `random-stable-looptrees`.

None of them is imported by the Challenges.

## Statement review

All dates are 2026.

- **Route and decisions, 21 December.** GPT-6.3 Astra studied the paper, its proof routes and the
  Palomar split, and reported suspected errors; a Claude Opus audit checked each one. Astra then
  proposed decisions on the corrected readings, the encodings, the three Palomar entries and the
  order of work, and later the characterization of the canonical measure with the companion
  `canonicalEveMarginal`.
- **Audits and read-backs.** Claude Sonnet auditors checked the fidelity of each section's
  statements to the paper, and GPT-6.2 Sol that of the main results. Their findings led to fixes:
  the marked sums rank the jumps within their window; the conditioning families of Corollary 4.2
  and Proposition 4.7 are measurable in $r$; Lemma 4.6 uses the area in $[0,\infty]$ and
  Proposition 4.7 adds $\mathcal N^-_0(\mathcal A=\infty)=0$; Theorem 1.1 asserts that the law of
  $\mathcal A$ is a probability measure; the link from the canonical measure to $n^-_0$ is exported.
  A second Sonnet audit passed every changed statement. Agents that had not seen the paper read back
  the main statements from their Lean forms.
- **Blind reviews.** GPT-6.3 Astra and Gemini Carbon High reviewed the 18 statements blind and
  separately against the paper. Both approved all 18 and confirmed the four corrections.
- **Freeze and order relative to proof work.** The 18 approved statements, with every definition,
  statement file, Challenge and Comparator configuration, were frozen on 21 December before proof
  work began. Later freeze records added only the helper import of `Results.lean`, the proofs and the
  public pin of the dependency; every frozen statement and definition is unchanged. Afterwards the
  Challenges and Comparator configurations were reduced to the main results, removing declarations
  only; the declarations they keep are unchanged.
- **Ratification.** At Igor Kortchemski's request, GPT-6.3 Astra reviewed and ratified the
  decisions and the provisional approvals on 21 December.
- **Seals, corrections and final review.** Claude Sonnet auditors re-audited the proofs of the main
  results as they were completed. An independent Claude Sonnet audit against the published version
  confirmed the four corrections. A final fidelity review of each entry, then larger, passed on 22 December.

The kernel checked every proof. No human line-by-line review of the proofs is claimed.

## Verification

The [Challenges](#result-correspondence) restate the compared results, and every definition they
use, importing only Mathlib. Their `sorry`s are deliberate, since a Challenge only states. The
Palomar entries compare the main results only: A, `theorem1_1` and `theorem1_2`; B, `theorem4_1`,
`corollary4_2` and `corollary4_5`; C, `existsCanonicalMeasure` and `proposition4_7`.

The checks below were run on 22 December 2026 on the first public commit, `6202456`, when the
entries compared more declarations (A 9, B 5, C 4, including the results now marked "—"). The entries were reduced afterwards, so the checks that concern an entry
are to be run on the current commit; they are listed as such.

- **Statements frozen:** on the sources of the first public commit, the frozen files (definitions,
  statements, `Results.lean`, Challenges and Comparator configurations) were checked byte for byte
  against the last freeze record. The reduction of the Challenges and Comparator configurations came
  after, and removed declarations only.
- **Axioms:** on the same sources, each of the 18 theorems uses only `propext`, `Classical.choice`
  and `Quot.sound`. The 18 theorems stay in the library, so the CI checks them on every commit.
- **Local Comparator:** `scripts/local_compare.py`, run for each configuration, also replays the
  Solution in `leanchecker` and NanoDa. On the sources of the first public commit, for the earlier
  entries, statements and reachable constants matched, only permitted axioms were used, and both
  kernel replays accepted the Solution. To be run on the current commit for the reduced entries.
- **CI:** the build and axiom workflow passed on commit `6202456`. To be run on the current commit.
- **Official preflight:** Palomar's full mechanical preflight (`.github/workflows/palomar.yml`,
  pipeline `d066dab`, mode `full`, profile `palomar-standard-v1`) passed on commit `6202456` for each
  of the three earlier entries ([A](https://github.com/igor-kortchemski/growth-fragmentation-area/actions/runs/50943651528), [B](https://github.com/igor-kortchemski/growth-fragmentation-area/actions/runs/50943664366), [C](https://github.com/igor-kortchemski/growth-fragmentation-area/actions/runs/50943676452)): no errors, Comparator match with only the permitted
  axioms, con-ron and NanoDa accept. It is the submitter's check, distinct from Palomar's own
  verification of a submitted commit. To be run on this commit for the reduced entries.
