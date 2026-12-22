/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.EReal.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# Growth-fragmentations and the area of Bertoin, Curien and Kortchemski: conditioning on the area

Theorem 4.1, Corollaries 4.2 and 4.4, Lemma 4.3 and Corollary 4.5 (arXiv:1908.07830), restated
with Mathlib only. Corrections relative to the printed paper: Corollary 4.5 is stated with four
clauses (the `L¹` convergence of the likelihood ratios, convergence in total variation on `𝒢(n)`,
convergence for bounded `G`, and the lower bound for `G ≥ 0`) instead of the printed limit for every
`𝒢(n)`-measurable `G ≥ 0`, which fails for some unbounded `G`. In Corollary 4.2 the family
`𝒫₁(· | 𝒜 = r)` (the Daniell–Kolmogorov extension of `E:Doob`) is encoded by the predicate
`IsAreaConditioning`, and the measurability of `r ↦ 𝒫₁(B | 𝒜 = r)` is added.
Encodings: `IsStanding` packages the standing assumptions of Section 2; densities are derivatives of
distribution functions (`distDensity`, `0` where not differentiable); intrinsic areas are real numbers
(`0` if infinite) unless stated in `[0, ∞]`; cell systems live in `CellSys = Ulam → CPath` (càdlàg paths
with the evaluation σ-field).
Departures from the paper are those of the statements: the cut-off convention for `Ψ`
(`GrowthFragmentationMartingales.Characteristics.Psi`), the Ulam tree `List ℕ` whose daughter `j :: u` is
born at the negative jump of rank `j = 0, 1, …`, and the jumps ranked by decreasing size and, for equal
sizes, by decreasing time. The definitions of the namespace `GrowthFragmentationMartingales` (from
arXiv:1605.00581, Bertoin–Budd–Curien–Kortchemski) are restated here. Each `sorry` stands for a proof to be given in the Solution.
-/

@[expose] public section

set_option autoImplicit false

/-! Lean names the proof of `Nat.AtLeastTwo` behind a numeral `2, 3, …` as `X._proof_1`. The
theorems below state these proofs under the names that the Solution elaboration assigns, so that
this file and its Solution elaborate every statement identically. They change no statement; the
linter option below only silences the warning on their names. -/
set_option linter.auxLemma false

namespace GrowthFragmentationMartingales

/-! ## Characteristics, `Ψ` and `κ` -/

section DefsCharacteristics

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

-- Only a spelling: the Solution's instance `NormedSpace ℝ ℝ` of the integral in `Psi`.
attribute [local instance high] NormedField.toNormedSpace

theorem Characteristics.Psi._proof_1 : Nat.AtLeastTwo (1 + 1) :=
  @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)

attribute [local instance high] Characteristics.Psi._proof_1

/-- The characteristics `(σ², b, Λ, k)` of a possibly killed real Lévy process: a Gaussian
coefficient `σ² ≥ 0`, a drift `b`, a Lévy measure `Λ` with no atom at `0`,
`∫ (1 ∧ y²) Λ(dy) < ∞` and `∫_{y > 1} e^{r y} Λ(dy) < ∞` for some `r > 0`, and a killing rate
`k ≥ 0`. -/
structure Characteristics where
  /-- The Gaussian coefficient `σ²`. -/
  sigmaSq : ℝ≥0
  /-- The drift `b`, in the cut-off convention. -/
  drift : ℝ
  /-- The Lévy measure `Λ`. -/
  levy : Measure ℝ
  /-- The killing rate `k`. -/
  killing : ℝ≥0
  levy_zero : levy {0} = 0
  lintegral_min_sq_lt_top : ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂levy < ∞
  exists_exp_moment : ∃ r > (0 : ℝ), ∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y)) ∂levy < ∞

namespace Characteristics

variable (c : Characteristics)

/-- `Ψ(q) = -k + σ² q² / 2 + b q + ∫ (e^{q y} - 1 + q (1 - e^y) 𝟙_{y ≤ 1}) Λ(dy)`, in `(-∞, ∞]`
for `q ≥ 0`. -/
noncomputable def Psi (q : ℝ) : EReal :=
  ((-(c.killing : ℝ) + c.sigmaSq * q ^ 2 / 2 + c.drift * q +
      ∫ y in Iic 1, (Real.exp (q * y) - 1 + q * (1 - Real.exp y)) ∂c.levy : ℝ) : EReal) +
    ((∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (q * y) - 1) ∂c.levy : ℝ≥0∞) : EReal)

/-- The cumulant function `κ(q) = Ψ(q) + ∫_{(-∞, 0)} (1 - e^y)^q Λ(dy)`, in `(-∞, ∞]` for
`q ≥ 0`. -/
noncomputable def kappa (q : ℝ) : EReal :=
  c.Psi q + ((∫⁻ y in Iio 0, ENNReal.ofReal ((1 - Real.exp y) ^ q) ∂c.levy : ℝ≥0∞) : EReal)

/-- `κ` as a real function, meaningful where `κ` is finite. -/
noncomputable def kappaReal (q : ℝ) : ℝ := (c.kappa q).toReal

end Characteristics

end DefsCharacteristics

/-! ## Drivers and cell systems -/

section DefsCellSystem

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-- A path: a real function of time `t ≥ 0`. -/
abbrev Path : Type := ℝ≥0 → ℝ

/-- `(ξ, ζ)` is a driver with characteristics `c` under `μ`: `ξ` is a càdlàg Lévy process started
from `0` with `E[e^{q (ξ(t) - ξ(s))}] = e^{(t - s)(Ψ(q) + k)}` for `s ≤ t` and every `q ≥ 0` with
`Ψ(q) < ∞` (these identities determine the law of `ξ`), and `ζ` is independent of `ξ`, with
`P(ζ > t) = e^{-k t}`. -/
structure IsDriver (c : Characteristics) {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → Path)
    (ζ : Ω → ℝ≥0∞) (μ : Measure Ω) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  measurable : ∀ t, Measurable fun ω => ξ ω t
  measurable_lifetime : Measurable ζ
  cadlag : ∀ ω, IsCadlag (ξ ω)
  zero : ∀ ω, ξ ω 0 = 0
  indep : HasIndepIncrements (fun t ω => ξ ω t) μ
  laplace : ∀ s t : ℝ≥0, s ≤ t → ∀ q : ℝ, 0 ≤ q → c.Psi q ≠ ⊤ →
    mgf (fun ω => ξ ω t - ξ ω s) μ q = Real.exp (((t : ℝ) - s) * ((c.Psi q).toReal + c.killing))
  indepFun_lifetime : IndepFun ζ ξ μ
  lifetime_gt : ∀ t : ℝ≥0, μ {ω | (t : ℝ≥0∞) < ζ ω} = ENNReal.ofReal (Real.exp (-(c.killing * t)))

/-- `∫_0^{r ∧ ζ} e^{-α y(s)} ds`. -/
noncomputable def lampertiClock (α : ℝ) (y : Path) (ζ : ℝ≥0∞) (r : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 (r : ℝ), (Ioi 0 ∩ {s : ℝ | (s.toNNReal : ℝ≥0∞) < ζ}).indicator
    (fun s => ENNReal.ofReal (Real.exp (-α * y s.toNNReal))) s

/-- `∫_0^ζ e^{-α y(s)} ds`. -/
noncomputable def lampertiTotal (α : ℝ) (y : Path) (ζ : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in Ioi (0 : ℝ), {s : ℝ | (s.toNNReal : ℝ≥0∞) < ζ}.indicator
    (fun s => ENNReal.ofReal (Real.exp (-α * y s.toNNReal))) s

/-- The cell process of index `α` started from `x`, driven by `(y, ζ)`:
`x exp y(τ(t x^α))` for `t x^α < ∫_0^ζ e^{-α y(s)} ds`, with
`τ(s) = inf {r ≥ 0 : ∫_0^{r ∧ ζ} e^{-α y} > s}`, and `0` (the cemetery) afterwards. It is `0` at all
times if `x ≤ 0`. -/
noncomputable def cellProcess (α : ℝ) (x : ℝ) (y : Path) (ζ : ℝ≥0∞) (t : ℝ≥0) : ℝ :=
  open Classical in
  if 0 < x ∧ ENNReal.ofReal (t * x ^ α) < lampertiTotal α y ζ then
    x * Real.exp (y (sInf {r | ENNReal.ofReal (t * x ^ α) < lampertiClock α y ζ r}))
  else 0

/-- `|Δ₋ f(s)|`: the size `f(s-) - f(s)` of a negative jump of `f` at `s` at which `f` is still
alive (`f(s) > 0`), and `0` otherwise. A jump to the cemetery `0` is not counted. -/
noncomputable def negJump (f : Path) (s : ℝ≥0) : ℝ :=
  open Classical in
  if 0 < f s ∧ f s < Function.leftLim f s then Function.leftLim f s - f s else 0

/-- `t` is the time of the negative jump of rank `j = 0, 1, 2, …` of `f`: negative jumps are
ranked by decreasing size and, for equal sizes, by decreasing time, and exactly `j` of them come
before it. -/
def IsRankedNegJump (f : Path) (j : ℕ) (t : ℝ≥0) : Prop :=
  0 < negJump f t ∧
    {s | negJump f t < negJump f s ∨ (negJump f s = negJump f t ∧ t < s)}.encard = j

/-- The time `β_{j+1}` of the negative jump of rank `j` of `f`; `∞` if there is none. -/
noncomputable def negJumpTime (f : Path) (j : ℕ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : IsRankedNegJump f j t), (t : ℝ≥0∞)

/-- The size `x_{j+1}` of the negative jump of rank `j` of `f`; `0` (standing for `∂`) if there
is none. -/
noncomputable def negJumpSize (f : Path) (j : ℕ) : ℝ :=
  open Classical in
  if ∃ t, IsRankedNegJump f j t then negJump f (negJumpTime f j).toNNReal else 0

/-- The Ulam tree; `j :: u` is the daughter `u(j+1)` of `u` in the paper's notation. -/
abbrev Ulam : Type := List ℕ

/-- The cell `𝒳_u` as a function of its age, in the cell system of index `α` started from `x`
and driven by the drivers `(y u, ζ u)`, `u ∈ 𝕌`. -/
noncomputable def cell (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) : Ulam → Path
  | [] => cellProcess α x (y []) (ζ [])
  | j :: u => cellProcess α (negJumpSize (cell α x y ζ u) j) (y (j :: u)) (ζ (j :: u))

/-- `(ξ u, ζ u)`, `u ∈ 𝕌`, are independent drivers with characteristics `c`. The cells
`cell α x (ξ ω) (ζ ω)` then have the law `𝒫_x` of the cell system with characteristics
`(c, α)` started from `x`. -/
structure IsCellDriving (c : Characteristics) {Ω : Type*} [MeasurableSpace Ω]
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (μ : Measure Ω) : Prop where
  isDriver : ∀ u, IsDriver c (fun ω => ξ ω u) (fun ω => ζ ω u) μ
  indep : iIndepFun (fun u ω => (ξ ω u, ζ ω u)) μ

/-- `∑_{|u| = n} 𝒳_u(0)^q`, in `[0, ∞]`; cells at `∂` do not count. -/
noncomputable def genSum (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (q : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' u : {u : Ulam // u.length = n},
    (if 0 < cell α x y ζ u 0 then ENNReal.ofReal (cell α x y ζ u 0 ^ q) else 0)

/-- The genealogical martingale `𝓜(n) = ∑_{|u| = n+1} 𝒳_u(0)^ω`, for a root `ω` of `κ`
(`𝓜⁺` for `ω = ω₊`, `𝓜⁻` for `ω = ω₋`). -/
noncomputable def genMartingale (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (ω : ℝ) (n : ℕ) :
    ℝ≥0∞ :=
  genSum α x y ζ ω (n + 1)

/-- `𝒢_n = σ(𝒳_u : |u| ≤ n)`, the sigma-field generated by the cells of generation at most `n`,
in the cell system driven by `(ξ, ζ)`. -/
@[instance_reducible]
noncomputable def genFiltration {Ω : Type*} [MeasurableSpace Ω] (α x : ℝ) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ (u : Ulam) (_ : u.length ≤ n), ⨆ t : ℝ≥0,
    MeasurableSpace.comap (fun ω => cell α x (ξ ω) (ζ ω) u t) inferInstance

end DefsCellSystem

section DefsPopulation

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

variable (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞)

/-- The terminal value `𝓜(∞) = lim 𝓜(n)` of a genealogical martingale, defined as a `liminf`
(the limit exists almost surely for the martingales of the paper). -/
noncomputable def genLimit (ω : ℝ) : ℝ≥0∞ :=
  liminf (fun n => genMartingale α x y ζ ω n) atTop

end DefsPopulation

end GrowthFragmentationMartingales

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-- The standing assumptions of Section 2 on the characteristics `(σ², d, Λ)` (the drift `d` is the field `drift`) of the Lévy process
`ξ` driving the cells (Lamperti), and on the roots `ω₋ < ω₊` of the cumulant `κ`:
* there is no killing, the Lévy measure `Λ` lives on `(-∞, 0)` and has infinite total mass;
* Cramér's condition `E:Cramer`: `0 < ω₋ < ω₊`, `κ(ω₋) = κ(ω₊) = 0` and `κ'(ω₋) > -∞` (a finite
  right derivative of `κ` at `ω₋`);
* `κ(ω₊ + ε) < ∞` for some `ε > 0`.

With `Λ` on `(-∞, 0)`, the cut-off convention of `Characteristics.Psi` is exactly `eqpsi`. -/
structure IsStanding (c : Characteristics) (ωm ωp : ℝ) : Prop where
  killing_eq : c.killing = 0
  levy_Ioi : c.levy (Ioi 0) = 0
  levy_Iio : c.levy (Iio 0) = ∞
  pos : 0 < ωm
  lt : ωm < ωp
  kappa_lower : c.kappa ωm = 0
  kappa_upper : c.kappa ωp = 0
  rightDeriv : ∃ d : ℝ, HasDerivWithinAt c.kappaReal d (Ici ωm) ωm
  finite_beyond : ∃ ε : ℝ, 0 < ε ∧ c.kappa (ωp + ε) ≠ ⊤

/-- The intrinsic area `𝒜 = lim_n 𝓜⁻(n)` (`E:defA`) of the cell system of index `α` started from
`x` and driven by `(y, ζ)`, as a real number (`0` if the limit is infinite). -/
noncomputable def area (α x ωm : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) : ℝ :=
  (genLimit α x y ζ ωm).toReal

/-- The derivative `r ↦ (d/dr) ν((-∞, r])` of the distribution function of a measure `ν` on `ℝ`
(`0` where it is not differentiable). -/
noncomputable def distDensity (ν : Measure ℝ) (r : ℝ) : ℝ :=
  deriv (fun s => (ν (Iic s)).toReal) r

/-- `∑_i x_i^{ω₋} z_i`, computed in `[0, ∞]` and returned as a real number. -/
noncomputable def weightedSum {ι : Type*} (m : ℝ) (x z : ι → ℝ) : ℝ :=
  (∑' i, ENNReal.ofReal (x i ^ m) * ENNReal.ofReal (z i)).toReal

/-- The law of `𝒜_x = ∑_i x_i^{ω₋} 𝒜_i`, where the `𝒜_i = A(w_i)` are i.i.d. copies of the random
variable `A` under `μ` (the coordinates `w_i` are independent with law `μ`). -/
noncomputable def weightedLaw {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ)
    (m : ℝ) (x : ι → ℝ) : Measure ℝ :=
  (Measure.infinitePi fun _ : ι => μ).map fun w => weightedSum m x fun i => A (w i)

/-- The law of the intrinsic area `𝒜` under `𝒫₁`, for the cell system driven by `(ξ, ζ)` under `μ`. -/
noncomputable def areaLaw (α ωm : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) : Measure ℝ :=
  μ.map fun ω => area α 1 ωm (ξ ω) (ζ ω)

/-- The density `a` of the intrinsic area under `𝒫₁` (Theorem 1.1). -/
noncomputable def areaDensity (α ωm : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) : ℝ → ℝ :=
  distDensity (areaLaw α ωm μ ξ ζ)

/-- The density `a(x, ·)` of `𝒜_x = ∑_i x_i^{ω₋} 𝒜_i`, for i.i.d. copies `𝒜_i` of the intrinsic
area under `𝒫₁` (Section 3.5; `x` is indexed by an arbitrary type `ι`). -/
noncomputable def weightedDensity (α ωm : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) {ι : Type*} (x : ι → ℝ) : ℝ → ℝ :=
  distDensity (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x)

/-- Càdlàg paths `ℝ≥0 → ℝ`, with the σ-field generated by the evaluations. -/
def CPath : Type := {f : Path // IsCadlag f}

instance CPath.instMeasurableSpace : MeasurableSpace CPath := Subtype.instMeasurableSpace

/-- The space of cell systems `(𝒳_u)_{u ∈ 𝕌}`, with the product σ-field. -/
abbrev CellSys : Type := Ulam → CPath

/-- A path as a càdlàg path (`0` if it is not càdlàg). -/
noncomputable def toCPath (f : Path) : CPath :=
  open Classical in
  if h : IsCadlag f then ⟨f, h⟩ else ⟨fun _ => 0, IsCadlag.const⟩

/-- The cell system `(𝒳_u)` of index `α` started from `x`, driven by `(y, ζ)`, as a point of
`CellSys`. -/
noncomputable def cellSys (α x : ℝ) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) : CellSys :=
  fun u => toCPath (cell α x y ζ u)

/-- `𝒢(n) = σ(𝒳_u : |u| ≤ n)` on the space of cell systems. -/
@[instance_reducible]
noncomputable def sysGen (n : ℕ) : MeasurableSpace CellSys :=
  ⨆ (u : Ulam) (_ : u.length ≤ n), MeasurableSpace.comap (fun 𝒳 : CellSys => 𝒳 u) inferInstance

/-- `ℬ(n)`: the masses at birth of the cells of generation `n + 1`, that is the sizes of the
negative jumps of the cells of generation `n`, indexed by (cell of generation `n`, rank of the
jump). -/
noncomputable def birthMasses (n : ℕ) (𝒳 : CellSys) : {u : Ulam // u.length = n} × ℕ → ℝ :=
  fun p => negJumpSize (𝒳 p.1.1).1 p.2

/-- The rescaled cell system `𝒳^{(b)}_u(s) = b 𝒳_u(b^α s)` (`E:scalecell`). -/
noncomputable def scaleSys (α b : ℝ) (𝒳 : CellSys) : CellSys :=
  fun u => toCPath fun s => b * (𝒳 u).1 ((b ^ α).toNNReal * s)

/-- `K r = 𝒫₁(· | 𝒜 = r)` for `r > 0` (`E:Doob`): `K r` is a probability measure on cell systems
and, for every `n` and every `B ∈ 𝒢(n)`,
`K r (B) = a(r)⁻¹ 𝓔₁(a(ℬ(n), r) 𝟙_B)`, where `𝒫₁` is the law of the cell system driven by
`(ξ, ζ)` under `μ`. -/
def IsAreaConditioning (α ωm : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (K : ℝ → Measure CellSys) : Prop :=
  ∀ r : ℝ, 0 < r → IsProbabilityMeasure (K r) ∧
    ∀ (n : ℕ) (B : Set CellSys), MeasurableSet[sysGen n] B →
      K r B = ENNReal.ofReal (1 / areaDensity α ωm μ ξ ζ r) *
        ∫⁻ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B,
          ENNReal.ofReal (weightedDensity α ωm μ ξ ζ
            (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) r) ∂μ

/-- `𝒫_x(· | 𝒜 = r)`: the law of `𝒳^{(x)}` under `𝒫₁(· | 𝒜 = r x^{-ω₋})`. -/
noncomputable def condLaw (α ωm : ℝ) (K : ℝ → Measure CellSys) (x r : ℝ) : Measure CellSys :=
  (K (r * x ^ (-ωm))).map (scaleSys α x)

/-- **Theorem 4.1** (`T2`). Under `𝒫₁`, for every `r > 0`, `(a(ℬ(n), r))_{n ≥ 0}` is a
`𝒢(n)`-martingale with `𝓔₁(a(ℬ(n), r)) = a(r) > 0`. -/
def Theorem4_1 : Prop :=
  ∀ (c : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ r : ℝ, 0 < r →
      let f : ℕ → Ω → ℝ := fun n ω =>
        weightedDensity α ωm μ ξ ζ (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) r
      (∀ n, StronglyMeasurable[genFiltration α 1 ξ ζ n] (f n) ∧ Integrable (f n) μ ∧
        μ[f (n + 1) | genFiltration α 1 ξ ζ n] =ᵐ[μ] f n ∧
        ∫ ω, f n ω ∂μ = areaDensity α ωm μ ξ ζ r) ∧
      0 < areaDensity α ωm μ ξ ζ r

/-- **Corollary 4.2** (`C6`). The conditional laws `𝒫₁(· | 𝒜 = r)` of `E:Doob` exist (the
Daniell–Kolmogorov extension), and they disintegrate `𝒫₁` with respect to the intrinsic area: for
every measurable `f : (0, ∞) → ℝ₊` and every measurable functional `G ≥ 0` of cell systems,
`𝓔₁(G(𝒳) f(𝒜)) = ∫_0^∞ 𝒫₁(G(𝒳) | 𝒜 = r) f(r) a(r) dr`; the family `r ↦ 𝒫₁(· | 𝒜 = r)` is
measurable on `r > 0` (not stated in the paper). -/
def Corollary4_2 : Prop :=
  ∀ (c : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
      (∃ K : ℝ → Measure CellSys, IsAreaConditioning α ωm μ ξ ζ K) ∧
      (∀ K : ℝ → Measure CellSys, IsAreaConditioning α ωm μ ξ ζ K →
        ∀ B : Set CellSys, MeasurableSet B → Measurable fun r : Ioi (0 : ℝ) => K r B) ∧
      ∀ K : ℝ → Measure CellSys, IsAreaConditioning α ωm μ ξ ζ K →
      ∀ (f : ℝ → ℝ≥0∞) (G : CellSys → ℝ≥0∞), Measurable f → Measurable G →
        ∫⁻ ω, G (cellSys α 1 (ξ ω) (ζ ω)) * f (area α 1 ωm (ξ ω) (ζ ω)) ∂μ =
          ∫⁻ r in Ioi 0, (∫⁻ 𝒳, G 𝒳 ∂K r) * f r * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r)

/-- **Lemma 4.3** (`L:2B`). For `r, x > 0`, with `𝒫_x(· | 𝒜 = r)` the law of `𝒳^{(x)}` under
`𝒫₁(· | 𝒜 = r x^{-ω₋})`, for every `n` and every `B ∈ 𝒢(n)`:
`𝒫_x(B | 𝒜 = r) = x^{ω₋} a(r x^{-ω₋})⁻¹ 𝓔_x(a(ℬ(n), r) 𝟙_B)`. -/
def Lemma4_3 : Prop :=
  ∀ (c : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ K : ℝ → Measure CellSys, IsAreaConditioning α ωm μ ξ ζ K →
    ∀ x r : ℝ, 0 < x → 0 < r → ∀ (n : ℕ) (B : Set CellSys), MeasurableSet[sysGen n] B →
      condLaw α ωm K x r B =
        ENNReal.ofReal (x ^ ωm / areaDensity α ωm μ ξ ζ (r * x ^ (-ωm))) *
          ∫⁻ ω in (fun ω => cellSys α x (ξ ω) (ζ ω)) ⁻¹' B,
            ENNReal.ofReal (weightedDensity α ωm μ ξ ζ
              (birthMasses n (cellSys α x (ξ ω) (ζ ω))) r) ∂μ

/-- **Corollary 4.4** (`C4`). The law of the randomly rescaled cell system `𝒳^{(𝒜^{-1/ω₋})}` under
`𝒫₁` is a mixture of the conditional laws `𝒫_x(· | 𝒜 = 1)`: for every measurable functional
`G ≥ 0`, `𝓔₁(G(𝒳^{(𝒜^{-1/ω₋})})) = ω₋ ∫_0^∞ a(x^{-ω₋}) 𝓔_x(G(𝒳) | 𝒜 = 1) x^{-1-ω₋} dx`. -/
def Corollary4_4 : Prop :=
  ∀ (c : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ K : ℝ → Measure CellSys, IsAreaConditioning α ωm μ ξ ζ K →
    ∀ G : CellSys → ℝ≥0∞, Measurable G →
      ∫⁻ ω, G (scaleSys α (area α 1 ωm (ξ ω) (ζ ω) ^ (-1 / ωm)) (cellSys α 1 (ξ ω) (ζ ω))) ∂μ =
        ENNReal.ofReal ωm * ∫⁻ x in Ioi 0,
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ (x ^ (-ωm))) *
            (∫⁻ 𝒳, G 𝒳 ∂condLaw α ωm K x 1) * ENNReal.ofReal (x ^ (-1 - ωm))

/-- **Corollary 4.5** (`C5`), corrected. Fix `n ≥ 0` and write `𝓜⁺(n) = ∑_{|u| = n+1} 𝒳_u(0)^{ω₊}`.
(i) `a(ℬ(n), r) / a(r) → 𝓜⁺(n)` in `L¹(𝒫₁)` as `r → ∞`;
(ii) consequently the restriction of `𝒫₁(· | 𝒜 = r)` to `𝒢(n)` converges in total variation to
that of `𝓜⁺(n) 𝒫₁`;
(iii) `𝓔₁(G(𝒳) | 𝒜 = r) → 𝓔₁(G(𝒳) 𝓜⁺(n))` for every bounded `𝒢(n)`-measurable `G`;
(iv) `liminf_{r → ∞} 𝓔₁(G(𝒳) | 𝒜 = r) ≥ 𝓔₁(G(𝒳) 𝓜⁺(n))` for every `𝒢(n)`-measurable `G ≥ 0`.
(The printed statement, the limit for every `𝒢(n)`-measurable `G ≥ 0`, fails for some unbounded
`G`.) -/
def Corollary4_5 : Prop :=
  ∀ (c : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ K : ℝ → Measure CellSys, IsAreaConditioning α ωm μ ξ ζ K →
    ∀ n : ℕ,
      let M : Ω → ℝ := fun ω => (genMartingale α 1 (ξ ω) (ζ ω) ωp n).toReal
      let L : ℝ → Ω → ℝ := fun r ω =>
        weightedDensity α ωm μ ξ ζ (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) r /
          areaDensity α ωm μ ξ ζ r
      (∀ r, 0 < r → Integrable (fun ω => L r ω - M ω) μ) ∧
      Tendsto (fun r => ∫ ω, |L r ω - M ω| ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun r => ⨆ (B : Set CellSys) (_ : MeasurableSet[sysGen n] B),
          |(K r B).toReal - ∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B, M ω ∂μ|)
        atTop (𝓝 0) ∧
      (∀ G : CellSys → ℝ, Measurable[sysGen n] G → (∃ C, ∀ 𝒳, |G 𝒳| ≤ C) →
        Tendsto (fun r => ∫ 𝒳, G 𝒳 ∂K r) atTop
          (𝓝 (∫ ω, G (cellSys α 1 (ξ ω) (ζ ω)) * M ω ∂μ))) ∧
      ∀ G : CellSys → ℝ≥0∞, Measurable[sysGen n] G →
        ∫⁻ ω, G (cellSys α 1 (ξ ω) (ζ ω)) * ENNReal.ofReal (M ω) ∂μ ≤
          liminf (fun r => ∫⁻ 𝒳, G 𝒳 ∂K r) atTop

end GrowthFragmentationArea

namespace GrowthFragmentationArea

theorem theorem4_1 : Theorem4_1 := by
  sorry

theorem corollary4_2 : Corollary4_2 := by
  sorry

theorem lemma4_3 : Lemma4_3 := by
  sorry

theorem corollary4_4 : Corollary4_4 := by
  sorry

theorem corollary4_5 : Corollary4_5 := by
  sorry

end GrowthFragmentationArea
