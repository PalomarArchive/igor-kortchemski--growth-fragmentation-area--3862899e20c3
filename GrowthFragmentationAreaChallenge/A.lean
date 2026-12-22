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
# Growth-fragmentations and the area of Bertoin, Curien and Kortchemski: the law of the intrinsic area

Theorems 1.1 and 1.2, Lemmas 3.1 to 3.5 and Corollaries 3.6 and 3.7 (arXiv:1908.07830), restated
with Mathlib only. Corrections relative to the printed paper: in Lemma 3.4 the jump of `η⁻` at the
time `v` of its overall supremum is included in `𝒜⃗` (the printed statement sums over `t > 0`), and
clause (ii) is stated with a limit, whose existence is part of the claim (the paper writes a
`limsup`); the paper's proof of (i) writes `e^x` where `e^{x ω₋}` is meant. Theorem 1.1 also states
that the law of `𝒜` is a probability measure.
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

section DefsShift

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-- `c'` has Laplace exponent `q ↦ κ(q + ω)`, the cumulant shifted at `ω` (`Φ⁺` for `ω = ω₊`,
`Φ⁻` for `ω = ω₋`). -/
def Characteristics.IsShiftOf (c' c : Characteristics) (ω : ℝ) : Prop :=
  ∀ q : ℝ, 0 ≤ q → c'.Psi q = c.kappa (q + ω)

end DefsShift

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

/-- `ℓ^{ω₋}_+`: nonnegative sequences `x` with `∑_i x_i^{ω₋} < ∞`. -/
def IsLm (m : ℝ) (x : ℕ → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ Summable fun i => x i ^ m

/-- The distance `∑_i |x_i^{ω₋} - y_i^{ω₋}|` on `ℓ^{ω₋}_+`, which induces the topology of
`ℓ^{ω₋}` on nonnegative sequences (for every `ω₋ > 0`). -/
noncomputable def lmDist (m : ℝ) (x y : ℕ → ℝ) : ℝ := ∑' i, |x i ^ m - y i ^ m|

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

/-- `C` is the constant `c` of `E:tailA`: `𝒫₁(𝒜 > r) ∼ C r^{-ω₊/ω₋}` as `r → ∞`. -/
def IsTailConstant (α ωm ωp : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (C : ℝ) : Prop :=
  Tendsto (fun r : ℝ => (μ {ω | r < area α 1 ωm (ξ ω) (ζ ω)}).toReal / r ^ (-(ωp / ωm))) atTop
    (𝓝 C)

/-- `e^{η}`, the exponential of a path. -/
noncomputable def expPath (η : Path) : Path := fun t => Real.exp (η t)

/-- The sizes `|Δ₋ f(s)|` of the negative jumps of `f` at the times `s ∈ W` (`0` elsewhere). -/
noncomputable def windowJump (f : Path) (W : Set ℝ≥0∞) (s : ℝ≥0) : ℝ :=
  open Classical in
  if (s : ℝ≥0∞) ∈ W then negJump f s else 0

/-- `t` is the time of the jump of rank `j = 0, 1, …` among the jumps of sizes `g`: the jumps are
ranked by decreasing size and, for equal sizes, by decreasing time, as in `IsRankedNegJump`. -/
def IsRankedIn (g : ℝ≥0 → ℝ) (j : ℕ) (t : ℝ≥0) : Prop :=
  0 < g t ∧ {s | g t < g s ∨ (g s = g t ∧ t < s)}.encard = j

/-- `∑ |Δ f(t)|^{ω₋} Z_t` over the negative jumps of `f` whose times lie in `W`: the jumps in `W`
are ranked among themselves (`IsRankedIn`), and the jump of rank `j` carries the mark `Z j`. -/
noncomputable def markedSum (f : Path) (m : ℝ) (Z : ℕ → ℝ) (W : Set ℝ≥0∞) : ℝ≥0∞ :=
  ∑' j, (open Classical in
    if h : ∃ t, IsRankedIn (windowJump f W) j t then
      ENNReal.ofReal (windowJump f W h.choose ^ m) * ENNReal.ofReal (Z j)
    else 0)

/-- `(η, ζ, Z)` under `ν` is a Lévy process with characteristics `c'` (a driver) carrying marks:
`Z` is independent of the driver and is a sequence of i.i.d. copies of the intrinsic area `A`
under `μ`. -/
structure IsAreaMarked (c' : Characteristics) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → ℝ) {Ω' : Type*} [MeasurableSpace Ω'] (η : Ω' → Path) (ζ : Ω' → ℝ≥0∞)
    (Z : Ω' → ℕ → ℝ) (ν : Measure Ω') : Prop where
  isDriver : IsDriver c' η ζ ν
  measurable_marks : Measurable Z
  law_marks : ν.map Z = (Measure.infinitePi fun _ : ℕ => μ).map fun w i => A (w i)
  indepFun : IndepFun Z (fun w => (η w, ζ w)) ν

/-- The first passage time `t(x) = inf {t > 0 : η(t) > x}` above `x` (`∞` if there is none). -/
noncomputable def passageAbove (η : Path) (x : ℝ) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : 0 < t ∧ x < η t), (t : ℝ≥0∞)

/-- The overall supremum `ς = sup_{t ≥ 0} η(t)`. -/
noncomputable def pathSup (η : Path) : ℝ := ⨆ t, η t

/-- The first instant `v = inf {t ≥ 0 : sup_{s ≤ t} η(s) = ς}` at which the overall supremum is
reached (`∞` if it is not). -/
noncomputable def supTime (η : Path) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : (⨆ s : Iic t, η s) = pathSup η), (t : ℝ≥0∞)

/-- Càdlàg paths `ℝ≥0 → ℝ`, with the σ-field generated by the evaluations. -/
def CPath : Type := {f : Path // IsCadlag f}

instance CPath.instMeasurableSpace : MeasurableSpace CPath := Subtype.instMeasurableSpace

/-- The space of cell systems `(𝒳_u)_{u ∈ 𝕌}`, with the product σ-field. -/
abbrev CellSys : Type := Ulam → CPath

/-- A path as a càdlàg path (`0` if it is not càdlàg). -/
noncomputable def toCPath (f : Path) : CPath :=
  open Classical in
  if h : IsCadlag f then ⟨f, h⟩ else ⟨fun _ => 0, IsCadlag.const⟩

/-- `∑_{|u| = n} 𝒳_u(0)^q` for a cell system, in `[0, ∞]` (cells at `∂` do not count). -/
noncomputable def sysGenSum (q : ℝ) (n : ℕ) (𝒳 : CellSys) : ℝ≥0∞ :=
  ∑' u : {u : Ulam // u.length = n},
    (if 0 < (𝒳 u.1).1 0 then ENNReal.ofReal ((𝒳 u.1).1 0 ^ q) else 0)

/-- The intrinsic area `𝒜 = lim_n ∑_{|u| = n+1} 𝒳_u(0)^{ω₋}` of a cell system (a `liminf`), in
`[0, ∞]`. -/
noncomputable def sysAreaE (ωm : ℝ) (𝒳 : CellSys) : ℝ≥0∞ :=
  liminf (fun n => sysGenSum ωm (n + 1) 𝒳) atTop

/-- The intrinsic area `sysAreaE` as a real number (`0` when it is infinite). -/
noncomputable def sysArea (ωm : ℝ) (𝒳 : CellSys) : ℝ :=
  (sysAreaE ωm 𝒳).toReal

-- Only a spelling: in the development cellWithEve is in another module than cell, so that its
-- matcher is cellWithEve.match_1; the option keeps Lean from reusing cell.match_1 here.
set_option bootstrap.genMatcherCode false in
/-- The cell system whose Eve cell has the path `e`, all other cells following the ordinary
dynamics: the daughter `j :: u` is born at the negative jump of rank `j` of `u`, with its size. -/
noncomputable def cellWithEve (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) :
    Ulam → Path
  | [] => e
  | j :: u => cellProcess α (negJumpSize (cellWithEve α e y ζ u) j) (y (j :: u)) (ζ (j :: u))

/-- The cell system with Eve path `e`, as a point of `CellSys`. -/
noncomputable def sysWithEve (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) : CellSys :=
  fun u => toCPath (cellWithEve α e y ζ u)

/-- **Theorem 1.1** (`thm:intro1`). The law of `𝒜` under `𝒫₁` is absolutely continuous, with a
density `a ∈ 𝒞^∞₀(ℝ*₊)`: `a` vanishes on `(-∞, 0]`, is smooth on `(0, ∞)`, and each derivative
`a^{(n)}` tends to `0` at `0⁺` and at `∞`. Here `a` is the derivative of the distribution
function of `𝒜`. -/
def Theorem1_1 : Prop :=
  ∀ (c : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
      IsProbabilityMeasure (areaLaw α ωm μ ξ ζ) ∧
      areaLaw α ωm μ ξ ζ =
          volume.withDensity (fun r => ENNReal.ofReal (areaDensity α ωm μ ξ ζ r)) ∧
        (∀ r ≤ 0, areaDensity α ωm μ ξ ζ r = 0) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (areaDensity α ωm μ ξ ζ) (Ioi 0) ∧
        ∀ n : ℕ, Tendsto (iteratedDeriv n (areaDensity α ωm μ ξ ζ)) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (iteratedDeriv n (areaDensity α ωm μ ξ ζ)) atTop (𝓝 0)

/-- **Theorem 1.2** (`thm:intro2`). (i) `a(r) ∼ c (ω₊/ω₋) r^{-1-ω₊/ω₋}` as `r → ∞`, with `c`
the constant of `E:tailA` (which exists); (ii) `a(r) > 0` for every `r > 0`. -/
def Theorem1_2 : Prop :=
  ∀ (c : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
      (∃ C : ℝ, 0 < C ∧ IsTailConstant α ωm ωp μ ξ ζ C) ∧
      (∀ C : ℝ, IsTailConstant α ωm ωp μ ξ ζ C →
        Tendsto (fun r : ℝ => areaDensity α ωm μ ξ ζ r / r ^ (-1 - ωp / ωm)) atTop
          (𝓝 (C * (ωp / ωm)))) ∧
      ∀ r : ℝ, 0 < r → 0 < areaDensity α ωm μ ξ ζ r

/-- **Lemma 3.1** (`LA`). The law of `𝒜` under `𝒬⁻₁` (the Eve cell follows the cell process
with characteristics `(Φ⁻, α)` started from `1`, the other cells the ordinary dynamics), which is
also the law of `𝒜⁻ = ∑ |Δ e^{η⁻}(t)|^{ω₋} 𝒜_t` (`E:smoothA-`), is the size-biased law of `𝒜` under
`𝒫₁`: it has the density `a⁻(r) = r a(r)`. Consequently `𝒬⁻₁(𝒜 > r) ∼ c (ω₊/ω_Δ) r^{-ω_Δ/ω₋}`. -/
def Lemma3_1 : Prop :=
  ∀ (c cm : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp → cm.IsShiftOf c ωm →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞) (η : Ω → Path) (ζη : Ω → ℝ≥0∞),
      IsCellDriving c ξ ζ μ → IsDriver cm η ζη μ →
      IndepFun (fun ω => (η ω, ζη ω)) (fun ω => (ξ ω, ζ ω)) μ →
      let Aq : Ω → ℝ := fun ω =>
        sysArea ωm (sysWithEve α (cellProcess α 1 (η ω) (ζη ω)) (ξ ω) (ζ ω))
      let biased : Measure ℝ :=
        volume.withDensity fun r => ENNReal.ofReal (r * areaDensity α ωm μ ξ ζ r)
      μ.map Aq = biased ∧
      (∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η' : Ω' → Path) (ζ' : Ω' → ℝ≥0∞)
          (Z : Ω' → ℕ → ℝ), IsAreaMarked cm μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) η' ζ' Z ν →
        ν.map (fun w => (markedSum (expPath (η' w)) ωm (Z w) univ).toReal) = biased) ∧
      ∀ C : ℝ, IsTailConstant α ωm ωp μ ξ ζ C →
        Tendsto (fun r : ℝ => (μ {ω | r < Aq ω}).toReal / r ^ (-((ωp - ωm) / ωm))) atTop
          (𝓝 (C * (ωp / (ωp - ωm))))

/-- **Lemma 3.2** (`LB`). Fix `x > 0`. The conditional law of `𝒜⁻ = ∑_{t > 0} |Δ e^{η⁻}(t)|^{ω₋} 𝒜_t`
given `t⁻(x) < ∞` is that of `𝒜⁺(x) + e^{x ω₋} 𝒜⁻`, with `𝒜⁺(x)` and `𝒜⁻` independent and
`𝒜⁺(x) = ∑_{0 < t < t⁺(x)} |Δ e^{η⁺}(t)|^{ω₋} 𝒜_t`; here `t^±(x)` is the first passage time of
`η^±` above `x`, and the marks `𝒜_t` are i.i.d. copies of `𝒜` under `𝒫₁`, independent of `η^±`. The
conditional law is stated unnormalised, as `ν(E)` times that law, which is equivalent since `ν(E) > 0`. -/
def Lemma3_2 : Prop :=
  ∀ (c cm cp : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp → cm.IsShiftOf c ωm →
    cp.IsShiftOf c ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ (Ωm : Type) [MeasurableSpace Ωm] (νm : Measure Ωm) (ηm : Ωm → Path) (ζm : Ωm → ℝ≥0∞)
      (Zm : Ωm → ℕ → ℝ), IsAreaMarked cm μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ηm ζm Zm νm →
    ∀ (Ωp : Type) [MeasurableSpace Ωp] (νp : Measure Ωp) (ηp : Ωp → Path) (ζp : Ωp → ℝ≥0∞)
      (Zp : Ωp → ℕ → ℝ), IsAreaMarked cp μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ηp ζp Zp νp →
    ∀ x : ℝ, 0 < x →
      let Am : Ωm → ℝ := fun w => (markedSum (expPath (ηm w)) ωm (Zm w) univ).toReal
      let Ap : Ωp → ℝ := fun w =>
        (markedSum (expPath (ηp w)) ωm (Zp w) (Iio (passageAbove (ηp w) x))).toReal
      let E : Set Ωm := {w | passageAbove (ηm w) x < ⊤}
      (νm.restrict E).map Am =
        νm E • (νp.prod νm).map fun q => Ap q.1 + Real.exp (x * ωm) * Am q.2

/-- **Lemma 3.3** (`LC`). With the notation of Lemma 3.2, for every `1 ≤ p < ω₊/ω₋`:
(i) `𝓔((𝒜⁺(x))^p) = O(x)` as `x → 0⁺`;
(ii) `limsup_{x → 0⁺} x⁻¹ 𝒫(𝒜⁺(x) > R - e^{x ω₋} 𝒜⁻ ≥ 0) = o(R^{-p})` as `R → ∞`, for `𝒜⁺(x)`
and `𝒜⁻` independent. -/
def Lemma3_3 : Prop :=
  ∀ (c cm cp : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp → cm.IsShiftOf c ωm →
    cp.IsShiftOf c ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ (Ωm : Type) [MeasurableSpace Ωm] (νm : Measure Ωm) (ηm : Ωm → Path) (ζm : Ωm → ℝ≥0∞)
      (Zm : Ωm → ℕ → ℝ), IsAreaMarked cm μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ηm ζm Zm νm →
    ∀ (Ωp : Type) [MeasurableSpace Ωp] (νp : Measure Ωp) (ηp : Ωp → Path) (ζp : Ωp → ℝ≥0∞)
      (Zp : Ωp → ℕ → ℝ), IsAreaMarked cp μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ηp ζp Zp νp →
    ∀ p : ℝ, 1 ≤ p → p < ωp / ωm →
      let Am : Ωm → ℝ := fun w => (markedSum (expPath (ηm w)) ωm (Zm w) univ).toReal
      let Ap : ℝ → Ωp → ℝ≥0∞ := fun x w =>
        markedSum (expPath (ηp w)) ωm (Zp w) (Iio (passageAbove (ηp w) x))
      (∃ K : ℝ, ∀ᶠ x in 𝓝[>] 0, ∫⁻ w, Ap x w ^ p ∂νp ≤ ENNReal.ofReal (K * x)) ∧
      Tendsto (fun R : ℝ => ENNReal.ofReal (R ^ p) *
          limsup (fun x : ℝ => ENNReal.ofReal (1 / x) *
            (νp.prod νm) {q | R - Real.exp (x * ωm) * Am q.2 < (Ap x q.1).toReal ∧
              0 ≤ R - Real.exp (x * ωm) * Am q.2}) (𝓝[>] 0))
        atTop (𝓝 0)

/-- **Lemma 3.4** (`LD`), corrected. Let `ς = sup_{t ≥ 0} η⁻(t)`, `v` the first instant at which
it is reached, and `𝒜⃗ = e^{-ω₋ ς} ∑_{t ≥ v} |Δ e^{η⁻}(t)|^{ω₋} 𝒜_t` (the post-supremum part of
`𝒜⁻`, rescaled, including the jump at `v` when there is one; this is
`∑ |Δ e^{η⃗}(t)|^{ω₋} 𝒜_t` with the convention `η⃗(0-) = 0`). Then, with `a⁻(r) = r a(r)`:
(i) `𝒫(𝒜⁻ > r | ς ≤ x) → 𝒫(𝒜⃗ > r)` as `x → 0⁺`, for every `r > 0`;
(ii) for every `r > 0`, `x⁻¹ 𝒫(𝒜⁺(x) > r - e^{x ω₋} 𝒜⁻ ≥ 0)` (with `𝒜⁺(x)` and `𝒜⁻` independent)
has a limit `L` as `x → 0⁺`, and `r ω₋ a⁻(r) = ω_Δ (𝒫(𝒜⁻ > r) - 𝒫(𝒜⃗ > r)) - L`;
(iii) `r^{ω_Δ/ω₋} 𝒫(𝒜⃗ > r) → 0` as `r → ∞`. -/
def Lemma3_4 : Prop :=
  ∀ (c cm cp : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp → cm.IsShiftOf c ωm →
    cp.IsShiftOf c ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ (Ωm : Type) [MeasurableSpace Ωm] (νm : Measure Ωm) (ηm : Ωm → Path) (ζm : Ωm → ℝ≥0∞)
      (Zm : Ωm → ℕ → ℝ), IsAreaMarked cm μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ηm ζm Zm νm →
    ∀ (Ωp : Type) [MeasurableSpace Ωp] (νp : Measure Ωp) (ηp : Ωp → Path) (ζp : Ωp → ℝ≥0∞)
      (Zp : Ωp → ℕ → ℝ), IsAreaMarked cp μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ηp ζp Zp νp →
      let Am : Ωm → ℝ := fun w => (markedSum (expPath (ηm w)) ωm (Zm w) univ).toReal
      let Ap : ℝ → Ωp → ℝ := fun x w =>
        (markedSum (expPath (ηp w)) ωm (Zp w) (Iio (passageAbove (ηp w) x))).toReal
      let S : Ωm → ℝ := fun w => pathSup (ηm w)
      let Avec : Ωm → ℝ := fun w =>
        (ENNReal.ofReal (Real.exp (-(ωm * S w))) *
          markedSum (expPath (ηm w)) ωm (Zm w) (Ici (supTime (ηm w)))).toReal
      (∀ r : ℝ, 0 < r →
        Tendsto (fun x : ℝ => (νm {w | r < Am w ∧ S w ≤ x}).toReal / (νm {w | S w ≤ x}).toReal)
          (𝓝[>] 0) (𝓝 (νm {w | r < Avec w}).toReal)) ∧
      (∀ r : ℝ, 0 < r → ∃ L : ℝ,
        Tendsto (fun x : ℝ => (1 / x) * ((νp.prod νm)
            {q | r - Real.exp (x * ωm) * Am q.2 < Ap x q.1 ∧
              0 ≤ r - Real.exp (x * ωm) * Am q.2}).toReal) (𝓝[>] 0) (𝓝 L) ∧
          r * ωm * (r * areaDensity α ωm μ ξ ζ r) =
            (ωp - ωm) * ((νm {w | r < Am w}).toReal - (νm {w | r < Avec w}).toReal) - L) ∧
      Tendsto (fun r : ℝ => r ^ ((ωp - ωm) / ωm) * (νm {w | r < Avec w}).toReal) atTop (𝓝 0)

/-- **Lemma 3.5** (`LB0`). For `x ∈ ℓ^{ω₋}_+ \ {0}`, `𝒜_x = ∑_i x_i^{ω₋} 𝒜_i` has a density
`a(x, ·) ∈ 𝒞₀(ℝ*₊)` (continuous on `(0, ∞)`, vanishing at `0⁺` and at `∞`, and `0` on `(-∞, 0]`),
and `x ↦ a(x, ·)` is continuous from `ℓ^{ω₋}_+ \ {0}` to `𝒞₀(ℝ*₊)` with the supremum norm. -/
def Lemma3_5 : Prop :=
  ∀ (c : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ x : ℕ → ℝ, IsLm ωm x → x ≠ 0 →
      weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x =
          volume.withDensity (fun r => ENNReal.ofReal (weightedDensity α ωm μ ξ ζ x r)) ∧
        (∀ r ≤ 0, weightedDensity α ωm μ ξ ζ x r = 0) ∧
        ContinuousOn (weightedDensity α ωm μ ξ ζ x) (Ioi 0) ∧
        Tendsto (weightedDensity α ωm μ ξ ζ x) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (weightedDensity α ωm μ ξ ζ x) atTop (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℕ → ℝ, IsLm ωm y → y ≠ 0 →
          lmDist ωm x y < δ → ∀ r : ℝ, 0 < r →
            |weightedDensity α ωm μ ξ ζ y r - weightedDensity α ωm μ ξ ζ x r| < ε

/-- **Corollary 3.6** (`CexT2`). For `x ∈ ℓ^{ω₋}_+ \ {0}` with finitely many positive terms,
`r^{1 + ω₊/ω₋} a(x, r) → c (ω₊/ω₋) ∑_j x_j^{ω₊}` as `r → ∞`. -/
def Corollary3_6 : Prop :=
  ∀ (c : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ x : ℕ → ℝ, IsLm ωm x → x ≠ 0 → {j | 0 < x j}.Finite →
    ∀ C : ℝ, IsTailConstant α ωm ωp μ ξ ζ C →
      Tendsto (fun r : ℝ => r ^ (1 + ωp / ωm) * weightedDensity α ωm μ ξ ζ x r) atTop
        (𝓝 (C * (ωp / ωm) * ∑' j, x j ^ ωp))

/-- **Corollary 3.7** (`CexT2'`). For every `x ∈ ℓ^{ω₋}_+ \ {0}`,
`liminf_{r → ∞} r^{1 + ω₊/ω₋} a(x, r) ≥ c (ω₊/ω₋) ∑_j x_j^{ω₊}`. -/
def Corollary3_7 : Prop :=
  ∀ (c : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ x : ℕ → ℝ, IsLm ωm x → x ≠ 0 →
    ∀ C : ℝ, IsTailConstant α ωm ωp μ ξ ζ C →
      ENNReal.ofReal (C * (ωp / ωm) * ∑' j, x j ^ ωp) ≤
        liminf (fun r : ℝ => ENNReal.ofReal (r ^ (1 + ωp / ωm) *
          weightedDensity α ωm μ ξ ζ x r)) atTop

end GrowthFragmentationArea

namespace GrowthFragmentationArea

theorem theorem1_1 : Theorem1_1 := by
  sorry

theorem theorem1_2 : Theorem1_2 := by
  sorry

theorem lemma3_1 : Lemma3_1 := by
  sorry

theorem lemma3_2 : Lemma3_2 := by
  sorry

theorem lemma3_3 : Lemma3_3 := by
  sorry

theorem lemma3_4 : Lemma3_4 := by
  sorry

theorem lemma3_5 : Lemma3_5 := by
  sorry

theorem corollary3_6 : Corollary3_6 := by
  sorry

theorem corollary3_7 : Corollary3_7 := by
  sorry

end GrowthFragmentationArea
