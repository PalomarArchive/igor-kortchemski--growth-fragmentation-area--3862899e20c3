/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Spine
public import GrowthFragmentationMartingales.Statements.Sections23
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Definitions: the standing assumptions, the intrinsic area and its densities

Sections 2 and 3 of the paper. The cell processes, drivers, cell systems and genealogical sums are
those of the formalization of arXiv:1605.00581 (`GrowthFragmentationMartingales`), whose
conventions are kept: the jumps of a path are ranked by decreasing size and, for equal sizes, by
decreasing time (the paper fixes "some deterministic procedure"; a non-decreasing enumeration is not
possible when infinitely many jump sizes accumulate at `0`); the daughters of `u` are `j :: u`,
`j = 0, 1, …`; `𝓜^±(n) = ∑_{|u| = n+1} 𝒳_u(0)^{ω±}`.

* `IsStanding c ωm ωp`: the standing assumptions of Section 2: the Lévy measure lives on
  `(-∞, 0)` and has infinite mass, there is no killing, Cramér's condition `E:Cramer` holds with
  `κ'(ω₋) > -∞`, and `κ(ω₊ + ε) < ∞` for some `ε > 0`.
* `area`: the intrinsic area `𝒜 = lim 𝓜⁻(n)` (`E:defA`), as a real number.
* `distDensity ν`: the derivative of the distribution function of `ν`; it is the density `a` of
  Theorem 1.1 when `ν` is the law of `𝒜` under `𝒫₁`.
* `weightedLaw μ A m x`: the law of `𝒜_x = ∑_i x_i^{ω₋} 𝒜_i` for i.i.d. copies `𝒜_i` of `A`
  under `μ`; `distDensity (weightedLaw …)` is `a(x, ·)` (Section 3.5).
* Marked Lévy processes: the random sums `∑ |Δ e^{η}(t)|^{ω₋} 𝒜_t` over the jumps of `e^{η}` in a
  random time window, with independent marks distributed as `𝒜` (`E:lawgamma-`, Lemmas 3.2–3.4);
  the jumps in the window are ranked among themselves, so that the sum makes sense even when the
  path has infinitely many large jumps outside the window (as `e^{η⁺}`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

/-! ## Standing assumptions -/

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

/-! ## The intrinsic area and its densities -/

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

/-! ## Marked Lévy processes -/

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

end GrowthFragmentationArea
