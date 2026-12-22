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
# Growth-fragmentations and the area of Bertoin, Curien and Kortchemski: the canonical measure

Two companion statements drawn from the prose of Section 4.3, not numbered in the paper (the existence
and uniqueness of the canonical measure `𝒩⁻₀`; the law `n⁻₀` of its Eve cell, `defn-`), then
Lemma 4.6 and Proposition 4.7 (arXiv:1908.07830), restated with Mathlib only. `𝒩⁻₀` is encoded by the
splice characterization `IsCanonicalMeasure`: up to time `t` the Eve cell follows `Q⁺₀` weighted by
`X(t)^{-ω_Δ}`, then the dynamics `(Φ⁻, α)` from `X(t)`, the other cells being ordinary; its
uniqueness is an addition to the paper. Corrections relative to the printed
paper: in Lemma 4.6 the constant is `c ω₊/(ω₊ - ω₋)`; in Proposition 4.7 the normalisation is by
`c ω₊/(ω₊ - ω₋)` and the density exponent is `-1 - (ω₊ - ω₋)/ω₋`, and the statement adds
`𝒩⁻₀(𝒜 ∈ {0, ∞}) = 0` and the measurability in `r`.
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

/-- The natural filtration `σ(X(s) : s ≤ t)` of a random path `X`. -/
@[instance_reducible]
noncomputable def pathFiltration {Ω : Type*} (X : Ω → Path) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ s ≤ t, MeasurableSpace.comap (fun ω => X ω s) inferInstance

/-- `Z` has the law `Q_0` of the entrance from `0` of the cell process with characteristics
`(c', α)`: `Z` is càdlàg, and its finite-dimensional laws are the weak limits as `x → 0⁺` of those of
the cell process started from `x` (driven by any driver of `c'`). -/
def IsEntranceLaw (c' : Characteristics) (α : ℝ) {Ω : Type*} [MeasurableSpace Ω] (Z : Ω → Path)
    (μ : Measure Ω) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ t, Measurable fun w => Z w t) ∧ (∀ᵐ w ∂μ, IsCadlag (Z w)) ∧
  ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η : Ω' → Path) (ζ' : Ω' → ℝ≥0∞),
    IsDriver c' η ζ' ν → ∀ (k : ℕ) (s : Fin k → ℝ≥0) (g : (Fin k → ℝ) → ℝ), Continuous g →
      (∃ C, ∀ z, |g z| ≤ C) →
      Tendsto (fun x => ∫ w', g (fun i => cellProcess α x (η w') (ζ' w') (s i)) ∂ν) (𝓝[>] 0)
        (𝓝 (∫ w, g (fun i => Z w (s i)) ∂μ))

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

/-- `C` is the constant `c` of `E:tailA`: `𝒫₁(𝒜 > r) ∼ C r^{-ω₊/ω₋}` as `r → ∞`. -/
def IsTailConstant (α ωm ωp : ℝ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (C : ℝ) : Prop :=
  Tendsto (fun r : ℝ => (μ {ω | r < area α 1 ωm (ξ ω) (ζ ω)}).toReal / r ^ (-(ωp / ωm))) atTop
    (𝓝 C)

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

/-- The rescaled cell system `𝒳^{(b)}_u(s) = b 𝒳_u(b^α s)` (`E:scalecell`). -/
noncomputable def scaleSys (α b : ℝ) (𝒳 : CellSys) : CellSys :=
  fun u => toCPath fun s => b * (𝒳 u).1 ((b ^ α).toNNReal * s)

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

/-- The lifetime `ζ = inf {t > 0 : f(t) = 0}` of a path (`∞` if it does not vanish after `0`). -/
noncomputable def pathLifetime (f : Path) : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : 0 < t ∧ f t = 0), (t : ℝ≥0∞)

/-- The path equal to `f` before time `t` and to `g(· - t)` from time `t` on. -/
noncomputable def concatAt (f : Path) (t : ℝ≥0) (g : Path) : Path :=
  fun s => if s < t then f s else g (s - t)

/-- `N` is the canonical measure `𝒩⁻₀` of Section 4.3 for the characteristics `c` and the index
`α`, where `cm` and `cp` are the shifted characteristics `Φ⁻ = κ(ω₋ + ·)` and `Φ⁺ = κ(ω₊ + ·)`:
`N` is a σ-finite measure on cell systems, under which the Eve cell has a positive lifetime, and for
every `t > 0`, on the event `{ζ_∅ > t}`, `N` is the law of the cell system whose Eve cell follows,
up to time `t`, the entrance law `Q⁺₀` weighted by `X(t)^{-(ω₊ - ω₋)}` (`defn-`), and then, from
its position at time `t`, the dynamics `Q⁻` of the cell process with characteristics `(Φ⁻, α)`;
the other cells follow the ordinary dynamics. The entrance law, the driver of `Φ⁻` and the drivers
of the other cells are independent. -/
def IsCanonicalMeasure (c cm cp : Characteristics) (α ωm ωp : ℝ) (N : Measure CellSys) : Prop :=
  SigmaFinite N ∧ N {𝒳 | pathLifetime (𝒳 []).1 = 0} = 0 ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → Path) (η : Ω → Path)
    (ζη : Ω → ℝ≥0∞) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞),
    IsEntranceLaw cp α Z μ → IsDriver cm η ζη μ → IsCellDriving c ξ ζ μ →
    IndepFun Z (fun ω => ((η ω, ζη ω), (ξ ω, ζ ω))) μ →
    IndepFun (fun ω => (η ω, ζη ω)) (fun ω => (ξ ω, ζ ω)) μ →
    ∀ t : ℝ≥0, 0 < t → ∀ G : CellSys → ℝ≥0∞, Measurable G →
      ∫⁻ 𝒳 in {𝒳 | (t : ℝ≥0∞) < pathLifetime (𝒳 []).1}, G 𝒳 ∂N =
        ∫⁻ ω, ENNReal.ofReal (Z ω t ^ (-(ωp - ωm))) *
          G (sysWithEve α (concatAt (Z ω) t (cellProcess α (Z ω t) (η ω) (ζη ω))) (ξ ω) (ζ ω))
          ∂μ

/-- Companion statement: for `α < 0`, the canonical measure `𝒩⁻₀` exists and is unique. -/
def ExistsCanonicalMeasure : Prop :=
  ∀ (c cm cp : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp → cm.IsShiftOf c ωm →
    cp.IsShiftOf c ωp → α < 0 →
    (∃ N : Measure CellSys, IsCanonicalMeasure c cm cp α ωm ωp N) ∧
    ∀ N N' : Measure CellSys, IsCanonicalMeasure c cm cp α ωm ωp N →
      IsCanonicalMeasure c cm cp α ωm ωp N' → N = N'

/-- Companion statement (`defn-`): under the canonical measure, the trajectory of the Eve cell is
distributed according to `n⁻₀`, that is `n⁻₀(B, ζ > t) = Q⁺₀(X(t)^{-ω_Δ} 𝟙_B)` for every event `B`
of the history up to `t`, with `Q⁺₀` the entrance law of the SSMP with characteristics
`(Φ⁺, α)`. -/
def CanonicalEveMarginal : Prop :=
  ∀ (c cm cp : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp → cm.IsShiftOf c ωm →
    cp.IsShiftOf c ωp → α < 0 →
    ∀ N : Measure CellSys, IsCanonicalMeasure c cm cp α ωm ωp N →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → Path), IsEntranceLaw cp α Z μ →
    ∀ t : ℝ≥0, 0 < t → ∀ B : Set Path, MeasurableSet[pathFiltration (fun f : Path => f) t] B →
      N {𝒳 | (𝒳 []).1 ∈ B ∧ (t : ℝ≥0∞) < pathLifetime (𝒳 []).1} =
        ∫⁻ ω in Z ⁻¹' B, ENNReal.ofReal (Z ω t ^ (-(ωp - ωm))) ∂μ

/-- **Lemma 4.6** (`L1`), corrected constant. For `α < 0`, the tail of the intrinsic area under the
canonical measure is `𝒩⁻₀(𝒜 > r) = c (ω₊/ω_Δ) r^{-ω_Δ/ω₋}` for every `r > 0`, with `c` the
constant of `E:tailA`. -/
def Lemma4_6 : Prop :=
  ∀ (c cm cp : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp → cm.IsShiftOf c ωm →
    cp.IsShiftOf c ωp → α < 0 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ C : ℝ, IsTailConstant α ωm ωp μ ξ ζ C →
    ∀ N : Measure CellSys, IsCanonicalMeasure c cm cp α ωm ωp N →
    ∀ r : ℝ, 0 < r →
      N {𝒳 | ENNReal.ofReal r < sysAreaE ωm 𝒳} = ENNReal.ofReal (C * (ωp / (ωp - ωm)) * r ^ (-((ωp - ωm) / ωm)))

/-- **Proposition 4.7** (`P2`), corrected. For `α < 0` and `r > 0`, let `𝒩⁻₀(· | 𝒜 = r)` be the
image of `𝒩⁻₀(· | 𝒜 > 1) = (c ω₊/ω_Δ)⁻¹ 𝒩⁻₀(·, 𝒜 > 1)` by `𝒳 ↦ 𝒳^{(β)}`, `β = (r/𝒜)^{1/ω₋}`.
Then `𝒩⁻₀(𝒜 = 0) = 𝒩⁻₀(𝒜 = ∞) = 0`, `𝒩⁻₀(· | 𝒜 = r)` is a probability measure carried by
`{𝒜 = r}` and measurable in `r`, and
`𝒩⁻₀(·) = c (ω₊/ω₋) ∫_0^∞ 𝒩⁻₀(· | 𝒜 = r) r^{-1-ω_Δ/ω₋} dr`. -/
def Proposition4_7 : Prop :=
  ∀ (c cm cp : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp → cm.IsShiftOf c ωm →
    cp.IsShiftOf c ωp → α < 0 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞), IsCellDriving c ξ ζ μ →
    ∀ C : ℝ, IsTailConstant α ωm ωp μ ξ ζ C →
    ∀ N : Measure CellSys, IsCanonicalMeasure c cm cp α ωm ωp N →
      let K₀ : ℝ → Measure CellSys := fun r =>
        (ENNReal.ofReal (1 / (C * (ωp / (ωp - ωm)))) • N.restrict {𝒳 | 1 < sysArea ωm 𝒳}).map
          fun 𝒳 => scaleSys α ((r / sysArea ωm 𝒳) ^ (1 / ωm)) 𝒳
      N {𝒳 | sysAreaE ωm 𝒳 = 0} = 0 ∧ N {𝒳 | sysAreaE ωm 𝒳 = ⊤} = 0 ∧
      (∀ r : ℝ, 0 < r → IsProbabilityMeasure (K₀ r) ∧ K₀ r {𝒳 | sysArea ωm 𝒳 ≠ r} = 0) ∧
      (∀ B : Set CellSys, MeasurableSet B → Measurable fun r : Ioi (0 : ℝ) => K₀ r B) ∧
      ∀ B : Set CellSys, MeasurableSet B →
        N B = ∫⁻ r in Ioi 0, K₀ r B *
          ENNReal.ofReal (C * (ωp / ωm) * r ^ (-1 - (ωp - ωm) / ωm))

end GrowthFragmentationArea

namespace GrowthFragmentationArea

theorem existsCanonicalMeasure : ExistsCanonicalMeasure := by
  sorry

theorem canonicalEveMarginal : CanonicalEveMarginal := by
  sorry

theorem lemma4_6 : Lemma4_6 := by
  sorry

theorem proposition4_7 : Proposition4_7 := by
  sorry

end GrowthFragmentationArea
