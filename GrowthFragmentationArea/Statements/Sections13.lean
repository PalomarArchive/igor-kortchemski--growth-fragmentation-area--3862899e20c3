/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.DefsSystems

/-!
# Statements of Sections 1 and 3

Theorem 1.1 (`thm:intro1`), Theorem 1.2 (`thm:intro2`), Lemmas 3.1 (`LA`), 3.2 (`LB`), 3.3 (`LC`),
3.4 (`LD`), 3.5 (`LB0`), Corollaries 3.6 (`CexT2`) and 3.7 (`CexT2'`).

Each statement quantifies over every probability space carrying the random objects, whose laws are
fixed by `IsDriver`, `IsCellDriving` and `IsAreaMarked`. The constant `c` of `E:tailA` is any `C`
with `IsTailConstant … C` (it exists, by Lemma 2.3 of arXiv:1605.00581, and is unique).

Notation: `m = ω₋`, `p* = ω₊/ω₋`, `ω_Δ = ω₊ - ω₋`; `cm` and `cp` are the shifted characteristics
`Φ⁻ = κ(ω₋ + ·)` and `Φ⁺ = κ(ω₊ + ·)` (`E:Phipm`), with Lévy processes `η⁻` and `η⁺`.

Departures from the paper (provisional decisions D1, D4 of the plan): in Lemma 3.4 the variable
`𝒜⃗` includes the jump of `η⁻` at the time `v` of its overall supremum (the post-supremum process may
start with a jump), and the limit in (ii) exists (the paper writes a `limsup`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

/-! ## Section 1 -/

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

/-! ## Section 3.3 -/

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

/-! ## Section 3.5: series of independent intrinsic areas -/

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
