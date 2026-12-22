/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.DefsSystems

/-!
# Statements of Section 4

Theorem 4.1 (`T2`), Corollary 4.2 (`C6`), Lemma 4.3 (`L:2B`), Corollaries 4.4 (`C4`) and 4.5
(`C5`), Lemma 4.6 (`L1`), Proposition 4.7 (`P2`), with a companion statement: the existence and
uniqueness of the canonical measure `𝒩⁻₀`.

`𝒫₁` is the law of the cell system `cellSys α 1 (ξ ω) (ζ ω)` driven by `(ξ, ζ)` under `μ`, and
`𝒫_x` that of `cellSys α x (ξ ω) (ζ ω)`; expectations under `𝒫_x` are integrals over `ω`.

Departures from the paper (provisional decisions D1, D4 of the plan):
* Corollary 4.5 is false as printed for unbounded `G ≥ 0`; it is stated as the `L¹` convergence of
  the likelihood ratios of its proof, with its consequences: convergence in total variation on
  `𝒢(n)`, convergence for bounded `G`, and the lower bound for every `G ≥ 0`.
* Lemma 4.6: the constant is `c ω₊/ω_Δ`, not `c` (the paper's proof gives this value).
* Proposition 4.7: the density of `𝒜` under `𝒩⁻₀` is `c (ω₊/ω₋) r^{-1-ω_Δ/ω₋}` (the exponent is
  printed `-1 + ω_Δ/ω₋`), and `𝒩⁻₀(· | 𝒜 > 1)` is normalised by `c ω₊/ω_Δ`, by Lemma 4.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

/-! ## Section 4.1 -/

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

/-! ## Section 4.2 -/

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

/-! ## Section 4.3: the canonical measure -/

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
