/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N14.ConditionalDensity
public import GrowthFragmentationArea.Nodes.N14.MeasurableGen
public import GrowthFragmentationArea.Nodes.N14.Kolmogorov
public import GrowthFragmentationArea.Nodes.N5bDecay

/-!
# Node N14: construction of the conditional law at each area value

For `r > 0`, we tilt the law of `cellSys` at generation `n` by the density
`a(r)⁻¹ a(ℬ(n), r)`. The martingale property (Theorem 4.1) makes these measures consistent, and
the Kolmogorov extension on the countable product `ℕ → CPath` (using the standard Borel structure
on `CPath`) yields a probability measure `K r` on `CellSys` satisfying `IsAreaConditioning`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N14

open GrowthFragmentationMartingales
open GrowthFragmentationArea.N13
open N6 N20 N26

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Iterating the martingale identity of Theorem 4.1: the integral of `a(ℬ(m), r)` over a
`genFiltration n`-measurable event equals the integral of `a(ℬ(n), r)` for `m ≥ n`. -/
theorem integral_birthDensity_le (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (r : ℝ) (hr : 0 < r) {n m : ℕ} (hnm : n ≤ m)
    {G : Set Ω} (hG : MeasurableSet[genFiltration α 1 ξ ζ n] G) :
    ∫ ω in G, birthDensity α ωm μ ξ ζ m ω r ∂μ =
      ∫ ω in G, birthDensity α ωm μ ξ ζ n ω r ∂μ := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hdata := (h41 c ωm ωp α h Ω μ ξ ζ hξ r hr).1
  have hGamb : MeasurableSet G := genFiltration_le hξ α 1 n G hG
  have hnonneg : ∀ k ω, 0 ≤ birthDensity α ωm μ ξ ζ k ω r :=
    fun k ω => weightedDensity_nonneg (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ)
      (b := birthMasses k (cellSys α 1 (ξ ω) (ζ ω))) r
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
      have hGm : MeasurableSet[genFiltration α 1 ξ ζ m] G :=
        N20.genFiltration_mono (ξ := ξ) (ζ := ζ) α 1 hnm G hG
      have hcond := (hdata m).2.2.1
      have hint : Integrable (fun ω => birthDensity α ωm μ ξ ζ (m + 1) ω r) μ :=
        (hdata (m + 1)).2.1
      calc
        ∫ ω in G, birthDensity α ωm μ ξ ζ (m + 1) ω r ∂μ
            = ∫ ω in G,
                (μ[fun ω => birthDensity α ωm μ ξ ζ (m + 1) ω r |
                  genFiltration α 1 ξ ζ m]) ω ∂μ :=
              (setIntegral_condExp (genFiltration_le hξ α 1 m) hint hGm).symm
        _ = ∫ ω in G, birthDensity α ωm μ ξ ζ m ω r ∂μ := by
              refine setIntegral_congr_ae hGamb ?_
              filter_upwards [hcond] with ω hω _
              exact hω
        _ = ∫ ω in G, birthDensity α ωm μ ξ ζ n ω r ∂μ := ih

/-- The σ-algebra `sysGen` is monotone in the generation. -/
theorem sysGen_mono : Monotone sysGen := by
  intro a b hab
  unfold sysGen
  refine iSup₂_le fun u hu => ?_
  exact le_iSup₂_of_le u (hu.trans hab) le_rfl

/-- The tilted measure on `CellSys` at generation `n` and area `r`. -/
noncomputable def tiltedCellMeasure (r : ℝ) (n : ℕ) : Measure CellSys :=
  (μ.withDensity (fun ω => ENNReal.ofReal (1 / areaDensity α ωm μ ξ ζ r) *
      ENNReal.ofReal (birthDensity α ωm μ ξ ζ n ω r))).map (cellSysMod α ξ ζ n)

/-- The tilted measure is a probability measure. -/
theorem isProbabilityMeasure_tiltedCellMeasure (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    IsProbabilityMeasure (tiltedCellMeasure (α := α) (ωm := ωm) (μ := μ)
      (ξ := ξ) (ζ := ζ) r n) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hmeas : Measurable (cellSysMod α ξ ζ n) :=
    (measurable_cellSysMod_ambient (α := α) hξ n).mono (genFiltration_le hξ α 1 n) le_rfl
  refine ⟨?_⟩
  unfold tiltedCellMeasure
  rw [Measure.map_apply hmeas MeasurableSet.univ,
    preimage_univ, withDensity_apply _ MeasurableSet.univ]
  have hdata := (h41 c ωm ωp α h Ω μ ξ ζ hξ r hr).1
  have hpos := (h41 c ωm ωp α h Ω μ ξ ζ hξ r hr).2
  have hint : Integrable (fun ω => birthDensity α ωm μ ξ ζ n ω r) μ := (hdata n).2.1
  have hnonneg : ∀ ω, 0 ≤ birthDensity α ωm μ ξ ζ n ω r :=
    fun ω => weightedDensity_nonneg (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ)
      (b := birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) r
  have hlin : ∫⁻ ω, ENNReal.ofReal (birthDensity α ωm μ ξ ζ n ω r) ∂μ =
      ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg)]
    exact congrArg ENNReal.ofReal (hdata n).2.2.2
  rw [Measure.restrict_univ]
  change ∫⁻ ω, ENNReal.ofReal (1 / areaDensity α ωm μ ξ ζ r) *
      ENNReal.ofReal (birthDensity α ωm μ ξ ζ n ω r) ∂μ = 1
  calc
    ∫⁻ ω, ENNReal.ofReal (1 / areaDensity α ωm μ ξ ζ r) *
        ENNReal.ofReal (birthDensity α ωm μ ξ ζ n ω r) ∂μ
        = ENNReal.ofReal (1 / areaDensity α ωm μ ξ ζ r) *
            ∫⁻ ω, ENNReal.ofReal (birthDensity α ωm μ ξ ζ n ω r) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (1 / areaDensity α ωm μ ξ ζ r) *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) := by rw [hlin]
    _ = ENNReal.ofReal ((1 / areaDensity α ωm μ ξ ζ r) * areaDensity α ωm μ ξ ζ r) := by
          rw [ENNReal.ofReal_mul (by positivity)]
    _ = 1 := by
          rw [one_div_mul_cancel hpos.ne', ENNReal.ofReal_one]

/-- The value of the tilted measure on a `sysGen n`-measurable set is given by `E:Doob`. -/
theorem tiltedCellMeasure_apply_sysGen
    (hξ : IsCellDriving c ξ ζ μ) (r : ℝ) (n : ℕ) {B : Set CellSys}
    (hB : MeasurableSet[sysGen n] B) :
    tiltedCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n B =
      ENNReal.ofReal (1 / areaDensity α ωm μ ξ ζ r) *
        ∫⁻ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B,
          ENNReal.ofReal (birthDensity α ωm μ ξ ζ n ω r) ∂μ := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hBamb : MeasurableSet B := measurableSet_sysGen_le n B hB
  have hmeas : Measurable (cellSysMod α ξ ζ n) :=
    (measurable_cellSysMod_ambient (α := α) hξ n).mono (genFiltration_le hξ α 1 n) le_rfl
  rw [tiltedCellMeasure, Measure.map_apply hmeas hBamb,
    withDensity_apply _ (hmeas hBamb)]
  conv_lhs => rw [preimage_cellSysMod_eq (α := α) (ξ := ξ) (ζ := ζ) hB]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Compatibility of the tilted measures on `sysGen n`. -/
theorem tiltedCellMeasure_congr_of_le (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (r : ℝ) (hr : 0 < r) {n m : ℕ} (hnm : n ≤ m)
    {B : Set CellSys} (hB : MeasurableSet[sysGen n] B) :
    tiltedCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r m B =
      tiltedCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n B := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hBm : MeasurableSet[sysGen m] B := sysGen_mono hnm B hB
  let C := cellSysMod α ξ ζ n ⁻¹' B
  have hC : MeasurableSet[genFiltration α 1 ξ ζ n] C :=
    (measurable_cellSysMod (α := α) hξ n) hB
  have hpre_n := preimage_cellSysMod_eq (α := α) (ξ := ξ) (ζ := ζ) hB
  have hpre_m := preimage_cellSysMod_eq (α := α) (ξ := ξ) (ζ := ζ) hBm
  have hpre_eq : cellSysMod α ξ ζ m ⁻¹' B = C := by
    rw [hpre_m, ← hpre_n]
  rw [tiltedCellMeasure_apply_sysGen (α := α) hξ r m hBm,
    tiltedCellMeasure_apply_sysGen (α := α) hξ r n hB]
  conv_lhs =>
    enter [2]
    rw [← hpre_m]
  conv_rhs =>
    enter [2]
    rw [← hpre_n]
  rw [hpre_eq]
  have hdata := (h41 c ωm ωp α h Ω μ ξ ζ hξ r hr).1
  have hnonneg (k : ℕ) (ω : Ω) : 0 ≤ birthDensity α ωm μ ξ ζ k ω r :=
    weightedDensity_nonneg (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ)
      (b := birthMasses k (cellSys α 1 (ξ ω) (ζ ω))) r
  have hint_m : Integrable (fun ω => birthDensity α ωm μ ξ ζ m ω r) μ := (hdata m).2.1
  have hint_n : Integrable (fun ω => birthDensity α ωm μ ξ ζ n ω r) μ := (hdata n).2.1
  have hlin_m : ∫⁻ ω in C, ENNReal.ofReal (birthDensity α ωm μ ξ ζ m ω r) ∂μ =
      ENNReal.ofReal (∫ ω in C, birthDensity α ωm μ ξ ζ m ω r ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hint_m.integrableOn
      (ae_of_all _ (hnonneg m))).symm
  have hlin_n : ∫⁻ ω in C, ENNReal.ofReal (birthDensity α ωm μ ξ ζ n ω r) ∂μ =
      ENNReal.ofReal (∫ ω in C, birthDensity α ωm μ ξ ζ n ω r ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hint_n.integrableOn
      (ae_of_all _ (hnonneg n))).symm
  rw [hlin_m, hlin_n, integral_birthDensity_le (α := α) h41 h hξ r hr hnm hC]

end GrowthFragmentationArea.N14
