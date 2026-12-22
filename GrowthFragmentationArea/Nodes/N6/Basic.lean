/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N1Bridges
public import GrowthFragmentationArea.Nodes.N2Area
public import GrowthFragmentationArea.Statements.Sections13
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Node N6: basic helpers for the size-biased area law

Density facts used by Lemma 3.1: the density `a` is nonnegative, the size-biased law
`r a(r) dr` is `areaLaw` weighted by `r`, and equivalently the law of `𝒜` under the
`𝒜`-tilted measure on `Ω`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

namespace N6

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The distribution function of a finite measure is monotone. -/
theorem monotone_distFun (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Monotone fun s : ℝ => (ν (Iic s)).toReal := by
  intro s t hst
  exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Iic_subset_Iic.mpr hst))

/-- The derivative of the distribution function is nonnegative. -/
theorem distDensity_nonneg (ν : Measure ℝ) [IsFiniteMeasure ν] (r : ℝ) : 0 ≤ distDensity ν r :=
  (monotone_distFun ν).deriv_nonneg

/-- Under Theorem 1.1 the area density is nonnegative everywhere. -/
theorem areaDensity_nonneg_of_standing (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    (r : ℝ) : 0 ≤ areaDensity α ωm μ ξ ζ r := by
  have := h.isProbabilityMeasure_areaLaw (α := α) hξ
  exact distDensity_nonneg (areaLaw α ωm μ ξ ζ) r

/-- Theorem 1.1 gives measurability of the area density. -/
theorem measurable_areaDensity_of_standing (h11 : Theorem1_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) : Measurable (areaDensity α ωm μ ξ ζ) := by
  have h11' := h11 c ωm ωp α h Ω μ ξ ζ hξ
  have hcont : ContinuousOn (areaDensity α ωm μ ξ ζ) (Ioi (0 : ℝ)) :=
    h11'.2.2.2.1.continuousOn
  have hzero : ∀ r ∈ (Ioi (0 : ℝ))ᶜ, areaDensity α ωm μ ξ ζ r = 0 := by
    intro r hr
    exact h11'.2.2.1 r (le_of_not_gt hr)
  have hmeas : Measurable (Set.piecewise (Ioi (0 : ℝ)) (areaDensity α ωm μ ξ ζ)
      (fun _ : ℝ => (0 : ℝ))) :=
    hcont.measurable_piecewise continuousOn_const measurableSet_Ioi
  convert hmeas using 1
  funext r
  by_cases hr : 0 < r
  · simp [Set.piecewise, hr]
  · simp [Set.piecewise, hr, hzero r (by simpa using hr)]

/-- `areaLaw` is the measure with density `a`. -/
theorem areaLaw_eq_withDensity (h11 : Theorem1_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) :
    areaLaw α ωm μ ξ ζ =
      volume.withDensity (fun r => ENNReal.ofReal (areaDensity α ωm μ ξ ζ r)) :=
  (h11 c ωm ωp α h Ω μ ξ ζ hξ).2.1

/-- The map `A` is measurable. -/
theorem measurable_area_one (hξ : IsCellDriving c ξ ζ μ) :
    Measurable fun ω => area α 1 ωm (ξ ω) (ζ ω) :=
  measurable_area hξ

/-- `ofReal (r * a r) = ofReal a r * ofReal r` when `a r ≥ 0`. -/
theorem ofReal_mul_ofReal_eq_ofReal_mul {r a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal (r * a) = ENNReal.ofReal a * ENNReal.ofReal r := by
  rcases le_total 0 r with hr | hr
  · rw [ENNReal.ofReal_mul hr, mul_comm]
  · have hra : r * a ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr ha
    rw [ENNReal.ofReal_of_nonpos hra, ENNReal.ofReal_of_nonpos hr, mul_zero]

/-- The size-biased law `r a(r) dr` is `areaLaw` weighted by `r`. -/
theorem biased_eq_withDensity_areaLaw (h11 : Theorem1_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) :
    volume.withDensity (fun r => ENNReal.ofReal (r * areaDensity α ωm μ ξ ζ r)) =
      (areaLaw α ωm μ ξ ζ).withDensity (fun r => ENNReal.ofReal r) := by
  have := h.isProbabilityMeasure_areaLaw (α := α) hξ
  have hlaw := areaLaw_eq_withDensity (α := α) h11 h hξ
  have hm := measurable_areaDensity_of_standing (α := α) h11 h hξ
  rw [hlaw, ← withDensity_mul volume (show Measurable (fun r => ENNReal.ofReal (areaDensity α ωm μ ξ ζ r)) from ENNReal.measurable_ofReal.comp hm) ENNReal.measurable_ofReal]
  congr 1
  funext r
  exact ofReal_mul_ofReal_eq_ofReal_mul (areaDensity_nonneg_of_standing h hξ r)

/-- The size-biased law is the law of `A` under the `A`-tilted measure on `Ω`. -/
theorem biased_eq_map_withDensity_area (h11 : Theorem1_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) :
    volume.withDensity (fun r => ENNReal.ofReal (r * areaDensity α ωm μ ξ ζ r)) =
      (μ.withDensity (fun ω => ENNReal.ofReal (area α 1 ωm (ξ ω) (ζ ω)))).map
        (fun ω => area α 1 ωm (ξ ω) (ζ ω)) := by
  have := h.isProbabilityMeasure_areaLaw (α := α) hξ
  rw [biased_eq_withDensity_areaLaw h11 h hξ]
  have hA := measurable_area_one (c := c) (ζ := ζ) (μ := μ) (α := α) (ωm := ωm) hξ
  ext S hS
  rw [withDensity_apply _ hS, Measure.map_apply hA hS, withDensity_apply _ (hA hS)]
  change (∫⁻ a in S, ENNReal.ofReal a ∂(μ.map (fun ω => area α 1 ωm (ξ ω) (ζ ω)))) = _
  rw [setLIntegral_map hS ENNReal.measurable_ofReal hA]

end N6

end GrowthFragmentationArea
