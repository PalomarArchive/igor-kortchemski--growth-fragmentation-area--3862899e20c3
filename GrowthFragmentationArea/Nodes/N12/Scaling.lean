/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N2Area
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! Scaling formulas for weighted sums and distribution densities. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N12

open GrowthFragmentationArea
open GrowthFragmentationMartingales

lemma weightedSum_eq_single {ι : Type*} [DecidableEq ι] (m : ℝ) (x z : ι → ℝ) (j : ι)
    (hm : 0 < m) (hxj : 0 ≤ x j) (hzj : 0 ≤ z j) (hx : ∀ i, i ≠ j → x i = 0) :
    weightedSum m x z = x j ^ m * z j := by
  unfold weightedSum
  rw [tsum_eq_single j]
  · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hxj m), ENNReal.toReal_ofReal]
    exact mul_nonneg (Real.rpow_nonneg hxj m) hzj
  · intro i hi
    rw [hx i hi, Real.zero_rpow hm.ne']
    simp

lemma weightedLaw_eq_single {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ) (m : ℝ) (x : ι → ℝ) (j : ι)
    (hA : Measurable A) (hm : 0 < m) (hxj : 0 ≤ x j)
    (hAj : ∀ w, 0 ≤ A w) (hx : ∀ i, i ≠ j → x i = 0) :
    weightedLaw μ A m x = (μ.map A).map (fun r => x j ^ m * r) := by
  unfold weightedLaw
  rw [show (fun w : ι → Ω => weightedSum m x fun i => A (w i)) =
      (fun r => x j ^ m * r) ∘ (fun w => A (w j)) from by
    funext w
    exact weightedSum_eq_single m x (fun i => A (w i)) j hm hxj (hAj (w j)) hx]
  calc
    _ = ((Measure.infinitePi fun _ : ι => μ).map (fun w => A (w j))).map
        (fun r => x j ^ m * r) :=
      (Measure.map_map (measurable_const_mul _) (hA.comp (measurable_pi_apply j))).symm
    _ = _ := by
      congr 1
      calc
        _ = ((Measure.infinitePi fun _ : ι => μ).map (fun w => w j)).map A :=
          (Measure.map_map hA (measurable_pi_apply j)).symm
        _ = _ := by rw [Measure.infinitePi_map_eval]

lemma distDensity_map_mul_left {s : ℝ} (hs : 0 < s) (ν : Measure ℝ) (r : ℝ) :
    distDensity (ν.map (fun t => s * t)) r = s⁻¹ * distDensity ν (s⁻¹ * r) := by
  have hcdf : (fun u => ((ν.map (fun t => s * t)) (Iic u)).toReal) =
      (fun u => (ν (Iic (s⁻¹ * u))).toReal) := by
    funext u
    rw [Measure.map_apply (measurable_const_mul s) measurableSet_Iic]
    congr 2
    simpa [div_eq_inv_mul, mul_comm] using (preimage_const_mul_Iic₀ u hs)
  unfold distDensity
  rw [hcdf]
  have h := deriv_comp_mul_left s⁻¹ (fun u => (ν (Iic u)).toReal) r
  simpa [smul_eq_mul] using h

lemma tendsto_scaled_tail {a : ℝ → ℝ} {p s L : ℝ} (hs : 0 < s)
    (ha : Tendsto (fun u => a u / u ^ (-1 - p)) atTop (𝓝 L)) :
    Tendsto (fun r => r ^ (1 + p) * (s⁻¹ * a (s⁻¹ * r))) atTop (𝓝 (L * s ^ p)) := by
  have hsr : Tendsto (fun r : ℝ => s⁻¹ * r) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (inv_pos.mpr hs)).2 tendsto_id
  have hlim := (ha.comp hsr).const_mul (s ^ p)
  rw [mul_comm (s ^ p) L] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hu : 0 < s⁻¹ * r := mul_pos (inv_pos.mpr hs) hr
  simp only [Function.comp_apply]
  rw [show -1 - p = -(1 + p) by ring, Real.rpow_neg hu.le,
    Real.mul_rpow (inv_nonneg.mpr hs.le) hr.le, Real.inv_rpow hs.le,
    Real.rpow_add hs, Real.rpow_add hr]
  field_simp [hs.ne']
  simp [Real.rpow_one, mul_comm]

lemma weightedDensity_eq_single {c : Characteristics} {ωm α : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Ulam → Path}
    {ζ : Ω → Ulam → ℝ≥0∞} {ι : Type*} [DecidableEq ι]
    (hξ : IsCellDriving c ξ ζ μ) (hm : 0 < ωm) (x : ι → ℝ) (j : ι)
    (hxj : 0 < x j) (hx : ∀ i, i ≠ j → x i = 0) (r : ℝ) :
    weightedDensity α ωm μ ξ ζ x r =
      (x j ^ ωm)⁻¹ * areaDensity α ωm μ ξ ζ ((x j ^ ωm)⁻¹ * r) := by
  let _ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  unfold weightedDensity areaDensity
  rw [weightedLaw_eq_single μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x j
    (measurable_area hξ) hm hxj.le (fun _ => ENNReal.toReal_nonneg) hx]
  exact distDensity_map_mul_left (s := x j ^ ωm) (ν := areaLaw α ωm μ ξ ζ)
    (Real.rpow_pos_of_pos hxj ωm) r

lemma tendsto_weightedDensity_single {c : Characteristics} {ωm ωp α L : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Ulam → Path}
    {ζ : Ω → Ulam → ℝ≥0∞} {ι : Type*} [DecidableEq ι]
    (hξ : IsCellDriving c ξ ζ μ) (hm : 0 < ωm) (x : ι → ℝ) (j : ι)
    (hxj : 0 < x j) (hx : ∀ i, i ≠ j → x i = 0)
    (ha : Tendsto (fun u : ℝ => areaDensity α ωm μ ξ ζ u / u ^ (-1 - ωp / ωm))
      atTop (𝓝 L)) :
    Tendsto (fun r : ℝ => r ^ (1 + ωp / ωm) * weightedDensity α ωm μ ξ ζ x r)
      atTop (𝓝 (L * x j ^ ωp)) := by
  have hs : 0 < x j ^ ωm := Real.rpow_pos_of_pos hxj ωm
  have hscaled := tendsto_scaled_tail (a := areaDensity α ωm μ ξ ζ) hs ha
  have heq : L * (x j ^ ωm) ^ (ωp / ωm) = L * x j ^ ωp := by
    rw [← Real.rpow_mul hxj.le]
    congr 2
    field_simp [hm.ne']
  rw [← heq]
  refine hscaled.congr' ?_
  filter_upwards with r
  rw [weightedDensity_eq_single hξ hm x j hxj hx r]

end GrowthFragmentationArea.N12
