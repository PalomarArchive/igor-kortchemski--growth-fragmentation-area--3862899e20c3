/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N6.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N6

/-- Integrating a density with a power asymptotic after weighting by the area. -/
theorem tendsto_weightedDensity_tail {a : ℝ → ℝ} {p L : ℝ}
    (hp : 1 < p) (ha : Measurable a) (ha0 : ∀ s, 0 ≤ a s)
    (ht : Tendsto (fun s => a s / s ^ (-1 - p)) atTop (𝓝 L)) :
    Tendsto (fun r : ℝ =>
      ((volume.withDensity fun s => ENNReal.ofReal (s * a s)) (Ioi r)).toReal /
        r ^ (1 - p)) atTop (𝓝 (L / (p - 1))) := by
  let f (s : ℝ) := s * a s
  have hf : Measurable f := measurable_id.mul ha
  have hpos : 0 < p - 1 := sub_pos.mpr hp
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨R, hR⟩ := ht (ε * (p - 1) / 2) (by positivity)
  refine ⟨max 1 R, fun r hr => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hc : ∀ s ∈ Ioi r, |a s / s ^ (-1 - p) - L| < ε * (p - 1) / 2 := by
    intro s hs
    simpa only [Real.dist_eq] using hR s ((le_max_right _ _).trans (hr.trans hs.out.le))
  let d := ε * (p - 1) / 2
  have hb (s : ℝ) (hs : s ∈ Ioi r) :
      (L - d) * s ^ (-p) ≤ f s ∧ f s ≤ (L + d) * s ^ (-p) := by
    have hs0 : 0 < s := hr0.trans hs
    have he : f s = (a s / s ^ (-1 - p)) * s ^ (-p) := by
      rw [show -p = (-1 - p) + 1 by ring, Real.rpow_add hs0, Real.rpow_one]
      field_simp [f, (Real.rpow_pos_of_pos hs0 (-1 - p)).ne']
      ring
    rw [he]
    have h := abs_lt.mp (hc s hs)
    constructor <;> apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs0.le _) <;>
      dsimp only [d] <;> linarith
  have hpow := integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) hr0
  have hi : IntegrableOn f (Ioi r) := by
    refine ((hpow.const_mul (L + d)).mono' hf.aestronglyMeasurable ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr0.trans hs).le (ha0 s))]
    exact (hb s hs).2
  have heq : ((volume.withDensity fun s => ENNReal.ofReal (s * a s)) (Ioi r)).toReal =
      ∫ s in Ioi r, f s := by
    rw [withDensity_apply _ measurableSet_Ioi]
    exact (integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => mul_nonneg (hr0.trans hs).le (ha0 s))
      hi.aestronglyMeasurable).symm
  have hpint : ∫ s : ℝ in Ioi r, s ^ (-p) = r ^ (1 - p) / (p - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -p < -1) hr0,
      show -p + 1 = 1 - p by ring]
    rw [show p - 1 = -(1 - p) by ring, div_neg, neg_div]
  have hlow := setIntegral_mono_on (hpow.const_mul (L - d)) hi measurableSet_Ioi
    (fun s hs => (hb s hs).1)
  have hupp := setIntegral_mono_on hi (hpow.const_mul (L + d)) measurableSet_Ioi
    (fun s hs => (hb s hs).2)
  rw [integral_const_mul, hpint] at hlow hupp
  rw [Real.dist_eq, abs_lt, heq]
  have hrp := Real.rpow_pos_of_pos hr0 (1 - p)
  have hlow' : (L - d) / (p - 1) ≤ (∫ s in Ioi r, f s) / r ^ (1 - p) := by
    apply (le_div_iff₀ hrp).mpr
    convert hlow using 1
    ring
  have hupp' : (∫ s in Ioi r, f s) / r ^ (1 - p) ≤ (L + d) / (p - 1) := by
    apply (div_le_iff₀ hrp).mpr
    convert hupp using 1
    ring
  rw [sub_div] at hlow'
  rw [add_div] at hupp'
  have hd : d / (p - 1) = ε / 2 := by
    dsimp [d]
    field_simp
  rw [hd] at hlow' hupp'
  constructor <;> linarith

end GrowthFragmentationArea.N6
