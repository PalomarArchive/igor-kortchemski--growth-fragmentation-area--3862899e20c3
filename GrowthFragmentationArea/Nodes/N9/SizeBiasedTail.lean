/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The tail of a size-biased law from the original tail -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace GrowthFragmentationArea.N9

theorem tendsto_integral_tail_power {F : ℝ → ℝ} {β C : ℝ}
    (hβ : 0 < β) (hF : Measurable F) (hF0 : ∀ s, 0 ≤ F s)
    (hC : Tendsto (fun s => F s / s ^ (-1 - β)) atTop (𝓝 C)) :
    Tendsto (fun r => r ^ β * (∫ s in Ioi r, F s)) atTop (𝓝 (C / β)) := by
  rw [Metric.tendsto_atTop] at hC ⊢
  intro ε hε
  obtain ⟨R, hR⟩ := hC (ε * β / 2) (by positivity)
  refine ⟨max 1 R, fun r hr => ?_⟩
  let δ := ε * β / 2
  have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hc (s : ℝ) (hs : s ∈ Ioi r) :
      (C - δ) * s ^ (-1 - β) ≤ F s ∧ F s ≤ (C + δ) * s ^ (-1 - β) := by
    have hm := hR s ((le_max_right _ _).trans (hr.trans hs.le))
    rw [Real.dist_eq, abs_lt] at hm
    have hpos := Real.rpow_pos_of_pos (hr0.trans hs) (-1 - β)
    exact ⟨(le_div_iff₀ hpos).mp (by dsimp [δ]; linarith),
      (div_le_iff₀ hpos).mp (by dsimp [δ]; linarith)⟩
  have hpow := integrableOn_Ioi_rpow_of_lt (by linarith : -1 - β < -1) hr0
  have hi : IntegrableOn F (Ioi r) :=
    ((hpow.const_mul (C + δ)).mono' hF.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF0 s)]
        exact (hc s hs).2))
  have hval : ∫ s : ℝ in Ioi r, s ^ (-1 - β) = r ^ (-β) / β := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -1 - β < -1) hr0,
      show -1 - β + 1 = -β by ring, div_neg, neg_div, neg_neg]
  have hl := setIntegral_mono_on (hpow.const_mul (C - δ)) hi measurableSet_Ioi (fun s hs => (hc s hs).1)
  have hu := setIntegral_mono_on hi (hpow.const_mul (C + δ)) measurableSet_Ioi (fun s hs => (hc s hs).2)
  rw [integral_const_mul, hval] at hl hu
  have hp := Real.rpow_pos_of_pos hr0 β
  have hm : r ^ β * (r ^ (-β) / β) = β⁻¹ := by
    rw [Real.rpow_neg hr0.le]
    field_simp
  have hl' := mul_le_mul_of_nonneg_left hl hp.le
  have hu' := mul_le_mul_of_nonneg_left hu hp.le
  rw [mul_left_comm, hm] at hl'
  rw [mul_left_comm (r ^ β), hm] at hu'
  have he : δ * β⁻¹ = ε / 2 := by dsimp [δ]; field_simp
  rw [Real.dist_eq, abs_lt, div_eq_mul_inv]
  constructor <;> linarith only [hl', hu', he, hε]

theorem sizeBiased_tail_eq {ν : Measure ℝ} [IsFiniteMeasure ν] (hi : Integrable id ν)
    {r : ℝ} (hr : 0 < r) :
    ((ν.withDensity (fun s => ENNReal.ofReal s)) (Ioi r)).toReal =
      r * (ν (Ioi r)).toReal + ∫ s in Ioi r, (ν (Ioi s)).toReal := by
  have hnn : ∀ᵐ s ∂ν.restrict (Ioi r), 0 ≤ (s : ℝ) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hs => hr.le.trans hs.le
  have hdiff : Integrable (fun s : ℝ => s - r) (ν.restrict (Ioi r)) :=
    hi.integrableOn.sub (integrable_const _)
  have hdiff₀ : ∀ᵐ s ∂ν.restrict (Ioi r), 0 ≤ s - r :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hs => sub_nonneg.mpr hs.le
  have heq : ∀ t > 0, (ν.restrict (Ioi r)) {s | t < s - r} = ν (Ioi (t + r)) := by
    intro t ht
    have hset : {s | t < s - r} = Ioi (t + r) := by
      ext s
      change t < s - r ↔ t + r < s
      exact lt_sub_iff_add_lt
    rw [hset, Measure.restrict_apply measurableSet_Ioi, inter_eq_left.mpr
      (Ioi_subset_Ioi (le_add_of_nonneg_left ht.le))]
  have hlayer : ∫ s in Ioi r, (s - r) ∂ν = ∫ s in Ioi r, (ν (Ioi s)).toReal := by
    rw [hdiff.integral_eq_integral_meas_lt hdiff₀]
    have hx : (∫ t in Ioi (0 : ℝ), ((ν.restrict (Ioi r)) {s | t < s - r}).toReal) =
        ∫ t in Ioi (0 : ℝ), (ν (Ioi (t + r))).toReal :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [heq t ht])
    simp only [measureReal_def]
    rw [hx]
    let g (t : ℝ) := t + r
    let F (t : ℝ) := (ν (Ioi t)).toReal
    have hg : MeasurePreserving g volume volume := measurePreserving_add_right volume r
    have hF : Measurable F :=
      (show Antitone F from fun _ _ hst => ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Ioi_subset_Ioi hst))).measurable
    have hm := setIntegral_map (μ := volume) (g := g) (f := F)
      (measurableSet_Ioi (a := r)) hF.aestronglyMeasurable hg.measurable.aemeasurable
    have hpre : g ⁻¹' Ioi r = Ioi (0 : ℝ) := by
      ext t
      change r < t + r ↔ 0 < t
      simpa only [zero_add] using
        (add_lt_add_iff_right r : (0 : ℝ) + r < t + r ↔ 0 < t)
    rw [hg.map_eq, hpre] at hm
    exact hm.symm
  rw [withDensity_apply _ measurableSet_Ioi, ← integral_eq_lintegral_of_nonneg_ae hnn
    measurable_id.aestronglyMeasurable, ← hlayer]
  have hi' : IntegrableOn (fun s : ℝ => s) (Ioi r) ν := hi.integrableOn
  rw [integral_sub hi' (integrable_const _), integral_const]
  simp only [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
  ring

end GrowthFragmentationArea.N9
