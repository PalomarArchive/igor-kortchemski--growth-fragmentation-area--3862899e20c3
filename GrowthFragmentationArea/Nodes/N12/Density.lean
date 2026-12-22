/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N12.Split
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Order.Compact

/-! Continuous densities and convolution. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal MeasureTheory Convolution ZeroAtInfty

namespace GrowthFragmentationArea.N12

open GrowthFragmentationArea

lemma distDensity_nonneg (ν : Measure ℝ) [IsFiniteMeasure ν] (r : ℝ) :
    0 ≤ distDensity ν r := by
  apply Monotone.deriv_nonneg (x := r)
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono (Iic_subset_Iic.mpr hab))

lemma continuous_of_density_properties {f : ℝ → ℝ}
    (hfneg : ∀ r ≤ 0, f r = 0) (hfpos : ContinuousOn f (Ioi 0))
    (hfzero : Tendsto f (𝓝[>] 0) (𝓝 0)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have heq : f =ᶠ[𝓝 r] 0 := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      exact hfneg s hs.le
    exact continuousAt_const.congr_of_eventuallyEq heq
  · rw [continuousAt_iff_continuous_left'_right']
    constructor
    · change Tendsto f (𝓝[<] 0) (𝓝 (f 0))
      rw [hfneg 0 le_rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hfneg s hs.le).symm
    · change Tendsto f (𝓝[>] 0) (𝓝 (f 0))
      rwa [hfneg 0 le_rfl]
  · exact hfpos.continuousAt (Ioi_mem_nhds hr)

lemma bddAbove_norm_of_vanishing {f : ℝ → ℝ} (hf : Continuous f)
    (hfneg : ∀ r ≤ 0, f r = 0) (hftop : Tendsto f atTop (𝓝 0)) :
    BddAbove (range fun r => ‖f r‖) := by
  have hbot : Tendsto f atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with r hr
    exact (hfneg r hr).symm
  let F : C₀(ℝ, ℝ) :=
    { toFun := f
      continuous_toFun := hf
      zero_at_infty' := by
        rw [cocompact_eq_atBot_atTop]
        exact hbot.sup hftop }
  change BddAbove (range fun r => ‖F r‖)
  simpa only [ZeroAtInftyContinuousMap.toBCF_apply, Function.comp_def] using
    F.toBCF.bddAbove_range_norm_comp

lemma integrable_of_withDensity_probability {f : ℝ → ℝ} (hf : Measurable f)
    (hfn : ∀ r, 0 ≤ f r)
    (hprob : IsProbabilityMeasure (volume.withDensity fun r => ENNReal.ofReal (f r))) :
    Integrable f := by
  let _ : IsProbabilityMeasure (volume.withDensity fun r => ENNReal.ofReal (f r)) := hprob
  have hi : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.withDensity fun r => ENNReal.ofReal (f r)) := integrable_const 1
  have hi' := (integrable_withDensity_iff hf.ennreal_ofReal
    (Eventually.of_forall fun r => ENNReal.ofReal_lt_top)).mp hi
  simpa [ENNReal.toReal_ofReal (hfn _)] using hi'

lemma ae_eq_of_withDensity_eq {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : volume.withDensity f = volume.withDensity g) : f =ᵐ[volume] g := by
  filter_upwards [Measure.rnDeriv_withDensity volume hf,
    Measure.rnDeriv_withDensity volume hg] with r hfr hgr
  rw [← hfr, ← hgr, h]

lemma distDensity_eq_of_withDensity {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (hν : ν = volume.withDensity fun r => ENNReal.ofReal (f r))
    (hνd : ν = volume.withDensity fun r => ENNReal.ofReal (distDensity ν r))
    (hf : Continuous f) (hfd : Continuous (distDensity ν)) (hfn : ∀ r, 0 ≤ f r) :
    f = distDensity ν := by
  have hmeas : Measurable (fun r => ENNReal.ofReal (distDensity ν r)) :=
    hfd.measurable.ennreal_ofReal
  have hae : (fun r => ENNReal.ofReal (f r)) =ᵐ[volume]
      fun r => ENNReal.ofReal (distDensity ν r) := by
    apply ae_eq_of_withDensity_eq hf.measurable.ennreal_ofReal hmeas
    rw [← hν, ← hνd]
  apply Measure.eq_of_ae_eq (μ := volume) _ hf hfd
  filter_upwards [hae] with r hr
  exact (ENNReal.ofReal_eq_ofReal_iff (hfn r) (distDensity_nonneg ν r)).mp hr

noncomputable def densityConv (f g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t, f t * g (r - t)

lemma densityConv_integrable_integrand {f g : ℝ → ℝ}
    (hbg : BddAbove (range fun r => ‖g r‖)) (hfint : Integrable f)
    (hg : Continuous g) (r : ℝ) : Integrable (fun t => f t * g (r - t)) := by
  have hbg' : BddAbove ((fun i => ‖g i‖) '' ((fun t => r - t) ⁻¹' (univ : Set ℝ))) := by
    simpa only [preimage_univ, image_univ] using hbg
  have h := hbg'.convolutionExistsAt (mul ℝ ℝ) MeasurableSet.univ (subset_univ _)
    hfint.integrableOn hg.aestronglyMeasurable
  rw [ConvolutionExistsAt] at h
  simpa only [mul_apply'] using h

lemma continuous_densityConv {f g : ℝ → ℝ}
    (hbg : BddAbove (range fun r => ‖g r‖)) (hfint : Integrable f)
    (hg : Continuous g) : Continuous (densityConv f g) := by
  have h := hbg.continuous_convolution_right_of_integrable (mul ℝ ℝ) hfint hg
  have heq : (f ⋆[mul ℝ ℝ, volume] g) = densityConv f g := by
    funext r
    rw [convolution_def, densityConv]
    simp only [mul_apply']
  rwa [← heq]

lemma densityConv_nonneg {f g : ℝ → ℝ} (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (r : ℝ) : 0 ≤ densityConv f g r := by
  apply integral_nonneg
  intro t
  exact mul_nonneg (hf t) (hg _)

lemma lconvolution_ofReal_eq_densityConv {f g : ℝ → ℝ}
    (hbg : BddAbove (range fun r => ‖g r‖)) (hfint : Integrable f)
    (hgcont : Continuous g) (hfn : ∀ r, 0 ≤ f r) (hgn : ∀ r, 0 ≤ g r) (r : ℝ) :
    ((fun t => ENNReal.ofReal (f t)) ⋆ₗ[volume] (fun t => ENNReal.ofReal (g t))) r =
      ENNReal.ofReal (densityConv f g r) := by
  rw [lconvolution_def, densityConv]
  have hint := densityConv_integrable_integrand hbg hfint hgcont r
  simp only [neg_add_eq_sub]
  simp_rw [← ENNReal.ofReal_mul (hfn _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · exact Eventually.of_forall fun t => mul_nonneg (hfn t) (hgn _)

lemma conv_withDensity_eq_densityConv {f g : ℝ → ℝ}
    (hbg : BddAbove (range fun r => ‖g r‖)) (hfint : Integrable f)
    (hfcont : Continuous f) (hgcont : Continuous g) (hfn : ∀ r, 0 ≤ f r) (hgn : ∀ r, 0 ≤ g r) :
    (volume.withDensity fun r => ENNReal.ofReal (f r)) ∗
        (volume.withDensity fun r => ENNReal.ofReal (g r)) =
      volume.withDensity fun r => ENNReal.ofReal (densityConv f g r) := by
  rw [MeasureTheory.conv_withDensity_eq_lconvolution]
  · congr 1
    funext r
    exact lconvolution_ofReal_eq_densityConv hbg hfint hgcont hfn hgn r
  · exact hfcont.measurable.ennreal_ofReal
  · exact hgcont.measurable.ennreal_ofReal

lemma distDensity_conv_eq {μ ν : Measure ℝ} [IsFiniteMeasure (μ ∗ ν)] {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun r => ENNReal.ofReal (f r))
    (hν : ν = volume.withDensity fun r => ENNReal.ofReal (g r))
    (hconv : μ ∗ ν = volume.withDensity fun r => ENNReal.ofReal (distDensity (μ ∗ ν) r))
    (hfd : Continuous (distDensity (μ ∗ ν)))
    (hbg : BddAbove (range fun r => ‖g r‖)) (hfint : Integrable f)
    (hfcont : Continuous f) (hgcont : Continuous g)
    (hfn : ∀ r, 0 ≤ f r) (hgn : ∀ r, 0 ≤ g r) :
    distDensity (μ ∗ ν) = densityConv f g := by
  have hμν : μ ∗ ν = volume.withDensity fun r => ENNReal.ofReal (densityConv f g r) := by
    rw [hμ, hν]
    exact conv_withDensity_eq_densityConv hbg hfint hfcont hgcont hfn hgn
  exact (distDensity_eq_of_withDensity hμν hconv
    (continuous_densityConv hbg hfint hgcont) hfd
    (densityConv_nonneg hfn hgn)).symm

end GrowthFragmentationArea.N12
