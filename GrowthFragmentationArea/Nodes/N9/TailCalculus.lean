/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Tail differentiation and the vanishing tail bound -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GrowthFragmentationArea.N9

theorem hasDerivAt_tail_of_density {ν : Measure ℝ} [IsFiniteMeasure ν] {d : ℝ → ℝ}
    (hν : ν = volume.withDensity (fun r => ENNReal.ofReal (d r)))
    (hd : ∀ r, 0 ≤ d r) (hc : ContinuousOn d (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => (ν (Ioi s)).toReal) (-d r) r := by
  let a := r / 2
  have ha : 0 < a := half_pos hr
  have har : a < r := half_lt_self hr
  have hcmp : (fun s => (ν (Ioi a)).toReal - ∫ x in a..s, d x) =ᶠ[𝓝 r]
      (fun s => (ν (Ioi s)).toReal) := by
    filter_upwards [Ioi_mem_nhds har] with s hs
    have hsplit : Ioc a s ∪ Ioi s = Ioi a := Ioc_union_Ioi_eq_Ioi hs.le
    have hdis : Disjoint (Ioc a s) (Ioi s) := by
      exact disjoint_left.mpr fun _ h h' => h'.not_ge h.2
    have hdd : AEMeasurable d (volume.restrict (Ioc a s)) := by
      exact (hc.mono (show Ioc a s ⊆ Ioi 0 from fun _ ht => ha.trans ht.1)).aemeasurable
        measurableSet_Ioc
    have hmass : (ν (Ioc a s)).toReal = ∫ x in a..s, d x := by
      rw [intervalIntegral.integral_of_le hs.le, hν, withDensity_apply _ measurableSet_Ioc]
      exact (integral_eq_lintegral_of_nonneg_ae (.of_forall hd) hdd.aestronglyMeasurable).symm
    rw [← hsplit, measure_union hdis measurableSet_Ioi, ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _), hmass, add_sub_cancel_left]
  refine ((intervalIntegral.integral_hasDerivAt_right (a := a) (b := r) ?_ ?_ ?_).const_sub
    ((ν (Ioi a)).toReal)).congr_of_eventuallyEq hcmp.symm
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le har.le]
    exact hc.mono fun _ hs => ha.trans_le hs.1
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc r hr
  · exact hc.continuousAt (Ioi_mem_nhds hr)

theorem tendsto_scaled_tail_of_derivative {F G : ℝ → ℝ} {β C : ℝ}
    (hβ : 0 < β) (hG : Antitone G) (hg : ∀ r, 0 ≤ G r)
    (hD : ∀ r > 0, DifferentiableAt ℝ F r)
    (hineq : ∀ r > 0, G r ≤ F r + r / β * deriv F r)
    (hC : Tendsto (fun r => r ^ β * F r) atTop (𝓝 C)) :
    Tendsto (fun r => r ^ β * G r) atTop (𝓝 0) := by
  let H (r : ℝ) := r ^ β * F r
  let k := 1 - (2 : ℝ) ^ (-β)
  have hk : 0 < k := by
    dsimp [k]
    rw [sub_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ)
  have hbound (R : ℝ) (hR : 0 < R) : k * (R ^ β * G R) ≤ H R - H (R / 2) := by
    let J (s : ℝ) := s ^ β * (F s - G R)
    have hJ (s : ℝ) (hs : 0 < s) :
        HasDerivAt J (s ^ (β - 1) * (β * (F s - G R) + s * deriv F s)) s := by
      have hp := Real.hasDerivAt_rpow_const (x := s) (p := β) (Or.inl hs.ne')
      have hh := hp.mul ((hD s hs).hasDerivAt.sub_const (G R))
      have he : s ^ (β - 1) * s = s ^ β := by
        rw [← Real.rpow_add_one hs.ne', sub_add_cancel]
      convert hh using 1
      rw [mul_add, ← mul_assoc (s ^ (β - 1)) s, he]
      ring
    have hmono : MonotoneOn J (Icc (R / 2) R) := by
      have hpos (s : ℝ) (hs : s ∈ Icc (R / 2) R) : 0 < s :=
        (half_pos hR).trans_le hs.1
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun s hs => (hJ s (hpos s hs)).continuousAt.continuousWithinAt)
        (fun s hs => (hJ s (hpos s (interior_subset hs))).differentiableAt.differentiableWithinAt) ?_
      intro s hs
      have hm := interior_subset (s := Icc (R / 2) R) hs
      have hp := hpos s hm
      rw [(hJ s hp).deriv]
      apply mul_nonneg (Real.rpow_nonneg hp.le _)
      have hi := (hG hm.2).trans (hineq s hp)
      have hh := mul_le_mul_of_nonneg_left hi hβ.le
      rw [mul_add, show β * (s / β * deriv F s) = s * deriv F s by field_simp] at hh
      linarith
    have h := hmono (left_mem_Icc.mpr (half_le_self hR.le))
      (right_mem_Icc.mpr (half_le_self hR.le)) (half_le_self hR.le)
    have hp : (R / 2) ^ β = R ^ β * (2 : ℝ) ^ (-β) := by
      rw [Real.div_rpow hR.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
    dsimp [J] at h
    rw [hp] at h
    dsimp [H, k]
    rw [hp]
    linarith only [h, show
      (1 - 2 ^ (-β)) * (R ^ β * G R) =
        R ^ β * G R - R ^ β * 2 ^ (-β) * G R by ring]
  have hdiv : Tendsto (fun r : ℝ => r / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hlim : Tendsto (fun r => (H r - H (r / 2)) / k) atTop (𝓝 0) := by
    simpa only [H, Function.comp_apply, sub_self, zero_div] using
      (hC.sub (hC.comp hdiv)).div_const k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (hg r)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (le_div_iff₀ hk).mpr (by simpa only [mul_comm] using hbound r hr)

end GrowthFragmentationArea.N9
