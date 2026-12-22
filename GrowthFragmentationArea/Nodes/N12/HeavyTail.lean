/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N12.Density
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.LiminfLimsup

/-! Analytic reductions for heavy-tailed convolutions. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal NNReal MeasureTheory Convolution ZeroAtInfty

namespace GrowthFragmentationArea.N12

lemma densityConv_eq_interval {f g : ℝ → ℝ}
    (hf : ∀ r ≤ 0, f r = 0) (hg : ∀ r ≤ 0, g r = 0) (r : ℝ) :
    densityConv f g r = ∫ t in (0 : ℝ)..r, f t * g (r - t) := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro t ht
  simp only [Function.mem_support, ne_eq] at ht
  constructor
  · by_contra ht0
    have ht0' : t ≤ 0 := le_of_not_gt ht0
    exact ht (by rw [hf t ht0', zero_mul])
  · by_contra htr
    have hrt : r - t ≤ 0 := sub_nonpos.mpr (le_of_lt (lt_of_not_ge htr))
    exact ht (by rw [hg (r - t) hrt, mul_zero])

lemma densityConv_eq_add_interval {f g : ℝ → ℝ}
    (hfneg : ∀ r ≤ 0, f r = 0) (hgneg : ∀ r ≤ 0, g r = 0)
    (hbg : BddAbove (range fun r => ‖g r‖)) (hfint : Integrable f)
    (hgcont : Continuous g) (r : ℝ) :
    densityConv f g r = (∫ t in (0 : ℝ)..(r / 2), f t * g (r - t)) +
      ∫ t in (r / 2)..r, f t * g (r - t) := by
  rw [densityConv_eq_interval hfneg hgneg]
  have hint := densityConv_integrable_integrand hbg hfint hgcont r
  exact (intervalIntegral.integral_add_adjacent_intervals
    hint.intervalIntegrable hint.intervalIntegrable).symm

lemma interval_comp_sub {f g : ℝ → ℝ} (r : ℝ) :
    (∫ t in (r / 2)..r, f t * g (r - t)) =
      ∫ t in (0 : ℝ)..(r / 2), f (r - t) * g t := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun t => f (r - t) * g t) r (a := r / 2) (b := r)
  simpa only [sub_sub_cancel, sub_self, zero_sub, sub_zero, sub_half] using h


lemma rpow_mul_neg (x p : ℝ) (hx : 0 < x) : x ^ p * x ^ (-p) = 1 := by
  rw [← Real.rpow_add hx]
  simp

lemma rpow_neg_mul (x p : ℝ) (hx : 0 < x) : x ^ (-p) * x ^ p = 1 := by
  rw [mul_comm, rpow_mul_neg x p hx]

lemma scaled_rpow_cancel (x p v : ℝ) (hx : 0 < x) : x ^ p * v * x ^ (-p) = v := by
  calc
    _ = (x ^ p * x ^ (-p)) * v := by ring
    _ = v := by rw [rpow_mul_neg x p hx, one_mul]

lemma tendsto_of_scaled_rpow {f : ℝ → ℝ} {q A : ℝ} (hq : 0 < q)
    (hf : Tendsto (fun r => r ^ q * f r) atTop (𝓝 A)) : Tendsto f atTop (𝓝 0) := by
  have hpow : Tendsto (fun r : ℝ => r ^ (-q)) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop hq
  have h := hf.mul hpow
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact scaled_rpow_cancel r q (f r) hr

lemma interval_tail_bounds {f g : ℝ → ℝ} (hfint : Integrable f)
    (hfcont : Continuous f) (hgcont : Continuous g) (hfn : ∀ r, 0 ≤ f r)
    (hgn : ∀ r, 0 ≤ g r) {q B ε δ : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hg : Tendsto (fun r => r ^ q * g r) atTop (𝓝 B)) :
    ∀ᶠ r : ℝ in atTop,
      (B - ε) * (∫ t in (0 : ℝ)..(δ * r), f t) ≤
          r ^ q * (∫ t in (0 : ℝ)..(δ * r), f t * g (r - t)) ∧
        r ^ q * (∫ t in (0 : ℝ)..(δ * r), f t * g (r - t)) ≤
          (B + ε) * (1 - δ) ^ (-q) * (∫ t in (0 : ℝ)..(δ * r), f t) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((tendsto_order.1 hg).1 (B - ε) (sub_lt_self _ hε)).and
      ((tendsto_order.1 hg).2 (B + ε) (lt_add_of_pos_right _ hε)))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (N / (1 - δ))] with r hr hrN
  have hδr : 0 ≤ δ * r := mul_nonneg hδ.le hr.le
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hNr : N ≤ (1 - δ) * r := by
    rw [div_le_iff₀ h1δ] at hrN
    simpa [mul_comm] using hrN
  have hint : IntervalIntegrable (fun t => f t * g (r - t)) volume 0 (δ * r) :=
    (hfcont.intervalIntegrable 0 (δ * r)).mul_continuousOn
      (hgcont.comp (continuous_const.sub continuous_id)).continuousOn
  have hfi : IntervalIntegrable f volume 0 (δ * r) := hfint.intervalIntegrable
  have htail : ∀ t ∈ Icc (0 : ℝ) (δ * r),
      B - ε ≤ (r - t) ^ q * g (r - t) ∧ (r - t) ^ q * g (r - t) ≤ B + ε := by
    intro t ht
    have htr : (1 - δ) * r ≤ r - t := by
      rw [sub_mul, one_mul]
      exact sub_le_sub_left ht.2 r
    exact ⟨(hN (r - t) (hNr.trans htr)).1.le, (hN (r - t) (hNr.trans htr)).2.le⟩
  have hpoint_lower : ∀ t ∈ Icc (0 : ℝ) (δ * r),
      (B - ε) * r ^ (-q) * f t ≤ f t * g (r - t) := by
    intro t ht
    have htr : 0 < r - t := by
      apply lt_of_lt_of_le (mul_pos h1δ hr)
      rw [sub_mul, one_mul]
      exact sub_le_sub_left ht.2 r
    have hpow : r ^ (-q) ≤ (r - t) ^ (-q) := by
      apply Real.rpow_le_rpow_of_nonpos htr (sub_le_self r ht.1) (neg_nonpos.mpr hq.le)
    have hid : (r - t) ^ q * g (r - t) * (r - t) ^ (-q) = g (r - t) :=
      scaled_rpow_cancel _ _ _ htr
    calc
      (B - ε) * r ^ (-q) * f t ≤ ((r - t) ^ q * g (r - t)) * r ^ (-q) * f t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (htail t ht).1 (Real.rpow_nonneg hr.le _))
          (hfn t)
      _ ≤ ((r - t) ^ q * g (r - t)) * (r - t) ^ (-q) * f t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (Real.rpow_nonneg htr.le _) (hgn _))) (hfn t)
      _ = f t * g (r - t) := by rw [hid]; ring
  have hpoint_upper : ∀ t ∈ Icc (0 : ℝ) (δ * r),
      f t * g (r - t) ≤ (B + ε) * (1 - δ) ^ (-q) * r ^ (-q) * f t := by
    intro t ht
    have htr : 0 < r - t := by
      have hle : (1 - δ) * r ≤ r - t := by
        rw [sub_mul, one_mul]
        exact sub_le_sub_left ht.2 r
      exact lt_of_lt_of_le (mul_pos h1δ hr) hle
    have hpow : (r - t) ^ (-q) ≤ ((1 - δ) * r) ^ (-q) := by
      apply Real.rpow_le_rpow_of_nonpos (mul_pos h1δ hr)
      · rw [sub_mul, one_mul]
        exact sub_le_sub_left ht.2 r
      · exact neg_nonpos.mpr hq.le
    have hid : (r - t) ^ q * g (r - t) * (r - t) ^ (-q) = g (r - t) :=
      scaled_rpow_cancel _ _ _ htr
    rw [Real.mul_rpow h1δ.le hr.le] at hpow
    calc
      f t * g (r - t) = ((r - t) ^ q * g (r - t)) * (r - t) ^ (-q) * f t := by
        rw [hid]; ring
      _ ≤ (B + ε) * ((1 - δ) ^ (-q) * r ^ (-q)) * f t := by
        have hmul : ((r - t) ^ q * g (r - t)) * (r - t) ^ (-q) ≤
            (B + ε) * ((1 - δ) ^ (-q) * r ^ (-q)) := by
          calc
            _ ≤ (B + ε) * (r - t) ^ (-q) :=
              mul_le_mul_of_nonneg_right (htail t ht).2 (Real.rpow_nonneg htr.le _)
            _ ≤ _ := by
              have hB : 0 ≤ B + ε := le_trans
                (mul_nonneg (Real.rpow_nonneg htr.le _) (hgn _)) (htail t ht).2
              gcongr
        exact mul_le_mul_of_nonneg_right hmul (hfn t)
      _ = (B + ε) * (1 - δ) ^ (-q) * r ^ (-q) * f t := by ring
  rw [show (B - ε) * (∫ t in (0 : ℝ)..(δ * r), f t) =
      r ^ q * (∫ t in (0 : ℝ)..(δ * r), (B - ε) * r ^ (-q) * f t) by
    simp only [intervalIntegral.integral_const_mul]
    calc
      _ = (r ^ q * r ^ (-q)) * (B - ε) * (∫ t in (0 : ℝ)..(δ * r), f t) := by
        rw [rpow_mul_neg r q hr, one_mul]
      _ = _ := by ring]
  rw [show (B + ε) * (1 - δ) ^ (-q) * (∫ t in (0 : ℝ)..(δ * r), f t) =
      r ^ q * (∫ t in (0 : ℝ)..(δ * r),
        (B + ε) * (1 - δ) ^ (-q) * r ^ (-q) * f t) by
    simp only [intervalIntegral.integral_const_mul]
    calc
      _ = (r ^ q * r ^ (-q)) * ((B + ε) * (1 - δ) ^ (-q)) *
          (∫ t in (0 : ℝ)..(δ * r), f t) := by rw [rpow_mul_neg r q hr, one_mul]
      _ = _ := by ring]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le q)
  · exact intervalIntegral.integral_mono_on hδr
      (hfi.const_mul _) hint hpoint_lower
  · exact intervalIntegral.integral_mono_on hδr hint
      (hfi.const_mul _) hpoint_upper


lemma densityConv_eq_three_intervals {f g : ℝ → ℝ}
    (hfneg : ∀ r ≤ 0, f r = 0) (hgneg : ∀ r ≤ 0, g r = 0)
    (hfcont : Continuous f) (hgcont : Continuous g) (δ r : ℝ) :
    densityConv f g r =
      (∫ t in (0 : ℝ)..(δ * r), f t * g (r - t)) +
      (∫ t in (δ * r)..((1 - δ) * r), f t * g (r - t)) +
      ∫ t in ((1 - δ) * r)..r, f t * g (r - t) := by
  rw [densityConv_eq_interval hfneg hgneg]
  have hint (a b : ℝ) : IntervalIntegrable (fun t => f t * g (r - t)) volume a b :=
    (hfcont.intervalIntegrable a b).mul_continuousOn
      (hgcont.comp (continuous_const.sub continuous_id)).continuousOn
  calc
    _ = (∫ t in (0 : ℝ)..(δ * r), f t * g (r - t)) +
        ∫ t in (δ * r)..r, f t * g (r - t) :=
      (intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)).symm
    _ = _ := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint (δ * r) ((1 - δ) * r)) (hint ((1 - δ) * r) r)
      rw [← hsplit]
      ring

lemma interval_comp_sub_right {f g : ℝ → ℝ} (δ r : ℝ) :
    (∫ t in ((1 - δ) * r)..r, f t * g (r - t)) =
      ∫ t in (0 : ℝ)..(δ * r), f (r - t) * g t := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun t => f (r - t) * g t) r (a := (1 - δ) * r) (b := r)
  have he : r - (1 - δ) * r = δ * r := by ring
  simpa only [sub_sub_cancel, sub_self, zero_sub, he] using h

lemma middle_interval_bound {f g : ℝ → ℝ}
    (hfcont : Continuous f) (hgcont : Continuous g) (hfn : ∀ r, 0 ≤ f r)
    (hgn : ∀ r, 0 ≤ g r) {κ A B δ : ℝ} (hκ : 0 < κ)
    (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hf : Tendsto (fun r => r ^ (1 + κ) * f r) atTop (𝓝 A))
    (hg : Tendsto (fun r => r ^ (1 + κ) * g r) atTop (𝓝 B)) :
    ∀ᶠ r : ℝ in atTop,
      r ^ (1 + κ) * (∫ t in (δ * r)..((1 - δ) * r), f t * g (r - t)) ≤
        (A + 1) * (B + 1) * (1 - 2 * δ) * δ ^ (-2 * (1 + κ)) * r ^ (-κ) := by
  obtain ⟨Nf, hNf⟩ := eventually_atTop.1 ((tendsto_order.1 hf).2 (A + 1) (lt_add_one A))
  obtain ⟨Ng, hNg⟩ := eventually_atTop.1 ((tendsto_order.1 hg).2 (B + 1) (lt_add_one B))
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (max Nf Ng / δ)] with r hr hrN
  have hδr : 0 < δ * r := mul_pos hδ hr
  have hNr : max Nf Ng ≤ δ * r := by
    rw [div_le_iff₀ hδ] at hrN
    simpa [mul_comm] using hrN
  have hδ1' : δ < 1 := hδ1.trans (by norm_num)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1'
  have h12δ : 0 < 1 - 2 * δ := sub_pos.mpr (by linarith)
  have hab : δ * r ≤ (1 - δ) * r := by nlinarith
  have hpoint : ∀ t ∈ Icc (δ * r) ((1 - δ) * r),
      f t * g (r - t) ≤ (A + 1) * (B + 1) *
        ((δ * r) ^ (-(1 + κ)) * (δ * r) ^ (-(1 + κ))) := by
    intro t ht
    have hNt : Nf ≤ t := (le_max_left _ _).trans (hNr.trans ht.1)
    have hrt : δ * r ≤ r - t := by
      simpa only [sub_mul, one_mul, sub_sub_cancel] using sub_le_sub_left ht.2 r
    have hNrt : Ng ≤ r - t := (le_max_right _ _).trans (hNr.trans hrt)
    have ht0 : 0 < t := hδr.trans_le ht.1
    have hrt0 : 0 < r - t := hδr.trans_le hrt
    have hft : f t ≤ (A + 1) * t ^ (-(1 + κ)) := by
      have h := (hNf t hNt).le
      calc
        f t = (t ^ (1 + κ) * f t) * t ^ (-(1 + κ)) := by
          rw [scaled_rpow_cancel _ _ _ ht0]
        _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg ht0.le _)
    have hgrt : g (r - t) ≤ (B + 1) * (r - t) ^ (-(1 + κ)) := by
      have h := (hNg (r - t) hNrt).le
      calc
        g (r - t) = ((r - t) ^ (1 + κ) * g (r - t)) * (r - t) ^ (-(1 + κ)) := by
          rw [scaled_rpow_cancel _ _ _ hrt0]
        _ ≤ _ := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hrt0.le _)
    have hpt : t ^ (-(1 + κ)) ≤ (δ * r) ^ (-(1 + κ)) :=
      Real.rpow_le_rpow_of_nonpos hδr ht.1 (neg_nonpos.mpr (by positivity))
    have hprt : (r - t) ^ (-(1 + κ)) ≤ (δ * r) ^ (-(1 + κ)) :=
      Real.rpow_le_rpow_of_nonpos hδr hrt (neg_nonpos.mpr (by positivity))
    have hA : 0 ≤ A + 1 :=
      (mul_nonneg (Real.rpow_nonneg ht0.le _) (hfn t)).trans (hNf t hNt).le
    have hB : 0 ≤ B + 1 :=
      (mul_nonneg (Real.rpow_nonneg hrt0.le _) (hgn (r - t))).trans (hNg (r - t) hNrt).le
    calc
      f t * g (r - t) ≤ ((A + 1) * t ^ (-(1 + κ))) *
          ((B + 1) * (r - t) ^ (-(1 + κ))) :=
        mul_le_mul hft hgrt (hgn _) (mul_nonneg hA (Real.rpow_nonneg ht0.le _))
      _ ≤ ((A + 1) * (δ * r) ^ (-(1 + κ))) *
          ((B + 1) * (δ * r) ^ (-(1 + κ))) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hpt hA)
          (mul_le_mul_of_nonneg_left hprt hB)
          (mul_nonneg hB (Real.rpow_nonneg hrt0.le _))
          (mul_nonneg hA (Real.rpow_nonneg hδr.le _))
      _ = _ := by ring
  have hint : IntervalIntegrable (fun t => f t * g (r - t)) volume (δ * r) ((1 - δ) * r) :=
    (hfcont.intervalIntegrable _ _).mul_continuousOn
      (hgcont.comp (continuous_const.sub continuous_id)).continuousOn
  have hconst : IntervalIntegrable
      (fun _ : ℝ => (A + 1) * (B + 1) *
        ((δ * r) ^ (-(1 + κ)) * (δ * r) ^ (-(1 + κ)))) volume (δ * r) ((1 - δ) * r) :=
    intervalIntegrable_const
  have hi := intervalIntegral.integral_mono_on hab hint hconst hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  have hmul := mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hr.le (1 + κ))
  apply hmul.trans_eq
  have hδpow : (δ * r) ^ (-(1 + κ)) * (δ * r) ^ (-(1 + κ)) =
      δ ^ (-2 * (1 + κ)) * r ^ (-2 * (1 + κ)) := by
    rw [Real.mul_rpow hδ.le hr.le]
    have hd : δ ^ (-(1 + κ)) * δ ^ (-(1 + κ)) = δ ^ (-(1 + κ) + -(1 + κ)) :=
      (Real.rpow_add hδ _ _).symm
    have hr' : r ^ (-(1 + κ)) * r ^ (-(1 + κ)) = r ^ (-(1 + κ) + -(1 + κ)) :=
      (Real.rpow_add hr _ _).symm
    calc
      _ = (δ ^ (-(1 + κ)) * δ ^ (-(1 + κ))) *
          (r ^ (-(1 + κ)) * r ^ (-(1 + κ))) := by ring
      _ = δ ^ (-(1 + κ) + -(1 + κ)) * r ^ (-(1 + κ) + -(1 + κ)) := by rw [hd, hr']
      _ = _ := by congr 2 <;> ring
  have hrpow : r ^ (1 + κ) * r * r ^ (-2 * (1 + κ)) = r ^ (-κ) := by
    have h1 : r ^ (1 + κ) * r = r ^ ((1 + κ) + 1) := by
      calc
        _ = r ^ (1 + κ) * r ^ (1 : ℝ) := by simp only [Real.rpow_one]
        _ = _ := (Real.rpow_add hr _ _).symm
    calc
      _ = r ^ ((1 + κ) + 1) * r ^ (-2 * (1 + κ)) := by rw [h1]
      _ = r ^ (((1 + κ) + 1) + (-2 * (1 + κ))) := (Real.rpow_add hr _ _).symm
      _ = _ := by congr 1; ring
  rw [hδpow]
  calc
    _ = (A + 1) * (B + 1) * (1 - 2 * δ) * δ ^ (-2 * (1 + κ)) *
        (r ^ (1 + κ) * r * r ^ (-2 * (1 + κ))) := by ring
    _ = _ := by rw [hrpow]


lemma tendsto_partial_integral {f : ℝ → ℝ} (hfneg : ∀ r ≤ 0, f r = 0)
    (hfint : Integrable f) (hfone : ∫ r, f r = 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun r => ∫ t in (0 : ℝ)..(δ * r), f t) atTop (𝓝 1) := by
  have hI : (∫ r in Ioi (0 : ℝ), f r) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hfone]
    exact fun r hr => hfneg r (le_of_not_gt hr)
  rw [← hI]
  exact intervalIntegral_tendsto_integral_Ioi 0 hfint.integrableOn
    ((tendsto_const_mul_atTop_of_pos hδ).2 tendsto_id)

lemma scaled_densityConv_eq_three {f g : ℝ → ℝ}
    (hfneg : ∀ r ≤ 0, f r = 0) (hgneg : ∀ r ≤ 0, g r = 0)
    (hfcont : Continuous f) (hgcont : Continuous g) (q δ r : ℝ) :
    r ^ q * densityConv f g r =
      r ^ q * (∫ t in (0 : ℝ)..(δ * r), f t * g (r - t)) +
      r ^ q * (∫ t in (δ * r)..((1 - δ) * r), f t * g (r - t)) +
      r ^ q * (∫ t in (0 : ℝ)..(δ * r), f (r - t) * g t) := by
  rw [densityConv_eq_three_intervals hfneg hgneg hfcont hgcont,
    interval_comp_sub_right]
  ring

lemma scaled_densityConv_lower_bound {f g : ℝ → ℝ}
    (hfneg : ∀ r ≤ 0, f r = 0) (hgneg : ∀ r ≤ 0, g r = 0)
    (hfint : Integrable f) (hgint : Integrable g)
    (hfcont : Continuous f) (hgcont : Continuous g) (hfn : ∀ r, 0 ≤ f r)
    (hgn : ∀ r, 0 ≤ g r) {κ A B ε δ : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hf : Tendsto (fun r => r ^ (1 + κ) * f r) atTop (𝓝 A))
    (hg : Tendsto (fun r => r ^ (1 + κ) * g r) atTop (𝓝 B)) :
    ∀ᶠ r : ℝ in atTop,
      (B - ε) * (∫ t in (0 : ℝ)..(δ * r), f t) +
          (A - ε) * (∫ t in (0 : ℝ)..(δ * r), g t) ≤
        r ^ (1 + κ) * densityConv f g r := by
  filter_upwards [interval_tail_bounds hfint hfcont hgcont hfn hgn (by positivity) hε hδ
      (hδ1.trans (by norm_num)) hg,
    interval_tail_bounds hgint hgcont hfcont hgn hfn (by positivity) hε hδ
      (hδ1.trans (by norm_num)) hf,
    eventually_gt_atTop (0 : ℝ)] with r hleft hright hr
  rw [scaled_densityConv_eq_three hfneg hgneg hfcont hgcont (1 + κ) δ r]
  have hab : δ * r ≤ (1 - δ) * r := by nlinarith
  have hmid : 0 ≤ r ^ (1 + κ) *
      ∫ t in (δ * r)..((1 - δ) * r), f t * g (r - t) := by
    apply mul_nonneg (Real.rpow_nonneg hr.le _)
    exact intervalIntegral.integral_nonneg hab fun t _ => mul_nonneg (hfn _) (hgn _)
  simp only [mul_comm] at hright hmid ⊢
  linarith [hleft.1, hright.1]

lemma scaled_densityConv_upper_bound {f g : ℝ → ℝ}
    (hfneg : ∀ r ≤ 0, f r = 0) (hgneg : ∀ r ≤ 0, g r = 0)
    (hfint : Integrable f) (hgint : Integrable g)
    (hfcont : Continuous f) (hgcont : Continuous g) (hfn : ∀ r, 0 ≤ f r)
    (hgn : ∀ r, 0 ≤ g r) {κ A B ε δ : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hf : Tendsto (fun r => r ^ (1 + κ) * f r) atTop (𝓝 A))
    (hg : Tendsto (fun r => r ^ (1 + κ) * g r) atTop (𝓝 B)) :
    ∀ᶠ r : ℝ in atTop,
      r ^ (1 + κ) * densityConv f g r ≤
        (B + ε) * (1 - δ) ^ (-(1 + κ)) * (∫ t in (0 : ℝ)..(δ * r), f t) +
        (A + ε) * (1 - δ) ^ (-(1 + κ)) * (∫ t in (0 : ℝ)..(δ * r), g t) +
        (A + 1) * (B + 1) * (1 - 2 * δ) * δ ^ (-2 * (1 + κ)) * r ^ (-κ) := by
  filter_upwards [interval_tail_bounds hfint hfcont hgcont hfn hgn (by positivity) hε hδ
      (hδ1.trans (by norm_num)) hg,
    interval_tail_bounds hgint hgcont hfcont hgn hfn (by positivity) hε hδ
      (hδ1.trans (by norm_num)) hf,
    middle_interval_bound hfcont hgcont hfn hgn hκ hδ hδ1 hf hg] with r hleft hright hmid
  rw [scaled_densityConv_eq_three hfneg hgneg hfcont hgcont (1 + κ) δ r]
  simp only [mul_comm] at hright hmid ⊢
  linarith [hleft.2, hright.2]


lemma tendsto_scaled_densityConv {f g : ℝ → ℝ}
    (hfneg : ∀ r ≤ 0, f r = 0) (hgneg : ∀ r ≤ 0, g r = 0)
    (hfint : Integrable f) (hgint : Integrable g)
    (hfone : ∫ r, f r = 1) (hgone : ∫ r, g r = 1)
    (hfcont : Continuous f) (hgcont : Continuous g) (hfn : ∀ r, 0 ≤ f r)
    (hgn : ∀ r, 0 ≤ g r) {κ A B : ℝ} (hκ : 0 < κ)
    (hf : Tendsto (fun r => r ^ (1 + κ) * f r) atTop (𝓝 A))
    (hg : Tendsto (fun r => r ^ (1 + κ) * g r) atTop (𝓝 B)) :
    Tendsto (fun r => r ^ (1 + κ) * densityConv f g r) atTop (𝓝 (A + B)) := by
  let H : ℝ → ℝ := fun r => r ^ (1 + κ) * densityConv f g r
  change Tendsto H atTop (𝓝 (A + B))
  have hHnonneg : ∀ᶠ r : ℝ in atTop, 0 ≤ H r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (densityConv_nonneg hfn hgn r)
  have hHbelow : atTop.IsBoundedUnder (· ≥ ·) H :=
    isBoundedUnder_of_eventually_ge hHnonneg
  have hupper : ∀ a : ℝ, A + B < a → ∀ᶠ r in atTop, H r ≤ a := by
    intro a ha
    let ε : ℝ := (a - A - B) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    let D : ℝ := A + B + 2 * ε
    have hDa : D < a := by dsimp [D, ε]; linarith
    have hcont : Tendsto (fun δ : ℝ => D * (1 - δ) ^ (-(1 + κ))) (𝓝[>] 0) (𝓝 D) := by
      have hc : ContinuousAt (fun δ : ℝ => D * (1 - δ) ^ (-(1 + κ))) 0 :=
        continuousAt_const.mul
          ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num)))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 / 2 :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hδ, hδ1, hδa⟩ :=
      (hpos.and (hsmall.and ((tendsto_order.1 hcont).2 a hDa))).exists
    have hIf := tendsto_partial_integral hfneg hfint hfone hδ
    have hIg := tendsto_partial_integral hgneg hgint hgone hδ
    have hpow := tendsto_rpow_neg_atTop hκ
    have hU : Tendsto (fun r : ℝ =>
        (B + ε) * (1 - δ) ^ (-(1 + κ)) * (∫ t in (0 : ℝ)..(δ * r), f t) +
        (A + ε) * (1 - δ) ^ (-(1 + κ)) * (∫ t in (0 : ℝ)..(δ * r), g t) +
        (A + 1) * (B + 1) * (1 - 2 * δ) * δ ^ (-2 * (1 + κ)) * r ^ (-κ)) atTop
        (𝓝 (D * (1 - δ) ^ (-(1 + κ)))) := by
      have h := ((hIf.const_mul ((B + ε) * (1 - δ) ^ (-(1 + κ)))).add
        (hIg.const_mul ((A + ε) * (1 - δ) ^ (-(1 + κ))))).add
        (hpow.const_mul ((A + 1) * (B + 1) * (1 - 2 * δ) * δ ^ (-2 * (1 + κ))))
      simp only [mul_one, mul_zero, add_zero] at h
      convert h using 1
      dsimp [D]
      ring
    filter_upwards [scaled_densityConv_upper_bound hfneg hgneg hfint hgint hfcont hgcont
      hfn hgn hκ hε hδ hδ1 hf hg, (tendsto_order.1 hU).2 a hδa] with r hr hra
    exact hr.trans hra.le
  have hHabove : atTop.IsBoundedUnder (· ≤ ·) H :=
    isBoundedUnder_of_eventually_le (hupper (A + B + 1) (lt_add_one _))
  have hlower : ∀ c : ℝ, c < A + B → ∀ᶠ r in atTop, c ≤ H r := by
    intro c hc
    let ε : ℝ := (A + B - c) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    let δ : ℝ := 1 / 4
    have hδ : 0 < δ := by norm_num [δ]
    have hδ1 : δ < 1 / 2 := by norm_num [δ]
    have hIf := tendsto_partial_integral hfneg hfint hfone hδ
    have hIg := tendsto_partial_integral hgneg hgint hgone hδ
    have hL : Tendsto (fun r : ℝ =>
        (B - ε) * (∫ t in (0 : ℝ)..(δ * r), f t) +
        (A - ε) * (∫ t in (0 : ℝ)..(δ * r), g t)) atTop
        (𝓝 (A + B - 2 * ε)) := by
      have h := (hIf.const_mul (B - ε)).add (hIg.const_mul (A - ε))
      simp only [mul_one] at h
      convert h using 1; ring
    have hcL : c < A + B - 2 * ε := by dsimp [ε]; linarith
    filter_upwards [scaled_densityConv_lower_bound hfneg hgneg hfint hgint hfcont hgcont
      hfn hgn hκ hε hδ hδ1 hf hg, (tendsto_order.1 hL).1 _ hcL] with r hr hcr
    exact hcr.le.trans hr
  have hinf : A + B ≤ liminf H atTop := by
    apply le_of_forall_lt_imp_le_of_dense
    intro c hc
    exact le_liminf_of_le hHabove.isCoboundedUnder_ge (hlower c hc)
  have hsup : limsup H atTop ≤ A + B := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro a ha
    exact limsup_le_of_le hHbelow.isCoboundedUnder_le (hupper a ha)
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup hHabove hHbelow

end GrowthFragmentationArea.N12
