/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N12.FiniteSupport

/-! Finite-prefix splits and lower bounds for weighted density tails. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal MeasureTheory Convolution ZeroAtInfty

namespace GrowthFragmentationArea.N12

open GrowthFragmentationArea
open GrowthFragmentationMartingales

lemma weightedSum_indicator_eq_subtype {ι : Type*} [DecidableEq ι] (m : ℝ)
    (x z : ι → ℝ) (J : Set ι) [DecidablePred (· ∈ J)] (hm : 0 < m) :
    weightedSum m (J.indicator x) z =
      weightedSum m (fun i : J => x i) (fun i => z i) := by
  unfold weightedSum
  let F : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (x i ^ m) * ENNReal.ofReal (z i)
  change (∑' i, ENNReal.ofReal (J.indicator x i ^ m) * ENNReal.ofReal (z i)).toReal =
    (∑' i : J, F i).toReal
  congr 1
  calc
    _ = ∑' i, J.indicator F i := by
      apply tsum_congr
      intro i
      by_cases hi : i ∈ J <;> simp [F, Set.indicator, hi, Real.zero_rpow hm.ne']
    _ = _ := (tsum_subtype (s := J) (f := F)).symm

lemma weightedSum_eq_add_indicators {ι : Type*} [DecidableEq ι] (m : ℝ)
    (x z : ι → ℝ) (J : Set ι) [DecidablePred (· ∈ J)] (hm : 0 < m)
    (hfin : (∑' i, ENNReal.ofReal (x i ^ m) * ENNReal.ofReal (z i)) ≠ ∞) :
    weightedSum m x z = weightedSum m (J.indicator x) z + weightedSum m (Jᶜ.indicator x) z := by
  let F : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (x i ^ m) * ENNReal.ofReal (z i)
  let FJ : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (J.indicator x i ^ m) * ENNReal.ofReal (z i)
  let FK : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (Jᶜ.indicator x i ^ m) * ENNReal.ofReal (z i)
  have hpoint (i : ι) : F i = FJ i + FK i := by
    by_cases hi : i ∈ J <;> simp [F, FJ, FK, Set.indicator, hi, Real.zero_rpow hm.ne']
  have hsum : (∑' i, F i) = (∑' i, FJ i) + ∑' i, FK i := by
    simp_rw [hpoint]
    exact ENNReal.tsum_add
  have hJ : (∑' i, FJ i) ≠ ∞ := by
    apply ne_top_of_le_ne_top hfin
    rw [hsum]
    exact le_add_right le_rfl
  have hK : (∑' i, FK i) ≠ ∞ := by
    apply ne_top_of_le_ne_top hfin
    rw [hsum]
    exact le_add_left le_rfl
  unfold weightedSum
  change (∑' i, F i).toReal = (∑' i, FJ i).toReal + (∑' i, FK i).toReal
  rw [hsum, ENNReal.toReal_add hJ hK]

lemma weightedLaw_eq_conv_indicator {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ) (m : ℝ) (x : ℕ → ℝ)
    (J : Finset ℕ) (hA : Measurable A) (hm : 0 < m)
    (hfin : ∀ᵐ w : ℕ → Ω ∂(Measure.infinitePi fun _ : ℕ => μ),
      (∑' i, ENNReal.ofReal (x i ^ m) * ENNReal.ofReal (A (w i))) ≠ ∞) :
    weightedLaw μ A m x = weightedLaw μ A m ((J : Set ℕ).indicator x) ∗
      weightedLaw μ A m (((J : Set ℕ)ᶜ).indicator x) := by
  let P : Measure (ℕ → Ω) := Measure.infinitePi fun _ : ℕ => μ
  let X : (ℕ → Ω) → ℝ := fun w => weightedSum m ((J : Set ℕ).indicator x) (fun i => A (w i))
  let Y : (ℕ → Ω) → ℝ := fun w => weightedSum m (((J : Set ℕ)ᶜ).indicator x) (fun i => A (w i))
  have hX : Measurable X := (measurable_weightedSum m _).comp
    (measurable_pi_iff.mpr fun i => hA.comp (measurable_pi_apply i))
  have hY : Measurable Y := (measurable_weightedSum m _).comp
    (measurable_pi_iff.mpr fun i => hA.comp (measurable_pi_apply i))
  have hind : IndepFun X Y P := by
    have h := (iIndepFun_infinitePi (P := fun _ : ℕ => μ) (X := fun _ w => w)
      (by fun_prop)).indepFun_set (J : Set ℕ) (J : Set ℕ)ᶜ disjoint_compl_right
      (fun i => measurable_pi_apply i)
    have hAJ : Measurable (fun w : (↥(J : Set ℕ)) → Ω => (fun i : (J : Set ℕ) => A (w i))) :=
      measurable_pi_iff.mpr fun i => hA.comp (measurable_pi_apply i)
    have hAK : Measurable (fun w : (↥(J : Set ℕ)ᶜ) → Ω => (fun i : ↥(J : Set ℕ)ᶜ => A (w i))) :=
      measurable_pi_iff.mpr fun i => hA.comp (measurable_pi_apply i)
    have hXsub : Measurable (fun w : (↥(J : Set ℕ)) → Ω =>
        weightedSum m (fun i : (J : Set ℕ) => x i) (fun i => A (w i))) :=
      (measurable_weightedSum m _).comp hAJ
    have hYsub : Measurable (fun w : (↥(J : Set ℕ)ᶜ) → Ω =>
        weightedSum m (fun i : ↥(J : Set ℕ)ᶜ => x i) (fun i => A (w i))) :=
      (measurable_weightedSum m _).comp hAK
    have hcomp := h.comp hXsub hYsub
    apply hcomp.congr (Eventually.of_forall fun w => ?_)
      (Eventually.of_forall fun w => ?_)
    · exact (weightedSum_indicator_eq_subtype m x (fun i => A (w i)) (J : Set ℕ) hm).symm
    · exact (weightedSum_indicator_eq_subtype m x (fun i => A (w i)) ((J : Set ℕ)ᶜ) hm).symm
  unfold weightedLaw
  change P.map (fun w => weightedSum m x fun i => A (w i)) = _
  have hpoint : (fun w : ℕ → Ω => weightedSum m x fun i => A (w i)) =ᵐ[P] fun w => X w + Y w := by
    filter_upwards [hfin] with w hw
    exact weightedSum_eq_add_indicators m x (fun i => A (w i)) (J : Set ℕ) hm hw
  rw [Measure.map_congr hpoint]
  calc
    P.map (fun w => X w + Y w) = (P.map (fun w => (X w, Y w))).map (fun q : ℝ × ℝ => q.1 + q.2) :=
      (Measure.map_map measurable_add (hX.prodMk hY)).symm
    _ = ((P.map X).prod (P.map Y)).map (fun q : ℝ × ℝ => q.1 + q.2) := by
      rw [hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    _ = _ := rfl

lemma ae_weightedSum_ne_top {c : Characteristics} {ωm ωp α : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Ulam → Path}
    {ζ : Ω → Ulam → ℝ≥0∞} (hs : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    (h35 : Lemma3_5) {x : ℕ → ℝ} (hx : IsLm ωm x) (hx0 : x ≠ 0) :
    ∀ᵐ w : ℕ → Ω ∂(Measure.infinitePi fun _ : ℕ => μ),
      (∑' i, ENNReal.ofReal (x i ^ ωm) *
        ENNReal.ofReal (area α 1 ωm (ξ (w i)) (ζ (w i)))) ≠ ∞ := by
  let _ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let P : Measure (ℕ → Ω) := Measure.infinitePi fun _ : ℕ => μ
  let A : Ω → ℝ := fun ω => area α 1 ωm (ξ ω) (ζ ω)
  let S : (ℕ → Ω) → ℝ := fun w => weightedSum ωm x (fun i => A (w i))
  have hS : Measurable S := (measurable_weightedSum ωm x).comp
    (measurable_pi_iff.mpr fun i => (measurable_area hξ).comp (measurable_pi_apply i))
  have hlaw : P.map S = volume.withDensity
      (fun r => ENNReal.ofReal (weightedDensity α ωm μ ξ ζ x r)) := by
    exact (weightedDensity_data (α := α) hs hξ h35 hx hx0).1
  have hzero : P {w | S w = 0} = 0 := by
    have hset : {w | S w = 0} = S ⁻¹' {0} := by ext; simp
    rw [hset, ← Measure.map_apply hS (measurableSet_singleton 0), hlaw]
    simp
  have hne : ∀ᵐ w ∂P, S w ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using hzero
  filter_upwards [hne] with w hw htop
  apply hw
  unfold S weightedSum
  rw [htop]
  rfl


lemma isLm_indicator {m : ℝ} {x : ℕ → ℝ} (hm : 0 < m) (hx : IsLm m x) (J : Set ℕ)
    [DecidablePred (· ∈ J)] : IsLm m (J.indicator x) := by
  constructor
  · intro i
    by_cases hi : i ∈ J <;> simp [Set.indicator, hi, hx.1 i]
  · apply hx.2.of_nonneg_of_le (fun i => Real.rpow_nonneg (by
      by_cases hi : i ∈ J <;> simp [Set.indicator, hi, hx.1 i]) _)
    intro i
    by_cases hi : i ∈ J <;> simp [Set.indicator, hi, Real.zero_rpow hm.ne', Real.rpow_nonneg (hx.1 i) m]

lemma fixed_interval_lower_bound {f g : ℝ → ℝ}
    (hfcont : Continuous f) (hgcont : Continuous g) (hfn : ∀ r, 0 ≤ f r)
    (hgn : ∀ r, 0 ≤ g r) {q A ε R : ℝ} (hq : 0 < q) (hε : 0 < ε) (hR : 0 < R)
    (hf : Tendsto (fun r => r ^ q * f r) atTop (𝓝 A)) :
    ∀ᶠ r : ℝ in atTop,
      (A - ε) * (∫ t in (0 : ℝ)..R, g t) ≤
        r ^ q * (∫ t in (0 : ℝ)..R, g t * f (r - t)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hf).1 (A - ε) (sub_lt_self _ hε))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop R,
    eventually_ge_atTop (N + R)] with r hr hrR hrN
  have hint : IntervalIntegrable (fun t => g t * f (r - t)) volume 0 R :=
    (hgcont.intervalIntegrable 0 R).mul_continuousOn
      (hfcont.comp (continuous_const.sub continuous_id)).continuousOn
  have hgi : IntervalIntegrable g volume 0 R := hgcont.intervalIntegrable 0 R
  have hpoint : ∀ t ∈ Icc (0 : ℝ) R,
      (A - ε) * r ^ (-q) * g t ≤ g t * f (r - t) := by
    intro t ht
    have hrt : 0 < r - t := by linarith [ht.2]
    have hNr : N ≤ r - t := by linarith [ht.2]
    have htail : A - ε ≤ (r - t) ^ q * f (r - t) := (hN (r - t) hNr).le
    have hpow : r ^ (-q) ≤ (r - t) ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hrt (by linarith [ht.1]) (neg_nonpos.mpr hq.le)
    calc
      (A - ε) * r ^ (-q) * g t ≤ ((r - t) ^ q * f (r - t)) * r ^ (-q) * g t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right htail (Real.rpow_nonneg hr.le _)) (hgn t)
      _ ≤ ((r - t) ^ q * f (r - t)) * (r - t) ^ (-q) * g t :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (Real.rpow_nonneg hrt.le _) (hfn _))) (hgn t)
      _ = g t * f (r - t) := by rw [scaled_rpow_cancel _ _ _ hrt]; ring
  rw [show (A - ε) * (∫ t in (0 : ℝ)..R, g t) =
      r ^ q * (∫ t in (0 : ℝ)..R, (A - ε) * r ^ (-q) * g t) by
    simp only [intervalIntegral.integral_const_mul]
    calc
      _ = (r ^ q * r ^ (-q)) * (A - ε) * (∫ t in (0 : ℝ)..R, g t) := by
        rw [rpow_mul_neg r q hr, one_mul]
      _ = _ := by ring]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le q)
  exact intervalIntegral.integral_mono_on hR.le (hgi.const_mul _) hint hpoint

lemma scaled_densityConv_fixed_lower {f g : ℝ → ℝ}
    (hfneg : ∀ r ≤ 0, f r = 0) (hgneg : ∀ r ≤ 0, g r = 0)
    (hfcont : Continuous f) (hgcont : Continuous g) (hfn : ∀ r, 0 ≤ f r)
    (hgn : ∀ r, 0 ≤ g r) {q A ε R : ℝ} (hq : 0 < q) (hε : 0 < ε) (hR : 0 < R)
    (hf : Tendsto (fun r => r ^ q * f r) atTop (𝓝 A)) :
    ∀ᶠ r : ℝ in atTop,
      (A - ε) * (∫ t in (0 : ℝ)..R, g t) ≤ r ^ q * densityConv g f r := by
  filter_upwards [fixed_interval_lower_bound hfcont hgcont hfn hgn hq hε hR hf,
    eventually_ge_atTop R] with r h hrR
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (hR.le.trans hrR) q)
  rw [densityConv_eq_interval hgneg hfneg]
  exact intervalIntegral.integral_mono_interval le_rfl hR.le hrR
    (ae_of_all _ fun t => mul_nonneg (hgn _) (hfn _))
    ((hgcont.intervalIntegrable 0 r).mul_continuousOn
      (hfcont.comp (continuous_const.sub continuous_id)).continuousOn)

lemma finite_split_tail_lower {c : Characteristics} {ωm ωp α : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Ulam → Path}
    {ζ : Ω → Ulam → ℝ≥0∞} (hs : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    (h12 : Theorem1_2) (h35 : Lemma3_5) {x : ℕ → ℝ} (hx : IsLm ωm x) (hx0 : x ≠ 0)
    (J : Finset ℕ) (hJ0 : (J : Set ℕ).indicator x ≠ 0)
    (hK0 : ((J : Set ℕ)ᶜ).indicator x ≠ 0) {C : ℝ}
    (hC : IsTailConstant α ωm ωp μ ξ ζ C) :
    ENNReal.ofReal (C * (ωp / ωm) * (∑' i, (J : Set ℕ).indicator x i ^ ωp)) ≤
      liminf (fun r : ℝ => ENNReal.ofReal (r ^ (1 + ωp / ωm) *
        weightedDensity α ωm μ ξ ζ x r)) atTop := by
  let _ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let u : ℕ → ℝ := (J : Set ℕ).indicator x
  let v : ℕ → ℝ := ((J : Set ℕ)ᶜ).indicator x
  have hulm : IsLm ωm u := isLm_indicator hs.pos hx (J : Set ℕ)
  have hvlm : IsLm ωm v := isLm_indicator hs.pos hx ((J : Set ℕ)ᶜ)
  have hufin : {i | 0 < u i}.Finite := J.finite_toSet.subset fun i hi => by
    by_contra hiJ
    simp [u, Set.indicator_of_notMem hiJ] at hi
  obtain ⟨hxlaw, hxneg, hxc, hxint, hxone, hxnn, hxtop⟩ :=
    weightedDensity_data (α := α) hs hξ h35 hx hx0
  obtain ⟨hulaw, huneg, huc, huint, huone, hunn, hutop⟩ :=
    weightedDensity_data (α := α) hs hξ h35 hulm hJ0
  obtain ⟨hvlaw, hvneg, hvc, hvint, hvone, hvnn, hvtop⟩ :=
    weightedDensity_data (α := α) hs hξ h35 hvlm hK0
  have hfin := ae_weightedSum_ne_top (α := α) hs hξ h35 hx hx0
  have hconv : weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x =
      weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm u ∗
        weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm v :=
    weightedLaw_eq_conv_indicator μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x J
      (measurable_area hξ) hs.pos hfin
  let _ : IsProbabilityMeasure (weightedLaw μ
      (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm u) := by
    unfold weightedLaw
    infer_instance
  let _ : IsProbabilityMeasure (weightedLaw μ
      (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm v) := by
    unfold weightedLaw
    infer_instance
  have hconv' : weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x =
      weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm v ∗
        weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm u := by
    rw [hconv]
    exact Measure.conv_comm _ _
  let _ : IsProbabilityMeasure (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm v ∗
      weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm u) := by
    rw [← hconv']
    unfold weightedLaw
    infer_instance
  have hconvden : weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm v ∗
        weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm u =
      volume.withDensity (fun r => ENNReal.ofReal
        (distDensity (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm v ∗
          weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm u) r)) := by
    rw [← hconv']
    exact hxlaw
  have hfd : Continuous (distDensity (weightedLaw μ
      (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm v ∗
        weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm u)) := by
    rw [← hconv']
    exact hxc
  have hdensity : weightedDensity α ωm μ ξ ζ x =
      densityConv (weightedDensity α ωm μ ξ ζ v) (weightedDensity α ωm μ ξ ζ u) := by
    unfold weightedDensity
    rw [hconv']
    exact distDensity_conv_eq hvlaw hulaw hconvden hfd
      (bddAbove_norm_of_vanishing huc huneg hutop) hvint hvc huc hvnn hunn
  have hutail : Tendsto (fun r : ℝ => r ^ (1 + ωp / ωm) *
      weightedDensity α ωm μ ξ ζ u r) atTop
      (𝓝 (C * (ωp / ωm) * ∑' i, u i ^ ωp)) :=
    corollary3_6_aux h12 h35 c ωm ωp α hs Ω μ ξ ζ hξ u hulm hJ0 hufin C hC
  have hmain (R : ℝ) (hR : 0 < R) :
      ENNReal.ofReal ((C * (ωp / ωm) * ∑' i, u i ^ ωp) *
        (∫ t in (0 : ℝ)..R, weightedDensity α ωm μ ξ ζ v t)) ≤
        liminf (fun r : ℝ => ENNReal.ofReal (r ^ (1 + ωp / ωm) *
          weightedDensity α ωm μ ξ ζ x r)) atTop := by
    let A : ℝ := C * (ωp / ωm) * ∑' i, u i ^ ωp
    let I : ℝ := ∫ t in (0 : ℝ)..R, weightedDensity α ωm μ ξ ζ v t
    have hbound (ε : ℝ) (hε : 0 < ε) :
        ENNReal.ofReal ((A - ε) * I) ≤ liminf (fun r : ℝ => ENNReal.ofReal
          (r ^ (1 + ωp / ωm) * weightedDensity α ωm μ ξ ζ x r)) atTop := by
      have hev : ∀ᶠ r : ℝ in atTop, (A - ε) * I ≤
          r ^ (1 + ωp / ωm) * weightedDensity α ωm μ ξ ζ x r := by
        have h := scaled_densityConv_fixed_lower huneg hvneg huc hvc hunn hvnn
          (add_pos_of_pos_of_nonneg zero_lt_one
            (div_nonneg (hs.pos.trans hs.lt).le hs.pos.le)) hε hR hutail
        filter_upwards [h] with r hr
        rw [hdensity]
        exact hr
      apply le_liminf_of_le (by isBoundedDefault)
      filter_upwards [hev] with r hr
      exact ENNReal.ofReal_le_ofReal hr
    have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal ((A - ε) * I)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (A * I))) := by
      have h' : Tendsto (fun ε : ℝ => A - ε) (𝓝 0) (𝓝 (A - 0)) :=
        tendsto_const_nhds.sub tendsto_id
      have h : Tendsto (fun ε : ℝ => (A - ε) * I) (𝓝[>] 0) (𝓝 ((A - 0) * I)) :=
        (h'.mul_const I).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.tendsto_ofReal h
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hbound ε hε
  have hI : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
      weightedDensity α ωm μ ξ ζ v t) atTop (𝓝 1) := by
    simpa using tendsto_partial_integral hvneg hvint hvone (δ := 1) one_pos
  have hlim := hI.const_mul (C * (ωp / ωm) * ∑' i, u i ^ ωp)
  rw [mul_one] at hlim
  apply le_of_tendsto (ENNReal.tendsto_ofReal hlim)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact hmain R hR


lemma summable_rpow_of_isLm {m p : ℝ} (hm : 0 < m) (hmp : m ≤ p)
    {x : ℕ → ℝ} (hx : IsLm m x) : Summable fun i => x i ^ p := by
  apply hx.2.of_norm_bounded_eventually_nat
  have hev : ∀ᶠ i : ℕ in atTop, x i ^ m < 1 := by
    rw [← Nat.cofinite_eq_atTop]
    exact (tendsto_order.1 hx.2.tendsto_cofinite_zero).2 1 zero_lt_one
  filter_upwards [hev] with i hi
  have hxi : x i < 1 := (Real.rpow_lt_one_iff' (hx.1 i) hm).mp hi
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hx.1 i) p)]
  rcases (hx.1 i).eq_or_lt with hxi0 | hxi0
  · rw [← hxi0, Real.zero_rpow hm.ne', Real.zero_rpow (hm.trans_le hmp).ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hxi0 hxi.le hmp

lemma tsum_range_indicator {x : ℕ → ℝ} {p : ℝ} (hp : 0 < p) (n : ℕ) :
    (∑' i, (Finset.range n : Set ℕ).indicator x i ^ p) = ∑ i ∈ Finset.range n, x i ^ p := by
  classical
  rw [tsum_eq_sum (s := Finset.range n)]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ∈ Iio n := by simpa using hi
    simp [Set.indicator_of_mem hi']
  · intro i hi
    have hi' : i ∉ Finset.range n := by simpa using hi
    have hi'' : i ∉ Iio n := by simpa using hi'
    simp [Set.indicator_of_notMem hi'', Real.zero_rpow hp.ne']

lemma indicator_ne_zero_of_mem {x : ℕ → ℝ} {J : Set ℕ} [DecidablePred (· ∈ J)]
    {j : ℕ} (hj : j ∈ J) (hxj : 0 < x j) : J.indicator x ≠ 0 := by
  intro h
  have h' := congrFun h j
  simp [Set.indicator_of_mem hj, hxj.ne'] at h'

lemma indicator_compl_ne_zero_of_infinite {x : ℕ → ℝ}
    (hx : {j | 0 < x j}.Infinite) (J : Finset ℕ) :
    ((J : Set ℕ)ᶜ).indicator x ≠ 0 := by
  obtain ⟨j, hj, hjJ⟩ := (hx.sdiff J.finite_toSet).nonempty
  exact indicator_ne_zero_of_mem (show j ∈ (J : Set ℕ)ᶜ from hjJ) hj

lemma corollary3_7_aux (h12 : Theorem1_2) (h35 : Lemma3_5) : Corollary3_7 := by
  intro c ωm ωp α hs Ω _ μ ξ ζ hξ x hx hx0 C hC
  by_cases hxfin : {j | 0 < x j}.Finite
  · have h := corollary3_6_aux h12 h35 c ωm ωp α hs Ω μ ξ ζ hξ x hx hx0 hxfin C hC
    have h' := ENNReal.tendsto_ofReal h
    rw [h'.liminf_eq]
  · obtain ⟨j, hj⟩ : ∃ j, 0 < x j := by
      by_contra h
      apply hx0
      funext j
      exact le_antisymm (le_of_not_gt fun hj => h ⟨j, hj⟩) (hx.1 j)
    have hsummable : Summable fun i => x i ^ ωp :=
      summable_rpow_of_isLm hs.pos hs.lt.le hx
    have hsum : Tendsto (fun n : ℕ => ENNReal.ofReal
        (C * (ωp / ωm) * ∑' i, (Finset.range n : Set ℕ).indicator x i ^ ωp)) atTop
        (𝓝 (ENNReal.ofReal (C * (ωp / ωm) * ∑' i, x i ^ ωp))) := by
      have h := hsummable.hasSum.tendsto_sum_nat.const_mul (C * (ωp / ωm))
      have h' := ENNReal.tendsto_ofReal h
      simpa only [tsum_range_indicator (hs.pos.trans hs.lt)] using h'
    apply le_of_tendsto hsum
    filter_upwards [eventually_gt_atTop j] with n hn
    have hJ0 : (Finset.range n : Set ℕ).indicator x ≠ 0 :=
      indicator_ne_zero_of_mem (Finset.mem_coe.mpr (Finset.mem_range.mpr hn)) hj
    exact finite_split_tail_lower hs hξ h12 h35 hx hx0 (Finset.range n) hJ0
      (indicator_compl_ne_zero_of_infinite hxfin (Finset.range n)) hC

end GrowthFragmentationArea.N12
