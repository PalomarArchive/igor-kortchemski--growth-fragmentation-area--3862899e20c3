/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N4Passage
public import GrowthFragmentationArea.Nodes.N6SizeBias
public import GrowthFragmentationArea.Statements.Sections13
public import GrowthFragmentationArea.Nodes.N9.ConditionalTail
public import GrowthFragmentationArea.Nodes.N9.PassageTail
public import GrowthFragmentationArea.Nodes.N9.MarkedDensity
public import GrowthFragmentationArea.Nodes.N9.DiscretisationIdentity
public import GrowthFragmentationArea.Nodes.N9.SizeBiasedTail

/-!
# Node N9: Lemma 3.4 (discretisation at the supremum), corrected

`lemma3_4_of` assumes the frozen `Lemma3_2` and `Lemma3_3`. Route: the source's proof of Lemma 3.4 with the corrections recorded in the frozen docstring (factor `e^{x ω₋}`, part (ii)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

-- Lemma 3.3 is an unused parameter of the frozen statement in the height-grid proof.
set_option linter.unusedVariables false in
theorem lemma3_4_of (h32 : Lemma3_2) (h33 : Lemma3_3) : Lemma3_4 := by
  intro c cm cp q p α h hcm hcp Ω _ μ ξ ζ hξ X _ ν η ζm Z hm Y _ νp ηp ζp Zp hp Am Ap S Avec
  let : IsProbabilityMeasure ν := hm.isDriver.isProbabilityMeasure
  let : IsProbabilityMeasure νp := hp.isDriver.isProbabilityMeasure
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let F (r : ℝ) := (ν {w | r < Am w}).toReal
  let G (r : ℝ) := (ν {w | r < Avec w}).toReal
  let C (r x : ℝ) := (ν {w | r < Am w ∧ S w ≤ x}).toReal / (ν {w | S w ≤ x}).toReal
  let U (r x : ℝ) := ((νp.prod ν) {v | r - Real.exp (x * q) * Am v.2 < Ap x v.1 ∧
    0 ≤ r - Real.exp (x * q) * Am v.2}).toReal
  let d (r : ℝ) := r * areaDensity α q μ ξ ζ r
  let β := (p - q) / q
  have hβ : 0 < β := div_pos (sub_pos.mpr h.lt) h.pos
  have h11 := theorem1_1_proof c q p α h Ω μ ξ ζ hξ
  have hAm : Measurable Am := N9.measurable_totalMarked h.pos hm
  have hbiased : ν.map Am = volume.withDensity (fun r => ENNReal.ofReal (d r)) :=
    N9.map_totalMarked_eq_biased h hcm hξ hm
  let M := ν.map Am
  let : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hAm.aemeasurable).mpr ‹_›
  have hF (r : ℝ) : F r = (M (Ioi r)).toReal := by
    rw [show M = ν.map Am from rfl, Measure.map_apply hAm measurableSet_Ioi]
    rfl
  have hd0 (r : ℝ) : 0 ≤ d r := by
    by_cases hr : 0 ≤ r
    · exact mul_nonneg hr (N6.areaDensity_nonneg_of_standing h hξ r)
    · simp [d, h11.2.2.1 r (le_of_not_ge hr)]
  have hDeriv (r : ℝ) (hr : 0 < r) : HasDerivAt F (-d r) r := by
    rw [show F = (fun r => (M (Ioi r)).toReal) from funext hF]
    exact N9.hasDerivAt_tail_of_density hbiased hd0
      (continuous_id.continuousOn.mul h11.2.2.2.1.continuousOn) hr
  have hC (r : ℝ) (hr : 0 < r) : Tendsto (C r) (𝓝[>] 0) (𝓝 (G r)) := by
    simpa only [C, G, Avec, Am, S, N9.weightedSum_supremumRanks _ h.pos] using
      N9.conditionalTail_limit h hcm hcp hξ hm hp.isDriver hr
  have hU (r : ℝ) (hr : 0 < r) :
      Tendsto (fun x => (1 / x) * U r x) (𝓝[>] 0)
        (𝓝 ((p - q) * (F r - G r) - r * q * d r)) := by
    apply N9.tendsto_crossing_error (hDeriv r hr) (hC r hr)
    intro x hx
    have hh := N9.passage_tail_probability h32 h hcm hcp hξ hm hp hx r
    have hs : (ν {w | S w ≤ x}).toReal = 1 - Real.exp (-(x * (p - q))) := by
      have hle : Real.exp (-(x * (p - q))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx.le (sub_nonneg.mpr h.lt.le)))
      rw [show ν {w | S w ≤ x} = _ from N9.measure_le_pathSup h hcm hm.isDriver hx,
        ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hle) ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact hh.trans (by change (ν {w | S w ≤ x}).toReal * C r x + _ = _; rw [hs])
  refine ⟨hC, fun r hr => ⟨_, hU r hr, by change r * q * d r = _; ring⟩, ?_⟩
  have hineq (r : ℝ) (hr : 0 < r) : G r ≤ F r + r / β * deriv F r := by
    have hL : 0 ≤ (p - q) * (F r - G r) - r * q * d r := by
      apply ge_of_tendsto (hU r hr)
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_nonneg (one_div_nonneg.mpr hx.le) ENNReal.toReal_nonneg
    rw [(hDeriv r hr).deriv]
    have hpq := sub_pos.mpr h.lt
    have he : (p - q) * (r / β * -d r) = -(r * q * d r) := by
      dsimp only [β]
      field_simp [h.pos.ne', hpq.ne']
    apply le_of_mul_le_mul_left _ hpq
    rw [mul_add, he]
    linarith
  let P := areaLaw α q μ ξ ζ
  let : IsProbabilityMeasure P := h.isProbabilityMeasure_areaLaw hξ
  let T (r : ℝ) := (P (Ioi r)).toReal
  obtain ⟨K, _, hK⟩ := h.exists_isTailConstant (α := α) hξ
  have hK' : Tendsto (fun r => T r / r ^ (-1 - β)) atTop (𝓝 K) := by
    have he : -1 - β = -(p / q) := by dsimp [β]; rw [sub_div, div_self h.pos.ne']; ring
    rw [he]
    refine hK.congr fun r => ?_
    have ht : T r = (μ {w | r < area α 1 q (ξ w) (ζ w)}).toReal := by
      change ((μ.map _ : Measure ℝ) (Ioi r)).toReal = _
      rw [Measure.map_apply (measurable_area hξ) measurableSet_Ioi]
      rfl
    rw [ht]
  have hT : Antitone T := fun _ _ hst => ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono (Ioi_subset_Ioi hst))
  have hI := N9.tendsto_integral_tail_power hβ hT.measurable (fun _ => ENNReal.toReal_nonneg) hK'
  have hPint : Integrable id P := by
    apply (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_area hξ).aemeasurable).mpr
    apply integrable_toReal_of_lintegral_ne_top (measurable_genLimit_one hξ).aemeasurable
    rw [h.lintegral_genLimit hξ]
    exact ENNReal.one_ne_top
  have hFB (r : ℝ) (hr : 0 < r) : F r = r * T r + ∫ s in Ioi r, T s := by
    rw [hF, show M = _ from hbiased, show (volume.withDensity _) = P.withDensity
      (fun s => ENNReal.ofReal s) from N6.biased_eq_withDensity_areaLaw theorem1_1_proof h hξ]
    exact N9.sizeBiased_tail_eq hPint hr
  have hfit : Tendsto (fun r => r ^ β * F r) atTop (𝓝 (K + K / β)) := by
    refine (hK'.add hI).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [hFB r hr, mul_add]
    congr 1
    rw [show -1 - β = -(β + 1) by ring, Real.rpow_neg hr.le, div_inv_eq_mul,
      Real.rpow_add_one hr.ne']
    ring
  exact N9.tendsto_scaled_tail_of_derivative hβ
    (fun _ _ hrs => ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono fun _ hw => hrs.trans_lt hw))
    (fun _ => ENNReal.toReal_nonneg) (fun r hr => (hDeriv r hr).differentiableAt) hineq hfit

end GrowthFragmentationArea
