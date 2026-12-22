/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N8.Crossing
public import GrowthFragmentationArea.Nodes.N8.LowerTail

/-!
# Node N8: Lemma 3.3 (LC)

Compensation of capped ordered jump sums bounds the moments of the stopped
weights. Independence transfers these bounds to the marked area. The affine
law in Lemma 3.2 and size bias in Lemma 3.1 bound the mass of short intervals
needed in the crossing estimate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

theorem lemma3_3_of (h32 : Lemma3_2) : Lemma3_3 := by
  intro c cm cp ωm ωp α hc hcm hcp Ω _ μ ξ ζ hξ
    Ωm _ νm ηm ζm Zm hm Ωp _ νp ηp ζp Zp hp p hp1 hpp Am Ap
  let _ := hm.isDriver.isProbabilityMeasure
  obtain ⟨Kp, hKp, hmoment⟩ := N8.stopped_area_moment_bound hc hcp hξ hp hp1 hpp
  refine ⟨⟨Kp.toReal, hmoment.mono fun x hx => ?_⟩, ?_⟩
  · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKp]
    exact hx
  obtain ⟨q, hpq, hqq⟩ := exists_between hpp
  have hq1 : 1 < q := hp1.trans_lt hpq
  have hs : 0 < q - 1 := sub_pos.mpr hq1
  obtain ⟨K₁, hK₁, h1⟩ := N8.stopped_area_moment_bound hc hcp hξ hp (p := 1) le_rfl
    (hp1.trans_lt hpp)
  obtain ⟨K₂, hK₂, h2⟩ := N8.stopped_area_moment_bound hc hcp hξ hp hq1.le hqq
  have hAm : Measurable Am :=
    (N8.measurable_terminal_marks hm.isDriver hm.measurable_marks hc.pos).ennreal_toReal
  have hAp (x : ℝ) (hx : 0 < x) : AEMeasurable (Ap x) νp :=
    N8.measurable_stopped_marks hp.isDriver hp.measurable_marks hc.pos hx
      (hc.ae_eq_at_passageAbove_upper hcp hp.isDriver hx)
  let ρ := νm.map Am
  let _ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hAm.aemeasurable).mpr ‹_›
  let M := ∫⁻ w, ENNReal.ofReal (Am w) ^ (q - 1) ∂νm
  have hM : M ≠ ⊤ :=
    N8.lower_area_moment_ne_top hc hcm hξ hm hs.le (by linarith)
  have htail (t : ℝ) (ht : 0 < t) : ρ (Ioi t) ≤ M * ENNReal.ofReal (t ^ (-(q - 1))) := by
    have h := N8.measure_toReal_gt_le (μ := νm) hAm.ennreal_ofReal.aemeasurable ht hs
    have he (w : Ωm) : (ENNReal.ofReal (Am w)).toReal = Am w :=
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg
    rw [show ρ (Ioi t) = νm (Am ⁻¹' Ioi t) from Measure.map_apply hAm measurableSet_Ioi]
    change νm {w | t < Am w} ≤ _
    simpa only [he, M] using h
  obtain ⟨C, hC, hwin⟩ := N8.measure_scaled_window_le
    (div_nonneg (sub_nonneg.mpr hc.lt.le) hc.pos.le) hs (Real.exp_pos ωm)
    (N8.lower_area_tail_scale h32 hc hcm hcp hξ hm hp) htail
  refine N8.tendsto_crossing_limsup (b := fun x => Real.exp (x * ωm)) hAm hAp hp1 hpq
    hK₁ hK₂ (hC hM) (by simpa only [ENNReal.rpow_one] using h1) h2 ?_
  intro R hR
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with x hx a ha haR
  have hb : Real.exp (x * ωm) ≤ Real.exp ωm := Real.exp_le_exp.mpr
    (mul_le_of_le_one_left hc.pos.le hx.le)
  have hh := hwin hR ha haR (Real.exp_pos (x * ωm)) hb
  rw [show q - 1 + 1 = q by ring] at hh
  rwa [show ρ {v | R - a < Real.exp (x * ωm) * v ∧ Real.exp (x * ωm) * v ≤ R} =
    νm {w | R - a < Real.exp (x * ωm) * Am w ∧ Real.exp (x * ωm) * Am w ≤ R} from
    Measure.map_apply hAm ((measurableSet_lt measurable_const (measurable_id.const_mul _)).inter
      (measurableSet_le (measurable_id.const_mul _) measurable_const))] at hh

end GrowthFragmentationArea
