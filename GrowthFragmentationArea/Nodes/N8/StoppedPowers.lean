/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N8.JumpHistory
public import GrowthFragmentationArea.Nodes.N8.PowerSum

/-! Compensation bounds for powers of the accumulated negative marks. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open BGW.Probability (lebNN lebNN_Ioc)
open BGW.StableTrees (sigmaFinite_lebNN)
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationArea.N8

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N5 (negativeMarkPower measurable_negativeMarkPower)
open GrowthFragmentationMartingales.N28 (markSumBefore measurable_markSumBefore)
open GrowthFragmentationMartingales.N17 (upperPassage)

theorem negativeMarkPower_le_one {q : ℝ} (hq : 0 ≤ q) (y : ℝ) :
    negativeMarkPower q y ≤ 1 := by
  by_cases hy : y < 0
  · rw [negativeMarkPower, ite_eq_left hy]
    exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one
      (N2Shift.one_sub_exp_pos hy).le (by linarith [Real.exp_pos y]) hq)
  · simp [negativeMarkPower, hy]

private theorem prefix_markSumBefore_le (q : ℝ) (f : Path) {u v : ℝ≥0∞} (h : u ≤ v) :
    markSumBefore q f u ≤ markSumBefore q f v := by
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases hj : (j.1 : ℝ≥0∞) < u
  · simp [hj, hj.trans_le h]
  · simp [hj]

private theorem prefix_at_jump (q : ℝ) (f : Path) (T : ℝ≥0∞) {i : jumpTimes f}
    (hi : (i.1 : ℝ≥0∞) < T) :
    (∑' j : {j : jumpTimes f // j < i},
      if (j.1.1 : ℝ≥0∞) < T then negativeMarkPower q (signedJump f j.1.1) else 0) =
      markSumBefore q f i.1 := by
  classical
  have he (j : {j : jumpTimes f // j < i}) : (j.1.1 : ℝ≥0∞) < T :=
    (ENNReal.coe_lt_coe.mpr (show j.1.1 < i.1 from j.2)).trans hi
  simp only [he, ite_true]
  have hsub := tsum_subtype {j : jumpTimes f | j < i}
    (fun j => negativeMarkPower q (signedJump f j.1))
  refine hsub.trans ?_
  simp only [markSumBefore, Set.indicator, Set.mem_ofPred_eq, ENNReal.coe_lt_coe]
  rfl

/-- Compensation bounds the capped moment by the time integral of a power
of the capped weight. The right side uses the final stopped sum. -/
theorem lintegral_capped_stopped_power {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {f : Ω → Path} {ζ : Ω → ℝ≥0∞} (hf : IsDriver c f ζ μ)
    {q : ℝ} (hq : 0 ≤ q) (x : ℝ) (hfin : ∀ᵐ w ∂μ, upperPassage x (f w) ≠ ⊤)
    (L : ℝ≥0∞) (n : ℕ) :
    let T w := upperPassage x (f w)
    let S w := markSumBefore q (f w) (T w)
    (∫⁻ w, min (S w) L ^ (n + 1) ∂μ) ≤
      ∫⁻ w, ((n + 1 : ℝ≥0∞) * (∫⁻ z, negativeMarkPower q z ∂c.levy)) *
        T w * (1 + min (S w) L) ^ n ∂μ := by
  classical
  dsimp only
  let T (w : Ω) := upperPassage x (f w)
  let S (w : Ω) := markSumBefore q (f w) (T w)
  have hT : Measurable T :=
    N17.measurable_upperPassage measurable_const hf.measurable hf.cadlag
  have hS : Measurable S := (measurable_markSumBefore q).comp
    (hT.prodMk (GrowthFragmentationMartingales.N4.measurable_driverPath hf))
  obtain ⟨B, hB, hBe⟩ := exists_measurable_stopped_history q x
  let H (p : (ℝ≥0 × Path) × ℝ) : ℝ≥0∞ :=
    if B p.1 = 0 then 0 else
      ((n + 1 : ℝ≥0∞) * negativeMarkPower q p.2) * (1 + min (B p.1 - 1) L) ^ n
  have hH : Measurable H := measurable_const.ite
    (measurableSet_eq_fun (hB.comp measurable_fst) measurable_const)
    ((measurable_const.mul ((measurable_negativeMarkPower q).comp measurable_snd)).mul
      ((measurable_const.add (((hB.comp measurable_fst).sub measurable_const).min
        measurable_const)).pow_const n))
  have hHe (w : Ω) (s : ℝ≥0) (z : ℝ) :
      H ((s, GrowthFragmentationMartingales.N4.preJumpPath (f w) s), z) =
        if (s : ℝ≥0∞) ≤ T w then
          ((n + 1 : ℝ≥0∞) * negativeMarkPower q z) *
            (1 + min (markSumBefore q (f w) s) L) ^ n else 0 := by
    have he := hBe (GrowthFragmentationMartingales.N4.driverPath hf w) s
    change B (s, GrowthFragmentationMartingales.N4.preJumpPath (f w) s) =
      (if (s : ℝ≥0∞) ≤ T w then 1 + markSumBefore q (f w) s else 0) at he
    unfold H
    rw [he]
    by_cases hs : (s : ℝ≥0∞) ≤ T w
    · simp [hs, add_comm (1 : ℝ≥0∞)]
    · simp [hs]
  let C := (n + 1 : ℝ≥0∞) * (∫⁻ z, negativeMarkPower q z ∂c.levy)
  let K (p : ℝ≥0 × Ω) := if (p.1 : ℝ≥0∞) ≤ T p.2 then
    C * (1 + min (S p.2) L) ^ n else 0
  have hK : Measurable K :=
    (measurable_const.mul ((measurable_const.add ((hS.comp measurable_snd).min
      measurable_const)).pow_const n)).ite
      (measurableSet_le (measurable_coe_nnreal_ennreal.comp measurable_fst)
        (hT.comp measurable_snd)) measurable_const
  let _ := hf.isProbabilityMeasure
  let _ : SigmaFinite lebNN := sigmaFinite_lebNN
  calc
    _ ≤ ∫⁻ w, ∑' s : jumpTimes (f w),
      H ((s.1, GrowthFragmentationMartingales.N4.preJumpPath (f w) s.1),
        signedJump (f w) s.1) ∂μ := by
      apply lintegral_mono
      intro w
      let a (s : jumpTimes (f w)) := if (s.1 : ℝ≥0∞) < T w then
        negativeMarkPower q (signedJump (f w) s.1) else 0
      refine (min_tsum_pow_le_sum_prefix a (fun i => ?_) L n).trans ?_
      · dsimp [a]
        split_ifs
        · exact negativeMarkPower_le_one hq _
        · exact zero_le
      · apply ENNReal.tsum_le_tsum
        intro i
        rw [hHe]
        by_cases hi : (i.1 : ℝ≥0∞) < T w
        · rw [ite_eq_left hi.le, prefix_at_jump q (f w) (T w) hi]
          simp [a, hi]
        · simp [a, hi]
    _ = ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ w, ∫⁻ z,
        H ((s, GrowthFragmentationMartingales.N4.preJumpPath (f w) s), z) ∂c.levy ∂μ ∂lebNN :=
      GrowthFragmentationMartingales.N4.compensation_preJumpPath hf hH
    _ ≤ ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ w, K (s, w) ∂μ ∂lebNN := by
      refine lintegral_mono fun s => lintegral_mono fun w => ?_
      simp_rw [hHe]
      by_cases hs : (s : ℝ≥0∞) ≤ T w
      · simp only [hs, ite_true, K]
        rw [lintegral_mul_const (f := fun z => (n + 1 : ℝ≥0∞) * negativeMarkPower q z) _
            (measurable_const.mul (measurable_negativeMarkPower q)),
          lintegral_const_mul _ (measurable_negativeMarkPower q)]
        exact mul_le_mul' le_rfl (pow_le_pow_left' (add_le_add_right
          (min_le_min_right L (prefix_markSumBefore_le q (f w) hs)) 1) n)
      · simp [K, hs]
    _ = _ := by
      rw [lintegral_lintegral_swap hK.aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [hfin] with w hw
      have he (s : ℝ≥0) : K (s, w) =
          (Iic (T w).toNNReal).indicator (fun _ => C * (1 + min (S w) L) ^ n) s := by
        have hc : (s : ℝ≥0∞) ≤ T w ↔ s ≤ (T w).toNNReal := by
          rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hw]
        simp [K, hc, Set.indicator]
      simp_rw [he]
      rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi, setLIntegral_const, lebNN_Ioc, tsub_zero, ENNReal.coe_toNNReal hw]
      change (C * (1 + min (S w) L) ^ n) * T w = C * T w * (1 + min (S w) L) ^ n
      ac_rfl

end GrowthFragmentationArea.N8
