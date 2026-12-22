/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N8.Passage
public import GrowthFragmentationMartingales.Proofs.S42.StoppedMarks

/-! Measurable strict-history tests for stopped jump weights. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationArea.N8

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N4 (preJumpPath)
open GrowthFragmentationMartingales.N28 (markSumBefore measurable_markSumBefore)
open GrowthFragmentationMartingales.N17 (upperPassage upperPassage_lt_iff)

private theorem isCadlag_preJumpPath {f : Path} (hf : IsCadlag f) (s : ℝ≥0) :
    IsCadlag (preJumpPath f s) := by
  constructor
  · intro t
    by_cases ht : t < s
    · refine (hf.isRightContinuous t).congr_of_eventuallyEq ?_ (by simp [preJumpPath, ht])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with u hu
      simp [preJumpPath, mem_Iio.mp hu]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with u hu
      simp [preJumpPath, ht, not_lt_of_ge ((le_of_not_gt ht).trans (mem_Ioi.mp hu).le)]
  · intro t
    by_cases ht : t ≤ s
    · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Iio t)] with u hu
      simp [preJumpPath, (mem_Iio.mp hu).trans_le ht]
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge ht))] with u hu
      simp [preJumpPath, not_lt_of_ge (mem_Ioi.mp hu).le]

private theorem exists_measurable_preJumpPath_test {E : Type*} [Nonempty E]
    [MeasurableSpace E] [StandardBorelSpace E] {G : ℝ≥0 × DLoc → E} (hG : Measurable G) :
    ∃ B : ℝ≥0 × Path → E, Measurable B ∧
      ∀ (f : DLoc) s, B (s, preJumpPath f.1 s) = G (s, ⟨preJumpPath f.1 s, isCadlag_preJumpPath f.2 s⟩) := by
  let J (p : ℝ≥0 × DLoc) := (p.1, preJumpPath p.2.1 p.1)
  let : MeasurableSpace (ℝ≥0 × DLoc) := MeasurableSpace.comap J inferInstance
  have hJ : Measurable J := Measurable.of_comap_le le_rfl
  let Z (p : ℝ≥0 × DLoc) : DLoc := ⟨(J p).2, isCadlag_preJumpPath p.2.2 p.1⟩
  have hZ : Measurable Z := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap Z
      (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    exact ((measurable_pi_apply t).comp hJ.snd).comap_le
  have hF : Measurable (fun p : ℝ≥0 × DLoc => G (p.1, Z p)) := hG.comp (hJ.fst.prodMk hZ)
  obtain ⟨B, hB, he⟩ := hF.exists_eq_measurable_comp
  exact ⟨B, hB, fun f s => (congrFun he (s, f)).symm⟩

private theorem markSumBefore_preJumpPath {f : Path} (hf : IsCadlag f) (q : ℝ) (s : ℝ≥0) :
    markSumBefore q (preJumpPath f s) s = markSumBefore q f s := by
  classical
  have hval {t : ℝ≥0} (ht : t < s) (ht0 : 0 < t) :
      signedJump (preJumpPath f s) t = signedJump f t := by
    have hlim : Function.leftLim (preJumpPath f s) t = Function.leftLim f t := by
      let _ : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
      refine tendsto_nhds_unique ((isCadlag_preJumpPath hf s).tendsto_nhdsLT_leftLim t)
        ((hf.tendsto_nhdsLT_leftLim t).congr' ?_)
      filter_upwards [self_mem_nhdsWithin (s := Iio t)] with u hu
      simp [preJumpPath, (mem_Iio.mp hu).trans ht]
    simp [signedJump, preJumpPath, ht, hlim]
  let S (g : Path) := {t : jumpTimes g | (t.1 : ℝ≥0∞) < s}
  let e : S (preJumpPath f s) ≃ S f :=
    { toFun := fun t => ⟨⟨t.1.1, t.1.2.1,
        hval (ENNReal.coe_lt_coe.mp t.2) t.1.2.1 ▸ t.1.2.2⟩, t.2⟩
      invFun := fun t => ⟨⟨t.1.1, t.1.2.1,
        (hval (ENNReal.coe_lt_coe.mp t.2) t.1.2.1).symm ▸ t.1.2.2⟩, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he (g : Path) : markSumBefore q g s =
      ∑' t : S g, N5.negativeMarkPower q (signedJump g t.1.1) := by
    rw [tsum_subtype (S g) (fun t => N5.negativeMarkPower q (signedJump g t.1))]
    simp only [markSumBefore, S, Set.indicator, Set.mem_ofPred_eq]
  rw [he, he, ← e.tsum_eq]
  exact tsum_congr fun t => congrArg (N5.negativeMarkPower q)
    (hval (ENNReal.coe_lt_coe.mp t.2) t.1.2.1)

/-- The compensated test can select times before the upper passage and use the
total negative mark weight accumulated strictly before the current jump. -/
theorem exists_measurable_stopped_history (q a : ℝ) :
    ∃ B : ℝ≥0 × Path → ℝ≥0∞, Measurable B ∧
      ∀ (f : DLoc) s, B (s, preJumpPath f.1 s) =
        if (s : ℝ≥0∞) ≤ upperPassage a f.1 then 1 + markSumBefore q f.1 s else 0 := by
  let G (p : ℝ≥0 × DLoc) : ℝ≥0∞ :=
    if (p.1 : ℝ≥0∞) ≤ upperPassage a p.2.1 then 1 + markSumBefore q p.2.1 p.1 else 0
  have hm := N17.measurable_upperPassage (a := fun _ : DLoc => a) measurable_const
    DLoc.measurable_eval (fun f => f.2)
  have hc : Measurable (fun p : ℝ≥0 × DLoc => (p.1 : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp measurable_fst
  have hG : Measurable G := (measurable_const.add ((measurable_markSumBefore q).comp
    (hc.prodMk measurable_snd))).ite
    (measurableSet_le hc (hm.comp measurable_snd)) measurable_const
  obtain ⟨B, hB, he⟩ := exists_measurable_preJumpPath_test hG
  refine ⟨B, hB, fun f s => ?_⟩
  have ht : (s : ℝ≥0∞) ≤ upperPassage a (preJumpPath f.1 s) ↔
      (s : ℝ≥0∞) ≤ upperPassage a f.1 := by
    simp only [← not_lt, upperPassage_lt_iff]
    exact not_congr (exists_congr fun t => and_congr_right fun h => by simp [preJumpPath, h])
  simpa only [G, ht, markSumBefore_preJumpPath f.2] using he f s

end GrowthFragmentationArea.N8
