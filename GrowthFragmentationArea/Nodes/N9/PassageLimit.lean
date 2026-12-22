/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N7.PassagePaths

/-! # The supremum time as a limit of first passages -/

@[expose] public section

open Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N9

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N17 (upperPassage upperPassage_lt_iff
  upperPassage_le_of_lt le_level_before_upperPassage)

theorem upperPassage_lt_top_iff_lt_sup {y : Path} (hb : BddAbove (range y)) (a : ℝ) :
    upperPassage a y < ⊤ ↔ a < pathSup y := by
  rw [pathSup, lt_ciSup_iff hb]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h.ne
    obtain ⟨s, _, hs⟩ := upperPassage_lt_iff.mp
      (show upperPassage a y < ((n : ℝ≥0) : ℝ≥0∞) by exact_mod_cast hn)
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    exact (upperPassage_le_of_lt hs).trans_lt ENNReal.coe_lt_top

theorem upperPassage_le_supTime {y : Path} (hb : BddAbove (range y)) {a : ℝ}
    (ha : a < pathSup y) : upperPassage a y ≤ supTime y := by
  unfold supTime
  refine le_iInf₂ fun t ht => ?_
  have hbt : BddAbove (range (fun s : Iic t => y s)) :=
    hb.mono (range_comp_subset_range _ _)
  obtain ⟨s, hs⟩ := (lt_ciSup_iff hbt).mp (ht.symm ▸ ha)
  exact (upperPassage_le_of_lt hs).trans (ENNReal.coe_le_coe.mpr s.2)

private theorem partialSup_eq_of_upperPassage_lt {y : Path} (hb : BddAbove (range y))
    {t : ℝ≥0} (ht : ∀ a < pathSup y, upperPassage a y < (t : ℝ≥0∞)) :
    (⨆ s : Iic t, y s) = pathSup y := by
  have : Nonempty (Iic t) := ⟨⟨t, le_rfl⟩⟩
  have hbt : BddAbove (range (fun s : Iic t => y s)) :=
    hb.mono (range_comp_subset_range _ _)
  apply le_antisymm
  · exact ciSup_le fun s => le_ciSup hb s.1
  · apply le_of_forall_lt
    intro a ha
    obtain ⟨s, hst, hs⟩ := upperPassage_lt_iff.mp (ht a ha)
    exact hs.trans_le (le_ciSup hbt ⟨s, hst.le⟩)

theorem tendsto_upperPassage_supTime {y : Path} (hb : BddAbove (range y))
    {a : ℕ → ℝ} (ha : ∀ n, a n < pathSup y) (hal : Tendsto a atTop (𝓝 (pathSup y))) :
    Tendsto (fun n => upperPassage (a n) y) atTop (𝓝 (supTime y)) := by
  apply tendsto_order.mpr
  refine ⟨fun z hz => ?_, fun z hz => .of_forall fun n =>
    (upperPassage_le_supTime hb (ha n)).trans_lt hz⟩
  obtain ⟨b, hzb, hbv⟩ := exists_between hz
  have hfin : b ≠ ⊤ := ne_top_of_lt hbv
  have hex : ∃ c < pathSup y, b ≤ upperPassage c y := by
    by_contra! h
    have he := partialSup_eq_of_upperPassage_lt hb (t := b.toNNReal) (by
      rw [ENNReal.coe_toNNReal hfin]
      exact h)
    have hle : supTime y ≤ (b.toNNReal : ℝ≥0∞) := iInf_le_of_le _ (iInf_le _ he)
    exact hbv.not_ge ((ENNReal.coe_toNNReal hfin) ▸ hle)
  obtain ⟨c, hc, hbc⟩ := hex
  filter_upwards [hal.eventually (Ioi_mem_nhds hc)] with n hn
  have hm : upperPassage c y ≤ upperPassage (a n) y := by
    unfold upperPassage
    exact le_iInf₂ fun t ht => iInf_le_of_le t (iInf_le _ (hn.trans ht))
  exact hzb.trans_le (hbc.trans hm)

end GrowthFragmentationArea.N9

namespace GrowthFragmentationArea.N9

open MeasureTheory GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N17 (upperPassage upperPassage_le_of_lt
  le_level_before_upperPassage measurable_upperPassage)
open BGW.Skorokhod (DLoc)

theorem bddAbove_range_and_supTime_ne_top {y : Path} (hy : IsCadlag y)
    (hd : Tendsto y atTop atBot) :
    BddAbove (range y) ∧ supTime y ≠ ⊤ := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp (hd.eventually_le_atBot (y 0))
  have hb : BddAbove (y '' Icc 0 t) :=
    (isBounded_image_of_isCadlag_of_isCompact hy isCompact_Icc).bddAbove
  have hbt : BddAbove (range (fun s : Iic t => y s)) := by
    refine hb.mono ?_
    rintro _ ⟨s, rfl⟩
    exact ⟨s.1, ⟨bot_le, s.2⟩, rfl⟩
  let M := ⨆ s : Iic t, y s
  have hM : ∀ s, y s ≤ M := fun s => by
    by_cases h : s ≤ t
    · exact le_ciSup hbt ⟨s, h⟩
    · exact (ht s (le_of_not_ge h)).trans (le_ciSup hbt ⟨0, mem_Iic.mpr zero_le⟩)
  have hby : BddAbove (range y) := ⟨M, forall_mem_range.mpr hM⟩
  have he : M = pathSup y := by
    apply le_antisymm
    · exact ciSup_le fun s => le_ciSup hby s.1
    · exact ciSup_le hM
  have hle : supTime y ≤ (t : ℝ≥0∞) := iInf_le_of_le t (iInf_le _ he)
  exact ⟨hby, ne_top_of_le_ne_top ENNReal.coe_ne_top hle⟩

theorem pathSup_shift_at_passage {f : DLoc} (hb : BddAbove (range f.1))
    {a : ℝ} (ha : upperPassage a f.1 < ⊤)
    (hh : f.1 (upperPassage a f.1).toNNReal = a) :
    pathSup (DLoc.shift (upperPassage a f.1).toNNReal f).1 = pathSup f.1 - a := by
  let t := (upperPassage a f.1).toNNReal
  let g := (DLoc.shift t f).1
  have hg (s : ℝ≥0) : g s = f.1 (t + s) - a := by
    change f.1 (t + s) - f.1 t = _
    rw [hh]
  have hbg : BddAbove (range g) := ⟨pathSup f.1 - a,
    forall_mem_range.mpr fun s => by rw [hg]; exact sub_le_sub_right (le_ciSup hb _) _⟩
  change (⨆ s, g s) = pathSup f.1 - a
  apply le_antisymm (ciSup_le fun s => by rw [hg]; exact sub_le_sub_right (le_ciSup hb _) _)
  rw [sub_le_iff_le_add, add_comm]
  apply ciSup_le
  intro s
  by_cases hs : t ≤ s
  · have hle := le_ciSup hbg (s - t)
    rw [hg, add_tsub_cancel_of_le hs] at hle
    linarith
  · have hle := le_ciSup hbg 0
    rw [hg, add_zero, show f.1 t = a from hh, sub_self] at hle
    have hs' : (s : ℝ≥0∞) < upperPassage a f.1 := by
      rw [← ENNReal.coe_toNNReal ha.ne]
      exact ENNReal.coe_lt_coe.mpr (lt_of_not_ge hs)
    exact (le_level_before_upperPassage hs').trans (le_add_of_nonneg_right hle)

theorem measurableSet_bddAbove_range {X : Type*} [MeasurableSpace X] {y : X → Path}
    (hy : ∀ w, IsCadlag (y w)) (hm : ∀ t, Measurable fun w => y w t) :
    MeasurableSet {w | BddAbove (range (y w))} := by
  have hbefore (w : X) (a : ℝ) :
      upperPassage a (y w) = ⊤ ↔ ∀ t, y w t ≤ a := by
    constructor
    · intro he t
      by_contra! h
      exact ENNReal.coe_ne_top (top_le_iff.mp (he ▸ upperPassage_le_of_lt h))
    · intro h
      exact top_unique (le_iInf₂ fun t ht => ((h t).not_gt ht).elim)
  have he : {w | BddAbove (range (y w))} =
      ⋃ n : ℕ, {w | upperPassage n (y w) = ⊤} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, hbefore]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨n, hn⟩ := exists_nat_ge b
      exact ⟨n, fun t => (hb (mem_range_self t)).trans hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, forall_mem_range.mpr hn⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ => measurableSet_eq_fun
    (measurable_upperPassage measurable_const hm hy) measurable_const

theorem measurable_pathSup {X : Type*} [MeasurableSpace X] {y : X → Path}
    (hy : ∀ w, IsCadlag (y w)) (hm : ∀ t, Measurable fun w => y w t) :
    Measurable fun w => pathSup (y w) := by
  apply measurable_of_Ioi
  intro a
  let B : Set X := {w | BddAbove (range (y w))}
  let C : Set X := {w | upperPassage a (y w) < ⊤}
  have hB := measurableSet_bddAbove_range hy hm
  have hC : MeasurableSet C := measurableSet_lt
    (measurable_upperPassage measurable_const hm hy) measurable_const
  have he : (fun w => pathSup (y w)) ⁻¹' Ioi a =
      (B ∩ C) ∪ (if a < 0 then Bᶜ else ∅) := by
    ext w
    by_cases hb : w ∈ B
    · split_ifs <;> simp [hb, C, upperPassage_lt_top_iff_lt_sup hb]
    · have hsup : pathSup (y w) = sSup (∅ : Set ℝ) := ciSup_of_not_bddAbove hb
      split_ifs with ha <;> simp [hsup, hb, ha]
  rw [he]
  exact hB.inter hC |>.union (by split_ifs; exacts [hB.compl, MeasurableSet.empty])

end GrowthFragmentationArea.N9
