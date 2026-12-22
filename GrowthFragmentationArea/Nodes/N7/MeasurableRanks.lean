/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N7.SplitSum
public import GrowthFragmentationMartingales.Proofs.L32.PopulationMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N7

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6
open PlanarMapsGrowthFragmentations.TailAtomless (matchingRank matchingRank_spec measurable_matchingRank)
open BGW.Skorokhod (DLoc)

private noncomputable def expPathDLoc (f : DLoc) : DLoc :=
  ⟨expPath f.1, f.2.continuous_comp Real.continuous_exp⟩

private noncomputable def shiftDLoc (p : DLoc × ℝ≥0) : DLoc := DLoc.shift p.2 p.1

private noncomputable def stoppedMotherDLoc (p : DLoc × ℝ≥0) : DLoc :=
  stoppedMother (α := 0) zero_lt_one p.2 (p.1, ⊤)

private noncomputable def cutPrefixDLoc (p : DLoc × ℝ≥0) : DLoc :=
  ⟨cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤), by
    rw [cutPrefix_zero_one_eq]
    exact (stoppedMother (α := 0) zero_lt_one p.2 (p.1, ⊤)).2⟩

private theorem measurable_dloc_of_eval {α : Type*} [MeasurableSpace α] {F : α → DLoc}
    (h : ∀ t : ℝ≥0, Measurable (DLoc.eval t ∘ F)) : Measurable F := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap F
    (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp]
  exact (h t).comap_le

private theorem measurable_shiftDLoc : Measurable shiftDLoc := by
  apply measurable_dloc_of_eval
  intro u
  change Measurable (fun p : DLoc × ℝ≥0 => p.1.1 (p.2 + u) - p.1.1 p.2)
  exact (DLoc.measurable_eval₂.comp (measurable_fst.prodMk (measurable_snd.add_const u))).sub
    (DLoc.measurable_eval₂.comp (measurable_fst.prodMk measurable_snd))

private theorem measurable_expPathDLoc : Measurable expPathDLoc := by
  apply measurable_dloc_of_eval
  intro u
  change Measurable (fun f : DLoc => Real.exp (f.1 u))
  exact (DLoc.measurable_eval u).exp

private theorem measurable_stoppedMotherDLoc : Measurable stoppedMotherDLoc := by
  apply measurable_dloc_of_eval
  intro s
  change Measurable (fun p : DLoc × ℝ≥0 =>
    (stoppedMother (α := 0) zero_lt_one p.2 (p.1, ⊤)).1 s)
  simp_rw [stoppedMother_zero_one_val]
  exact (DLoc.measurable_eval₂.comp
    (measurable_fst.prodMk (measurable_const.min measurable_snd))).exp

private theorem measurable_cutPrefixDLoc : Measurable cutPrefixDLoc := by
  apply measurable_dloc_of_eval
  intro s
  change Measurable (fun p : DLoc × ℝ≥0 =>
    (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) s)
  rw [show (fun p : DLoc × ℝ≥0 => cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤) s) =
      fun p => (stoppedMother (α := 0) zero_lt_one p.2 (p.1, ⊤)).1 s by
    funext p; rw [cutPrefix_zero_one_eq]]
  exact (DLoc.measurable_eval s).comp measurable_stoppedMotherDLoc

theorem restartedMother_zero_one_eq_cellProcess (f : DLoc) (t : ℝ≥0) :
    restartedMother 0 1 t (f, ⊤) =
      cellProcess 0 (expPath f.1 t) (DLoc.shift t f).1 ⊤ := by
  funext s
  rw [restartedMother_zero_one_apply]
  rw [C67.homogeneous_cellProcess (DLoc.shift t f).2 (x := expPath f.1 t)
    (by rw [expPath]; exact Real.exp_pos _) s]
  simp only [expPath, DLoc.shift, Real.exp_sub]
  have hpos : Real.exp (f.1 t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hpos]

theorem measurable_expPath_negJumpTime (k : ℕ) :
    Measurable (fun f : DLoc => negJumpTime (expPath f.1) k) := by
  have h := (measurable_rankedNegJump_dloc k).1.comp measurable_expPathDLoc
  simpa only [expPathDLoc, Function.comp_def, Subtype.coe_mk] using h

theorem measurable_expPath_negJumpSize (k : ℕ) :
    Measurable (fun f : DLoc => negJumpSize (expPath f.1) k) := by
  have h := (measurable_rankedNegJump_dloc k).2.comp measurable_expPathDLoc
  simpa only [expPathDLoc, Function.comp_def, Subtype.coe_mk] using h

theorem measurable_restartedMother_ranks_joint (j : ℕ) :
    Measurable (fun p : DLoc × ℝ≥0 => negJumpTime (restartedMother 0 1 p.2 (p.1, ⊤)) j) ∧
      Measurable (fun p : DLoc × ℝ≥0 => negJumpSize (restartedMother 0 1 p.2 (p.1, ⊤)) j) := by
  have hx : Measurable (fun p : DLoc × ℝ≥0 => expPath p.1.1 p.2) :=
    (DLoc.measurable_eval₂.comp (measurable_fst.prodMk measurable_snd)).exp
  have hy : Measurable (fun p : DLoc × ℝ≥0 => DLoc.shift p.2 p.1) := measurable_shiftDLoc
  have hl : Measurable (fun _ : DLoc × ℝ≥0 => (⊤ : ℝ≥0∞)) := measurable_const
  have h := measurable_ranked_cellProcess (α := 0) hx hy hl j
  have h1 : Measurable (fun p : DLoc × ℝ≥0 =>
      negJumpTime (cellProcess 0 (expPath p.1.1 p.2) (DLoc.shift p.2 p.1).1 ⊤) j) := h.1
  have h2 : Measurable (fun p : DLoc × ℝ≥0 =>
      negJumpSize (cellProcess 0 (expPath p.1.1 p.2) (DLoc.shift p.2 p.1).1 ⊤) j) := h.2
  constructor
  · simpa only [restartedMother_zero_one_eq_cellProcess] using h1
  · simpa only [restartedMother_zero_one_eq_cellProcess] using h2

theorem measurable_cutPrefix_ranks_joint (j : ℕ) :
    Measurable (fun p : DLoc × ℝ≥0 =>
        negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j) ∧
      Measurable (fun p : DLoc × ℝ≥0 =>
        negJumpSize (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j) := by
  have h := measurable_rankedNegJump_dloc j
  have h' : Measurable (fun p : DLoc × ℝ≥0 => negJumpTime (cutPrefixDLoc p).1 j) ∧
      Measurable (fun p : DLoc × ℝ≥0 => negJumpSize (cutPrefixDLoc p).1 j) :=
    ⟨h.1.comp measurable_cutPrefixDLoc, h.2.comp measurable_cutPrefixDLoc⟩
  constructor
  · simpa only [cutPrefixDLoc, Subtype.coe_mk] using h'.1
  · simpa only [cutPrefixDLoc, Subtype.coe_mk] using h'.2

noncomputable def nodePastRank (p : DLoc × ℝ≥0) (j : ℕ) : ℕ :=
  matchingRank (fun k => birthCode (negJumpTime (expPath p.1.1) k))
    (birthCode (negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j))

noncomputable def nodeFutureRank (p : DLoc × ℝ≥0) (j : ℕ) : ℕ :=
  matchingRank (fun k => birthCode (negJumpTime (expPath p.1.1) k))
    (birthCode ((p.2 : ℝ≥0∞) + negJumpTime (restartedMother 0 1 p.2 (p.1, ⊤)) j))

def nodeCutSelected (p : DLoc × ℝ≥0) : CutDaughter → Prop
  | Sum.inl j => negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j ≠ ⊤
  | Sum.inr j => negJumpTime (restartedMother 0 1 p.2 (p.1, ⊤)) j ≠ ⊤

noncomputable def nodeCutRank (p : DLoc × ℝ≥0) : CutDaughter → ℕ
  | Sum.inl j => nodePastRank p j
  | Sum.inr j => nodeFutureRank p j

theorem measurable_nodePastRank (j : ℕ) :
    Measurable (fun p : DLoc × ℝ≥0 => nodePastRank p j) := by
  have hb (k : ℕ) : Measurable (fun p : DLoc × ℝ≥0 =>
      birthCode (negJumpTime (expPath p.1.1) k)) :=
    measurable_birthCode.comp ((measurable_expPath_negJumpTime k).comp measurable_fst)
  have ht : Measurable (fun p : DLoc × ℝ≥0 =>
      birthCode (negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j)) :=
    measurable_birthCode.comp (measurable_cutPrefix_ranks_joint j).1
  exact measurable_matchingRank hb ht

theorem measurable_nodeFutureRank (j : ℕ) :
    Measurable (fun p : DLoc × ℝ≥0 => nodeFutureRank p j) := by
  have hb (k : ℕ) : Measurable (fun p : DLoc × ℝ≥0 =>
      birthCode (negJumpTime (expPath p.1.1) k)) :=
    measurable_birthCode.comp ((measurable_expPath_negJumpTime k).comp measurable_fst)
  have ht : Measurable (fun p : DLoc × ℝ≥0 =>
      birthCode ((p.2 : ℝ≥0∞) + negJumpTime (restartedMother 0 1 p.2 (p.1, ⊤)) j)) :=
    measurable_birthCode.comp ((measurable_coe_nnreal_ennreal.comp measurable_snd).add
      (measurable_restartedMother_ranks_joint j).1)
  exact measurable_matchingRank hb ht

theorem measurable_nodeCutRank :
    ∀ i : CutDaughter, Measurable (fun p : DLoc × ℝ≥0 => nodeCutRank p i) := by
  intro i
  cases i with
  | inl j => exact measurable_nodePastRank j
  | inr j => exact measurable_nodeFutureRank j

theorem measurableSet_nodeCutSelected :
    ∀ i : CutDaughter, MeasurableSet {p : DLoc × ℝ≥0 | nodeCutSelected p i} := by
  intro i
  cases i with
  | inl j =>
    have hm := (measurable_cutPrefix_ranks_joint j).1
    exact (measurableSet_eq_fun hm measurable_const).compl
  | inr j =>
    have hm := (measurable_restartedMother_ranks_joint j).1
    exact (measurableSet_eq_fun hm measurable_const).compl

theorem nodePastRank_spec {p : DLoc × ℝ≥0} {q : ℝ} (hq : 0 ≤ q)
    (hfin : jumpPowerSum (expPath p.1.1) q ⊤ ≠ ⊤) {j : ℕ}
    (hj : negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j ≠ ⊤) :
    negJumpTime (expPath p.1.1) (nodePastRank p j) =
        negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j ∧
      negJumpSize (expPath p.1.1) (nodePastRank p j) =
        negJumpSize (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j := by
  have hfin' : jumpPowerSum (motherPath 0 1 (p.1, ⊤)) q ⊤ ≠ ⊤ := by
    rwa [motherPath_zero_one_eq_expPath]
  obtain ⟨e, he⟩ := exists_equiv_cutPrefix (α := 0) (x := 1) (q := q)
    zero_lt_one hq p.2 (p.1, ⊤) hfin'
  let i : {j : ℕ // negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j ≤ (p.2 : ℝ≥0∞)} :=
    ⟨j, negJumpTime_cutPrefix_finite_le p.1 p.2 hj⟩
  let k : ℕ := (e i : ℕ)
  have hkTime0 : negJumpTime (motherPath 0 1 (p.1, ⊤)) k =
      negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j := (he i).1
  have hkSize0 : negJumpSize (motherPath 0 1 (p.1, ⊤)) k =
      negJumpSize (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j := (he i).2.1
  rw [motherPath_zero_one_eq_expPath] at hkTime0 hkSize0
  have hex : ∃ m, birthCode (negJumpTime (expPath p.1.1) m) =
      birthCode (negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j) :=
    ⟨k, congrArg birthCode hkTime0⟩
  have htime : negJumpTime (expPath p.1.1) (nodePastRank p j) =
      negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j :=
    birthCode_injective (matchingRank_spec hex)
  have hne : negJumpTime (expPath p.1.1) (nodePastRank p j) ≠ ⊤ := by
    rw [htime]; exact hj
  have hidx : nodePastRank p j = k :=
    rank_eq_of_time_eq hne (htime.trans hkTime0.symm)
  exact ⟨htime, by rw [hidx, hkSize0]⟩

theorem nodeFutureRank_spec {p : DLoc × ℝ≥0} {q : ℝ} (hq : 0 ≤ q)
    (hfin : jumpPowerSum (expPath p.1.1) q ⊤ ≠ ⊤) {j : ℕ}
    (hj : negJumpTime (restartedMother 0 1 p.2 (p.1, ⊤)) j ≠ ⊤) :
    negJumpTime (expPath p.1.1) (nodeFutureRank p j) =
        (p.2 : ℝ≥0∞) + negJumpTime (restartedMother 0 1 p.2 (p.1, ⊤)) j ∧
      negJumpSize (expPath p.1.1) (nodeFutureRank p j) =
        negJumpSize (restartedMother 0 1 p.2 (p.1, ⊤)) j := by
  have hpos : 0 < motherPath 0 1 (p.1, ⊤) p.2 := by
    rw [motherPath_zero_one_eq_expPath]
    exact Real.exp_pos _
  have hfin' : jumpPowerSum (motherPath 0 1 (p.1, ⊤)) q ⊤ ≠ ⊤ := by
    rwa [motherPath_zero_one_eq_expPath]
  obtain ⟨e, he⟩ := exists_equiv_restartedMother_ranks (α := 0) (x := 1) (q := q)
    zero_lt_one hq (p.1, ⊤) hpos hfin'
  let i : {j : ℕ // ∃ s, IsRankedNegJump (restartedMother 0 1 p.2 (p.1, ⊤)) j s} :=
    ⟨j, negJumpTime_ne_top_iff.mp hj⟩
  let k : ℕ := (e i : ℕ)
  have hkTime0 : negJumpTime (motherPath 0 1 (p.1, ⊤)) k =
      (p.2 : ℝ≥0∞) + negJumpTime (restartedMother 0 1 p.2 (p.1, ⊤)) j := (he i).1
  have hkSize0 : negJumpSize (motherPath 0 1 (p.1, ⊤)) k =
      negJumpSize (restartedMother 0 1 p.2 (p.1, ⊤)) j := (he i).2
  rw [motherPath_zero_one_eq_expPath] at hkTime0 hkSize0
  have hex : ∃ m, birthCode (negJumpTime (expPath p.1.1) m) =
      birthCode ((p.2 : ℝ≥0∞) + negJumpTime (restartedMother 0 1 p.2 (p.1, ⊤)) j) :=
    ⟨k, congrArg birthCode hkTime0⟩
  have htime : negJumpTime (expPath p.1.1) (nodeFutureRank p j) =
      (p.2 : ℝ≥0∞) + negJumpTime (restartedMother 0 1 p.2 (p.1, ⊤)) j :=
    birthCode_injective (matchingRank_spec hex)
  have hne : negJumpTime (expPath p.1.1) (nodeFutureRank p j) ≠ ⊤ := by
    rw [htime]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hj⟩
  have hidx : nodeFutureRank p j = k :=
    rank_eq_of_time_eq hne (htime.trans hkTime0.symm)
  exact ⟨htime, by rw [hidx, hkSize0]⟩

theorem nodeCutRank_injOn {p : DLoc × ℝ≥0} {q : ℝ} (hq : 0 ≤ q)
    (hfin : jumpPowerSum (expPath p.1.1) q ⊤ ≠ ⊤) :
    InjOn (nodeCutRank p) {i : CutDaughter | nodeCutSelected p i} := by
  classical
  intro i hi j hj hij
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      change nodePastRank p a = nodePastRank p b at hij
      have hta := (nodePastRank_spec hq hfin hi).1
      have htb := (nodePastRank_spec hq hfin hj).1
      have heq : negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) a =
          negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) b := by
        rw [← hta, ← htb, hij]
      exact congrArg Sum.inl (rank_eq_of_time_eq (f := cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤))
        hi heq)
    | inr b =>
      change nodePastRank p a = nodeFutureRank p b at hij
      have hta := (nodePastRank_spec hq hfin hi).1
      have htb := (nodeFutureRank_spec hq hfin hj).1
      have hle : negJumpTime (expPath p.1.1) (nodePastRank p a) ≤ (p.2 : ℝ≥0∞) := by
        rw [hta]
        exact negJumpTime_cutPrefix_finite_le p.1 p.2 hi
      have hgt : (p.2 : ℝ≥0∞) < negJumpTime (expPath p.1.1) (nodeFutureRank p b) := by
        rw [htb]
        refine ENNReal.lt_add_right ENNReal.coe_ne_top ?_
        obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hj
        have hpos : 0 < negJump (restartedMother 0 1 p.2 (p.1, ⊤)) s := hs.1
        have hs0 : 0 < s := by
          rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with h | h
          · exfalso
            rw [← h, negJump_zero] at hpos
            exact lt_irrefl _ hpos
          · exact h
        rw [negJumpTime_of_rank hs]
        exact ENNReal.coe_ne_zero.mpr hs0.ne'
      rw [← hij] at hgt
      exact (hgt.not_ge hle).elim
  | inr a =>
    cases j with
    | inl b =>
      change nodeFutureRank p a = nodePastRank p b at hij
      have hta := (nodeFutureRank_spec hq hfin hi).1
      have htb := (nodePastRank_spec hq hfin hj).1
      have hgt : (p.2 : ℝ≥0∞) < negJumpTime (expPath p.1.1) (nodeFutureRank p a) := by
        rw [hta]
        refine ENNReal.lt_add_right ENNReal.coe_ne_top ?_
        obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hi
        have hpos : 0 < negJump (restartedMother 0 1 p.2 (p.1, ⊤)) s := hs.1
        have hs0 : 0 < s := by
          rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with h | h
          · exfalso
            rw [← h, negJump_zero] at hpos
            exact lt_irrefl _ hpos
          · exact h
        rw [negJumpTime_of_rank hs]
        exact ENNReal.coe_ne_zero.mpr hs0.ne'
      have hle : negJumpTime (expPath p.1.1) (nodePastRank p b) ≤ (p.2 : ℝ≥0∞) := by
        rw [htb]
        exact negJumpTime_cutPrefix_finite_le p.1 p.2 hj
      rw [hij] at hgt
      exact (hgt.not_ge hle).elim
    | inr b =>
      change nodeFutureRank p a = nodeFutureRank p b at hij
      have hta := (nodeFutureRank_spec hq hfin hi).1
      have htb := (nodeFutureRank_spec hq hfin hj).1
      have heq_add : (p.2 : ℝ≥0∞) + negJumpTime (restartedMother 0 1 p.2 (p.1, ⊤)) a =
          (p.2 : ℝ≥0∞) + negJumpTime (restartedMother 0 1 p.2 (p.1, ⊤)) b := by
        rw [← hta, ← htb, hij]
      have heq := (ENNReal.add_right_inj ENNReal.coe_ne_top).mp heq_add
      exact congrArg Sum.inr (rank_eq_of_time_eq (f := restartedMother 0 1 p.2 (p.1, ⊤)) hi heq)



theorem nodePastRank_eq_pastRank {p : DLoc × ℝ≥0} {q : ℝ} (hq : 0 ≤ q)
    (hfin : jumpPowerSum (expPath p.1.1) q ⊤ ≠ ⊤) {j : ℕ}
    (hj : negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j ≠ ⊤) :
    nodePastRank p j = pastRank (α := 0) zero_lt_one p.2 (p.1, ⊤) j := by
  have hfin' : jumpPowerSum (motherPath 0 1 (p.1, ⊤)) q ⊤ ≠ ⊤ := by
    rwa [motherPath_zero_one_eq_expPath]
  obtain ⟨e, he⟩ := exists_equiv_cutPrefix (α := 0) (x := 1) (q := q)
    zero_lt_one hq p.2 (p.1, ⊤) hfin'
  let i : {j : ℕ // negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j ≤ (p.2 : ℝ≥0∞)} :=
    ⟨j, negJumpTime_cutPrefix_finite_le p.1 p.2 hj⟩
  have hsel : pastRankSelected (α := 0) zero_lt_one p.2 (p.1, ⊤) j := by
    refine ⟨?_, ?_⟩
    · simpa only [cutPrefix_zero_one_eq] using hj
    · let k : ℕ := (e i : ℕ)
      have hk : negJumpTime (motherPath 0 1 (p.1, ⊤)) k =
          negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j := (he i).1
      refine ⟨k, ?_⟩
      rwa [cutPrefix_zero_one_eq] at hk
  have hpast' : negJumpTime (expPath p.1.1)
        (pastRank (α := 0) zero_lt_one p.2 (p.1, ⊤) j) =
      negJumpTime (cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)) j := by
    have h := pastRank_spec hsel
    rw [motherPath_zero_one_eq_expPath] at h
    simpa only [← cutPrefix_zero_one_eq] using h
  have hnode := (nodePastRank_spec hq hfin hj).1
  have hne : negJumpTime (expPath p.1.1) (nodePastRank p j) ≠ ⊤ := by
    rw [hnode]; exact hj
  apply rank_eq_of_time_eq (f := expPath p.1.1) hne
  rw [hnode, hpast']

theorem nodeFutureRank_eq_futureRank {p : DLoc × ℝ≥0} {q : ℝ} (hq : 0 ≤ q)
    (hfin : jumpPowerSum (expPath p.1.1) q ⊤ ≠ ⊤) {j : ℕ}
    (hj : negJumpTime (restartedMother 0 1 p.2 (p.1, ⊤)) j ≠ ⊤) :
    nodeFutureRank p j = futureRank 0 1 p.2 (p.1, ⊤) j := by
  have hpos : 0 < motherPath 0 1 (p.1, ⊤) p.2 := by
    rw [motherPath_zero_one_eq_expPath]
    exact Real.exp_pos _
  have hfin' : jumpPowerSum (motherPath 0 1 (p.1, ⊤)) q ⊤ ≠ ⊤ := by
    rwa [motherPath_zero_one_eq_expPath]
  have hsel := (futureRank_selected_of_realized (α := 0) (x := 1) (q := q)
    zero_lt_one hq (p.1, ⊤) hpos hfin' hj).1
  have hfut' : negJumpTime (expPath p.1.1) (futureRank 0 1 p.2 (p.1, ⊤) j) =
      (p.2 : ℝ≥0∞) + negJumpTime (restartedMother 0 1 p.2 (p.1, ⊤)) j := by
    have h := futureRank_spec hsel
    rwa [motherPath_zero_one_eq_expPath] at h
  have hnode := (nodeFutureRank_spec hq hfin hj).1
  have hne : negJumpTime (expPath p.1.1) (nodeFutureRank p j) ≠ ⊤ := by
    rw [hnode]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hj⟩
  apply rank_eq_of_time_eq (f := expPath p.1.1) hne
  rw [hnode, hfut']


theorem tsum_restartedMother_eq_mul {f : DLoc} {t : ℝ≥0} {x : ℝ} (ht : f.1 t = x)
    {q : ℝ} (Z : ℕ → ℝ) :
    (∑' j, ENNReal.ofReal (negJumpSize (restartedMother 0 1 t (f, ⊤)) j ^ q) *
        ENNReal.ofReal (Z j)) =
      ENNReal.ofReal (Real.exp (x * q)) *
        (∑' j, ENNReal.ofReal
            (negJumpSize (expPath (fun s : ℝ≥0 => f.1 (t + s) - x)) j ^ q) *
          ENNReal.ofReal (Z j)) := by
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  rw [negJumpSize_restartedMother_eq_mul ht j]
  have hz : 0 ≤ negJumpSize (expPath (fun s : ℝ≥0 => f.1 (t + s) - x)) j :=
    GrowthFragmentationArea.N6.negJumpSize_nonneg _ j
  have hpow : (Real.exp x * negJumpSize (expPath (fun s : ℝ≥0 => f.1 (t + s) - x)) j) ^ q =
      Real.exp (x * q) *
        negJumpSize (expPath (fun s : ℝ≥0 => f.1 (t + s) - x)) j ^ q := by
    rw [Real.mul_rpow (Real.exp_pos x).le hz, ← Real.exp_mul]
  rw [hpow, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

theorem tsum_nodeCutRank_eq_split (f : DLoc) (t : ℝ≥0) {q : ℝ} (hq : 0 < q)
    (hfin : jumpPowerSum (expPath f.1) q ⊤ ≠ ⊤) (Z : ℕ → ℝ) :
    (∑' k, ENNReal.ofReal (negJumpSize (expPath f.1) k ^ q) * ENNReal.ofReal (Z k)) =
      (∑' j, ENNReal.ofReal (negJumpSize (cutPrefix (α := 0) zero_lt_one t (f, ⊤)) j ^ q) *
        ENNReal.ofReal (Z (nodePastRank (f, t) j))) +
      (∑' j, ENNReal.ofReal (negJumpSize (restartedMother 0 1 t (f, ⊤)) j ^ q) *
        ENNReal.ofReal (Z (nodeFutureRank (f, t) j))) := by
  rw [tsum_ranked_eq_split f t hq hfin Z]
  congr 1
  · apply tsum_congr
    intro j
    by_cases hj : negJumpTime (cutPrefix (α := 0) zero_lt_one t (f, ⊤)) j = ⊤
    · have h0 : negJumpSize (cutPrefix (α := 0) zero_lt_one t (f, ⊤)) j = 0 :=
        N20.negJumpSize_eq_zero_of_unranked
          (fun h => (negJumpTime_ne_top_iff.mpr h) hj)
      rw [h0]
      simp only [Real.zero_rpow hq.ne', ENNReal.ofReal_zero, zero_mul]
    · rw [nodePastRank_eq_pastRank (p := (f, t)) (q := q) hq.le hfin hj]
  · apply tsum_congr
    intro j
    by_cases hj : negJumpTime (restartedMother 0 1 t (f, ⊤)) j = ⊤
    · have h0 : negJumpSize (restartedMother 0 1 t (f, ⊤)) j = 0 :=
        N20.negJumpSize_eq_zero_of_unranked
          (fun h => (negJumpTime_ne_top_iff.mpr h) hj)
      rw [h0]
      simp only [Real.zero_rpow hq.ne', ENNReal.ofReal_zero, zero_mul]
    · rw [nodeFutureRank_eq_futureRank (p := (f, t)) (q := q) hq.le hfin hj]



theorem jumpPowerSum_expPath_eq_driver (f : DLoc) (q : ℝ) :
    jumpPowerSum (expPath f.1) q ⊤ = N5.driverJumpPowerSum q f.1 ⊤ ⊤ := by
  have h := N5.jumpPowerSum_top_eq_driver (α := 0) (x := 1) (ζ := ⊤) f.2 zero_lt_one q
  have he : cellProcess 0 1 f.1 ⊤ = expPath f.1 := by
    funext t
    simpa [expPath] using C67.homogeneous_cellProcess f.2 zero_lt_one t
  rw [he, Real.one_rpow, ENNReal.ofReal_one, one_mul] at h
  exact h

theorem measurable_jumpPowerSum_expPath (q : ℝ) :
    Measurable (fun f : DLoc => jumpPowerSum (expPath f.1) q ⊤) := by
  have h := (N5.measurable_driverJumpPowerSum q ⊤).comp
    ((measurable_const : Measurable fun _ : DLoc => (⊤ : ℝ≥0∞)).prodMk
      (measurable_id : Measurable (fun f : DLoc => f)))
  have h' : Measurable (fun f : DLoc => N5.driverJumpPowerSum q f.1 ⊤ ⊤) := by
    simpa only [Function.comp_def, id_eq] using h
  simpa only [jumpPowerSum_expPath_eq_driver] using h'

theorem sum_negJumpSize_rpow_ne_top_of_jumpPowerSum {f : DLoc} {q : ℝ} (hq : 0 < q)
    (hfin : jumpPowerSum (expPath f.1) q ⊤ ≠ ⊤) :
    (∑' j, ENNReal.ofReal (negJumpSize (expPath f.1) j ^ q)) ≠ ⊤ := by
  have hfin' : jumpPowerSum (cellProcess 0 1 f.1 ⊤) q ⊤ ≠ ⊤ := by
    have he : cellProcess 0 1 f.1 ⊤ = expPath f.1 := by
      funext t
      simpa [expPath] using C67.homogeneous_cellProcess f.2 zero_lt_one t
    rwa [he]
  have h := N19.sum_ranked_weights (α := 0) (z := 1) (y := f.1) (l := ⊤) (q := q) (q₀ := q)
    f.2 hq.le hfin'
  rw [show N19.sizeWeight q 1 = 1 by simp [N19.sizeWeight], one_mul] at h
  have he : cellProcess 0 1 f.1 ⊤ = expPath f.1 := by
    funext t
    simpa [expPath] using C67.homogeneous_cellProcess f.2 zero_lt_one t
  rw [he] at h
  have hsize (j : ℕ) : N19.sizeWeight q (negJumpSize (expPath f.1) j) =
      ENNReal.ofReal (negJumpSize (expPath f.1) j ^ q) := by
    unfold N19.sizeWeight
    by_cases hpos : 0 < negJumpSize (expPath f.1) j
    · simp [hpos]
    · have h0 : negJumpSize (expPath f.1) j = 0 :=
        le_antisymm (le_of_not_gt hpos) (GrowthFragmentationArea.N6.negJumpSize_nonneg _ _)
      simp [h0, Real.zero_rpow hq.ne']
  simp_rw [hsize] at h
  rw [← jumpPowerSum_expPath_eq_driver] at h
  simpa only [h] using hfin

end GrowthFragmentationArea.N7
