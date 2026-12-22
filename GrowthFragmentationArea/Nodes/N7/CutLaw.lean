/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N7.PassagePaths
public import GrowthFragmentationArea.Nodes.N7.ProductLaws

/-! # Law of the marked sums split at a finite passage -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N7

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 (cutPrefix restartedMother negJumpTime_ne_top_iff)
open BGW.Skorokhod (DLoc)

/-- The powers of the ranked negative jump sizes of the exponential driver. -/
noncomputable def driverWeights (q : ℝ) (f : DLoc) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (negJumpSize (expPath f.1) j ^ q)

theorem measurable_driverWeights (q : ℝ) (j : ℕ) :
    Measurable (fun f => driverWeights q f j) :=
  ((measurable_expPath_negJumpSize j).pow_const q).ennreal_ofReal

/-- The total marked jump weight of the exponential driver. -/
noncomputable def driverMarked (q : ℝ) (v : DLoc × Marks) : ℝ≥0∞ :=
  weightedMarks (driverWeights q v.1) v.2

theorem measurable_driverMarked (q : ℝ) : Measurable (driverMarked q) :=
  measurable_weightedMarks (fun j => (measurable_driverWeights q j).comp measurable_fst)
    measurable_snd

theorem driverMarked_eq_markedSum (q : ℝ) (hq : 0 < q) (f : DLoc) (Z : Marks) :
    driverMarked q (f, Z) = markedSum (expPath f.1) q Z univ :=
  (GrowthFragmentationArea.N6.markedSum_univ_eq _ hq _).symm

/-- Combine a prefix sum and a restart sum scaled by `b`. -/
noncomputable def affine (b : ℝ≥0∞) (v : ℝ≥0∞ × ℝ≥0∞) : ℝ≥0∞ := v.1 + b * v.2

theorem measurable_affine (b : ℝ≥0∞) : Measurable (affine b) :=
  measurable_fst.add (measurable_snd.const_mul b)

private theorem tsum_split_with_marks (p : CutPath) {q x : ℝ} (hq : 0 < q)
    (hfin : jumpPowerSum (expPath p.1.1) q ⊤ ≠ ⊤) (hx : p.1.1 p.2 = x)
    (Z : Marks) (Z' : (ℕ ⊕ ℕ) → ℝ)
    (hZ : ∀ i, nodeCutSelected p i → Z' i = Z (nodeCutRank p i)) :
    driverMarked q (p.1, Z) =
      affine (ENNReal.ofReal (Real.exp (x * q)))
        (driverMarked q (stoppedDriver p, Z' ∘ Sum.inl),
          driverMarked q (DLoc.shift p.2 p.1, Z' ∘ Sum.inr)) := by
  let f := cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤)
  let g := restartedMother 0 1 p.2 (p.1, ⊤)
  have he (f' : Path) (j : ℕ) (hj : negJumpTime f' j = ⊤) :
      ENNReal.ofReal (negJumpSize f' j ^ q) = 0 := by
    have hz := N20.negJumpSize_eq_zero_of_unranked
      (f := f') (j := j) (fun h => (negJumpTime_ne_top_iff.mpr h) hj)
    rw [hz, Real.zero_rpow hq.ne', ENNReal.ofReal_zero]
  have hl :
      (∑' j, ENNReal.ofReal (negJumpSize f j ^ q) * ENNReal.ofReal (Z (nodePastRank p j))) =
        ∑' j, ENNReal.ofReal (negJumpSize f j ^ q) * ENNReal.ofReal (Z' (Sum.inl j)) := by
    apply tsum_congr fun j => ?_
    by_cases hj : negJumpTime f j = ⊤
    · simp [he f j hj]
    · rw [hZ (Sum.inl j) hj]
      rfl
  have hr :
      (∑' j, ENNReal.ofReal (negJumpSize g j ^ q) * ENNReal.ofReal (Z (nodeFutureRank p j))) =
        ∑' j, ENNReal.ofReal (negJumpSize g j ^ q) * ENNReal.ofReal (Z' (Sum.inr j)) := by
    apply tsum_congr fun j => ?_
    by_cases hj : negJumpTime g j = ⊤
    · simp [he g j hj]
    · rw [hZ (Sum.inr j) hj]
      rfl
  change (∑' j, ENNReal.ofReal (negJumpSize (expPath p.1.1) j ^ q) * ENNReal.ofReal (Z j)) = _
  rw [tsum_nodeCutRank_eq_split p.1 p.2 hq hfin, hl, hr]
  have hg := tsum_restartedMother_eq_mul hx (q := q) (Z' ∘ Sum.inr)
  change (∑' j, ENNReal.ofReal (negJumpSize g j ^ q) * ENNReal.ofReal (Z' (Sum.inr j))) = _ at hg
  rw [hg]
  unfold affine driverMarked weightedMarks driverWeights
  simp only [expPath_stoppedDriver, Function.comp_apply, BGW.Skorokhod.DLoc.shift, hx]
  rfl

/-- The weighted sum of the entire path has the affine law obtained from the two
path marginals and independent fresh marks on each. -/
theorem map_driverMarked_split (P : Measure CutPath) (ρ : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]
    (L R : Measure DLoc) [IsFiniteMeasure L] [IsFiniteMeasure R] {q x : ℝ} (hq : 0 < q)
    (hfin : ∀ᵐ p ∂P, jumpPowerSum (expPath p.1.1) q ⊤ ≠ ⊤)
    (hhit : ∀ᵐ p ∂P, p.1.1 p.2 = x)
    (hpath : P.map (fun p => (stoppedDriver p, DLoc.shift p.2 p.1)) = L.prod R) :
    (P.prod (iidMarks ρ)).map (fun v => driverMarked q (v.1.1, v.2)) =
      (((L.prod (iidMarks ρ)).map (driverMarked q)).prod
        ((R.prod (iidMarks ρ)).map (driverMarked q))).map
          (affine (ENNReal.ofReal (Real.exp (x * q)))) := by
  let Q := iidMarks ρ
  let : IsProbabilityMeasure Q := by unfold Q iidMarks; infer_instance
  let B (p : CutPath) := (stoppedDriver p, DLoc.shift p.2 p.1)
  have hB : Measurable B := measurable_stoppedDriver.prodMk measurable_restartDriver
  let b := ENNReal.ofReal (Real.exp (x * q))
  let active (p : CutPath) (i : ℕ ⊕ ℕ) :=
    jumpPowerSum (expPath p.1.1) q ⊤ ≠ ⊤ ∧ nodeCutSelected p i
  have ha (i : ℕ ⊕ ℕ) : MeasurableSet {p : CutPath | active p i} :=
    (measurableSet_eq_fun ((measurable_jumpPowerSum_expPath q).comp measurable_fst)
      measurable_const).compl.inter (measurableSet_nodeCutSelected i)
  have hi (p : CutPath) : InjOn (nodeCutRank p) {i | active p i} := by
    intro i hi j hj hij
    exact nodeCutRank_injOn hq.le hi.1 hi.2 hj.2 hij
  let G (v : (DLoc × DLoc) × (Marks × Marks)) :=
    (driverMarked q (v.1.1, v.2.1), driverMarked q (v.1.2, v.2.2))
  have hG : Measurable G :=
    ((measurable_driverMarked q).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      ((measurable_driverMarked q).comp (measurable_fst.snd.prodMk measurable_snd.snd))
  have he :
      (P.prod Q).map (fun v => driverMarked q (v.1.1, v.2)) =
        (P.prod (Q.prod Q)).map ((affine b ∘ G) ∘ Prod.map B id) := by
    exact map_split_weightedMarks P ρ
      (fun p => driverWeights q (stoppedDriver p)) (fun p => driverWeights q (DLoc.shift p.2 p.1))
      (fun j => (measurable_driverWeights q j).comp measurable_stoppedDriver)
      (fun j => (measurable_driverWeights q j).comp measurable_restartDriver)
      nodeCutRank measurable_nodeCutRank active ha hi
      (fun a z => affine b (a, z)) (measurable_affine b)
      _ ((measurable_driverMarked q).comp (measurable_fst.fst.prodMk measurable_snd))
      (by
        filter_upwards [hfin, hhit] with p hf ht
        intro Z Z' hZ
        exact tsum_split_with_marks p hq hf ht Z Z' fun i hi' => hZ i ⟨hf, hi'⟩)
  rw [he, ← Measure.map_map ((measurable_affine b).comp hG) (hB.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hB measurable_id, Measure.map_id, hpath,
    ← Measure.map_map (measurable_affine b) hG,
    map_independent_weightedMarks L R Q _ _ (measurable_driverMarked q) (measurable_driverMarked q)]

end GrowthFragmentationArea.N7
