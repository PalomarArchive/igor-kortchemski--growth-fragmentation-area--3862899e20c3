/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N6.EveSystem
public import GrowthFragmentationMartingales.Proofs.C67.Index
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionRanks
public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays
public import GrowthFragmentationMartingales.Proofs.Entrance.CycleLaw
public import GrowthFragmentationMartingales.Proofs.T33.ShiftedLaw
public import GrowthFragmentationMartingales.Proofs.DriverLLN.Basic
public import GrowthFragmentationMartingales.Proofs.L23.LimitMoments

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N6

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 (KilledDriver)

theorem markedSum_univ_eq (f : Path) {q : ℝ} (hq : 0 < q) (Z : ℕ → ℝ) :
    markedSum f q Z univ =
      ∑' j, ENNReal.ofReal (negJumpSize f j ^ q) * ENNReal.ofReal (Z j) := by
  classical
  have hw : windowJump f univ = negJump f := by funext s; simp [windowJump]
  unfold markedSum
  rw [hw]
  apply tsum_congr
  intro j
  change (if h : ∃ t, IsRankedNegJump f j t then
    ENNReal.ofReal (negJump f h.choose ^ q) * ENNReal.ofReal (Z j) else 0) = _
  split_ifs with h
  · rw [GrowthFragmentationMartingales.N6.negJumpSize_of_rank h.choose_spec]
  · simp [negJumpSize, h, Real.zero_rpow hq.ne']

theorem daughterWeight_eq_ranked {q : ℝ} (hq : 0 < q) (α : ℝ) (j : ℕ) (d : KilledDriver) :
    N19.daughterWeight α q j d =
      ENNReal.ofReal (negJumpSize (cellProcess α 1 d.1.1 d.2) j ^ q) := by
  unfold N19.daughterWeight N19.sizeWeight
  split_ifs with h
  · rfl
  · have he := le_antisymm (le_of_not_gt h) (negJumpSize_nonneg _ j)
    simp [he, Real.zero_rpow hq.ne']

theorem markedSum_eq_ranked_cell {y : Path} (hy : IsCadlag y) {q : ℝ} (hq : 0 < q)
    (α : ℝ) (Z : ℕ → ℝ) :
    markedSum (expPath y) q Z univ =
      ∑' j, N19.daughterWeight α q j (⟨y, hy⟩, ⊤) * ENNReal.ofReal (Z j) := by
  have he : cellProcess 0 1 y ⊤ = expPath y := by
    funext t
    rw [C67.homogeneous_cellProcess hy zero_lt_one, one_mul, expPath]
  rw [markedSum_univ_eq _ hq, ← he]
  exact tsum_congr fun j => by
    rw [daughterWeight_eq_ranked hq]
    change ENNReal.ofReal (negJumpSize (cellProcess 0 1 y ⊤) j ^ q) * _ =
      ENNReal.ofReal (negJumpSize (cellProcess α 1 y ⊤) j ^ q) * _
    rw [C67.negJumpSize_index_eq hy j]

noncomputable def markedObservation (q : ℝ) (d : KilledDriver × (ℕ → ℝ)) : ℝ :=
    (∑' j, N19.daughterWeight 0 q j d.1 * ENNReal.ofReal (d.2 j)).toReal

theorem measurable_markedObservation (q : ℝ) : Measurable (markedObservation q) := ENNReal.measurable_toReal.comp <| Measurable.tsum fun j =>
    ((N19.measurable_daughterWeight 0 q j).comp measurable_fst).mul
      (ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_snd))

theorem map_markedSum_product {c cm : Characteristics} {q : ℝ}
    (hq : 0 < q) (hr : c.kappa q = 0) (hs : cm.IsShiftOf c q)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} {η : Ω' → Path}
      {ζ : Ω' → ℝ≥0∞} {Z : Ω' → ℕ → ℝ} (h : IsAreaMarked cm μ A η ζ Z ν) :
      ν.map (fun w => (markedSum (expPath (η w)) q (Z w) univ).toReal) =
        ((ν.map fun w => (N4.driverPath h.isDriver w, ζ w)).prod (ν.map Z)).map (markedObservation q) := by
    let := h.isDriver.isProbabilityMeasure
    let D (w : Ω') : KilledDriver := (N4.driverPath h.isDriver w, ζ w)
    have hD : Measurable D :=
      (N4.measurable_driverPath h.isDriver).prodMk h.isDriver.measurable_lifetime
    have hind : IndepFun Z D ν := by
      have he : (inferInstance : MeasurableSpace KilledDriver).comap D =
          (inferInstance : MeasurableSpace (Path × ℝ≥0∞)).comap (fun w => (η w, ζ w)) := by
        rw [Prod.instMeasurableSpace, Prod.instMeasurableSpace,
          MeasurableSpace.comap_prodMk, MeasurableSpace.comap_prodMk]
        congr 1
        let g := N4.driverPath h.isDriver
        let v : BGW.Skorokhod.DLoc → Path := fun f => f.1
        change (inferInstance : MeasurableSpace BGW.Skorokhod.DLoc).comap g =
          (inferInstance : MeasurableSpace Path).comap (v ∘ g)
        exact (congrArg (MeasurableSpace.comap g) N17.dloc_measurableSpace_eq_comap).trans
          MeasurableSpace.comap_comp
      have hh := h.indepFun
      unfold IndepFun Kernel.IndepFun at hh ⊢
      rw [he]
      exact hh
    rw [← hind.symm.map_prod_eq_prod_map_map hD.aemeasurable h.measurable_marks.aemeasurable,
      Measure.map_map (measurable_markedObservation q) (hD.prodMk h.measurable_marks)]
    apply Measure.map_congr
    filter_upwards [DriverLLN.ae_lifetime_eq_top cm η ζ ν h.isDriver
      (N13.killing_eq_zero_of_shift hr hs)] with w hw
    exact congrArg ENNReal.toReal (by
      simpa only [D, N4.driverPath, hw, markedObservation, Function.comp_def] using
        markedSum_eq_ranked_cell (h.isDriver.cadlag w) hq 0 (Z w))

end GrowthFragmentationArea.N6
