/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N4Passage
public import GrowthFragmentationArea.Nodes.N7.MeasurableRanks
public import GrowthFragmentationMartingales.Proofs.Entrance.CanonicalWindow
public import GrowthFragmentationMartingales.Proofs.S42.StoppedMarks

/-! # Stopped and restarted paths for Lemma 3.2 (LB) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N7

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 (cutPrefix negJump_stop stoppedMother)
open GrowthFragmentationMartingales.N17
open BGW.Skorokhod (DLoc)

/-- A càdlàg driver together with a finite cutoff. -/
abbrev CutPath := DLoc × ℝ≥0

/-- Stop the driver at the cutoff carried by the pair. -/
noncomputable def stoppedDriver (p : CutPath) : DLoc :=
  ⟨fun s => p.1.1 (min s p.2), PlanarMapsGrowthFragmentations.isCadlag_comp_monotone
    p.1.2 (continuous_id.min continuous_const) (fun _ _ h => min_le_min_right _ h)⟩

theorem measurable_dloc_coe : Measurable (fun f : DLoc => f.1) :=
  measurable_pi_iff.mpr DLoc.measurable_eval

private theorem measurable_dloc_of_raw {A : Type*} [MeasurableSpace A] {f : A → DLoc}
    (h : Measurable (fun a => (f a).1)) : Measurable f := by
  simpa only [Function.comp_def, windowDriver_coe] using measurable_windowDriver.comp h

theorem measurable_stoppedDriver : Measurable stoppedDriver := by
  apply measurable_dloc_of_raw
  exact measurable_pi_iff.mpr fun s => DLoc.measurable_eval₂.comp
    (measurable_fst.prodMk (measurable_const.min measurable_snd))

theorem measurable_restartDriver : Measurable (fun p : CutPath => DLoc.shift p.2 p.1) := by
  apply measurable_dloc_of_raw
  exact measurable_pi_iff.mpr fun s =>
    (DLoc.measurable_eval₂.comp (measurable_fst.prodMk (measurable_snd.add_const s))).sub
      DLoc.measurable_eval₂

theorem expPath_stoppedDriver (p : CutPath) :
    expPath (stoppedDriver p).1 = cutPrefix (α := 0) zero_lt_one p.2 (p.1, ⊤) := by
  funext s
  rw [cutPrefix_zero_one_eq, stoppedMother_zero_one_val]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics} {ν : Measure Ω}
  {η : Ω → Path} {ζ : Ω → ℝ≥0∞}

theorem measurable_passageAbove (hη : IsDriver c η ζ ν) {x : ℝ} (hx : 0 < x) :
    Measurable (fun w => passageAbove (η w) x) := by
  simpa only [passageAbove_eq_upperPassage (hη.zero _) hx] using
    (measurable_upperPassage (a := fun _ : Ω => x) measurable_const hη.measurable hη.cadlag)

/-- The driver and the finite-time readout of its first passage. -/
noncomputable def driverCut (hη : IsDriver c η ζ ν) (x : ℝ) (w : Ω) : CutPath :=
  (GrowthFragmentationMartingales.N4.driverPath hη w, (passageAbove (η w) x).toNNReal)

theorem measurable_driverCut (hη : IsDriver c η ζ ν) {x : ℝ} (hx : 0 < x) :
    Measurable (driverCut hη x) :=
  (GrowthFragmentationMartingales.N4.measurable_driverPath hη).prodMk
    ((measurable_passageAbove hη hx).ennreal_toNNReal)

private theorem stoppedDriver_eq_prePassage (hη : IsDriver c η ζ ν) {x : ℝ} {w : Ω}
    (hfin : passageAbove (η w) x < ⊤)
    (hhit : η w (passageAbove (η w) x).toNNReal = x) :
    (stoppedDriver (driverCut hη x w)).1 = prePassage (η w) x := by
  have ht := ENNReal.coe_toNNReal hfin.ne
  funext s
  change η w (min s (passageAbove (η w) x).toNNReal) = _
  rw [prePassage]
  have hcmp : (s : ℝ≥0∞) < passageAbove (η w) x ↔ s < (passageAbove (η w) x).toNNReal := by
    nth_rw 1 [← ht]
    exact ENNReal.coe_lt_coe
  by_cases hs : s < (passageAbove (η w) x).toNNReal
  · rw [min_eq_left hs.le, ite_eq_left (hcmp.mpr hs)]
  · rw [min_eq_right (le_of_not_gt hs), ite_eq_right (fun hs' => hs (hcmp.mp hs')), hhit]

private theorem negJump_expPath_at_passage_eq_zero {f : DLoc} {x : ℝ} (h0 : f.1 0 = 0)
    (hx : 0 < x) (hfin : passageAbove f.1 x < ⊤)
    (hhit : f.1 (passageAbove f.1 x).toNNReal = x) :
    negJump (expPath f.1) (passageAbove f.1 x).toNNReal = 0 := by
  let t := (passageAbove f.1 x).toNNReal
  have ht : 0 < t := by
    by_contra! h
    change f.1 t = x at hhit
    rw [le_antisymm h zero_le, h0] at hhit
    exact hx.ne' hhit.symm
  have hleft := N28.leftLim_le_of_le_upperPassage f.2 ht
    ((ENNReal.coe_toNNReal hfin.ne).trans (passageAbove_eq_upperPassage h0 hx)).le
  have hlim : Function.leftLim (expPath f.1) t = Real.exp (Function.leftLim f.1 t) := by
    let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    exact leftLim_eq_of_tendsto
      (Real.continuous_exp.continuousAt.tendsto.comp (f.2.tendsto_nhdsLT_leftLim t))
  rw [negJump, hlim]
  have hle : Real.exp (Function.leftLim f.1 t) ≤ expPath f.1 t :=
    Real.exp_le_exp.mpr (hleft.trans_eq hhit.symm)
  exact ite_eq_right (fun h => hle.not_gt h.2)

/-- A finite continuous passage gives exactly the strict window of negative jumps. -/
theorem markedSum_before_eq_stopped (hη : IsDriver c η ζ ν) {x q : ℝ} (hx : 0 < x)
    {w : Ω} (hfin : passageAbove (η w) x < ⊤)
    (hhit : η w (passageAbove (η w) x).toNNReal = x) (Z : ℕ → ℝ) :
    markedSum (expPath (η w)) q Z (Iio (passageAbove (η w) x)) =
      markedSum (expPath (stoppedDriver (driverCut hη x w)).1) q Z univ := by
  classical
  let f := GrowthFragmentationMartingales.N4.driverPath hη w
  let t := (passageAbove (η w) x).toNNReal
  have hzero := negJump_expPath_at_passage_eq_zero (f := f) (hη.zero w) hx hfin hhit
  have hcad : IsCadlag (fun s => expPath f.1 (min s t)) :=
    (stoppedDriver (f, t)).2.continuous_comp Real.continuous_exp
  have hw : windowJump (expPath (η w)) (Iio (passageAbove (η w) x)) =
      windowJump (expPath (stoppedDriver (driverCut hη x w)).1) univ := by
    funext s
    unfold windowJump
    simp only [mem_Iio, mem_univ, ite_true]
    change (if (s : ℝ≥0∞) < passageAbove (η w) x then negJump (expPath f.1) s else 0) =
      negJump (fun r => expPath f.1 (min r t)) s
    rw [negJump_stop hcad]
    have he : (s : ℝ≥0∞) < passageAbove (η w) x ↔ s < t := by
      rw [← ENNReal.coe_toNNReal hfin.ne, ENNReal.coe_lt_coe]
    rcases lt_trichotomy s t with hs | hs | hs
    · rw [ite_eq_left (he.mpr hs), ite_eq_left hs.le]
    · rw [ite_eq_right (fun h => (he.mp h).ne hs), ite_eq_left hs.le, hs]
      exact hzero.symm
    · rw [ite_eq_right (fun h => hs.not_gt (he.mp h)), ite_eq_right hs.not_ge]
  unfold markedSum
  rw [hw]

variable {cm cp : Characteristics} {ωm ωp : ℝ}
  {Ωp : Type*} [MeasurableSpace Ωp] {νp : Measure Ωp}
  {ηp : Ωp → Path} {ζp : Ωp → ℝ≥0∞}

/-- The normalized joint law of the stopped lower path and its restart. -/
theorem map_stoppedDriver_restart (h : IsStanding c ωm ωp) (hm : cm.IsShiftOf c ωm)
    (hp : cp.IsShiftOf c ωp) (hy : IsDriver cm η ζ ν) (hyp : IsDriver cp ηp ζp νp)
    {x : ℝ} (hx : 0 < x) :
    let E := {w | passageAbove (η w) x < ⊤}
    let P := ENNReal.ofReal (Real.exp (x * (ωp - ωm))) • ν.restrict E
    (P.map fun w => (stoppedDriver (driverCut hy x w),
        DLoc.shift (driverCut hy x w).2 (driverCut hy x w).1)) =
      (νp.map (stoppedDriver ∘ driverCut hyp x)).prod
        (ν.map (GrowthFragmentationMartingales.N4.driverPath hy)) := by
  intro E P
  let a := ENNReal.ofReal (Real.exp (x * (ωp - ωm)))
  let L (w : Ω) := stoppedDriver (driverCut hy x w)
  let U (w : Ωp) := stoppedDriver (driverCut hyp x w)
  let R (w : Ω) := DLoc.shift (driverCut hy x w).2 (driverCut hy x w).1
  let D := GrowthFragmentationMartingales.N4.driverPath hy
  have hEm : MeasurableSet E := measurableSet_lt (measurable_passageAbove hy hx) measurable_const
  have hL : Measurable L := measurable_stoppedDriver.comp (measurable_driverCut hy hx)
  have hU : Measurable U := measurable_stoppedDriver.comp (measurable_driverCut hyp hx)
  have hR : Measurable R := measurable_restartDriver.comp (measurable_driverCut hy hx)
  have hD : Measurable D := GrowthFragmentationMartingales.N4.measurable_driverPath hy
  have hhit := ae_restrict_of_ae (s := E) (h.ae_eq_at_passageAbove_lower hm hy hx)
  have hab : ∀ᵐ w ∂ν.restrict E, passageAbove (η w) x < ⊤ ∧
      η w (passageAbove (η w) x).toNNReal = x := by
    filter_upwards [ae_restrict_mem hEm, hhit] with w hw he
    exact ⟨hw, he hw⟩
  have hl : (fun w => (L w).1) =ᵐ[ν.restrict E] (fun w => prePassage (η w) x) :=
    hab.mono fun _ hw => stoppedDriver_eq_prePassage hy hw.1 hw.2
  have hu : (fun w => (U w).1) =ᵐ[νp] (fun w => prePassage (ηp w) x) :=
    (h.ae_eq_at_passageAbove_upper hp hyp hx).mono fun _ hw =>
      stoppedDriver_eq_prePassage hyp hw.1 hw.2
  have hpair : (fun w => ((L w).1, (R w).1)) =ᵐ[ν.restrict E]
      (fun w => (prePassage (η w) x, fun t : ℝ≥0 =>
        η w ((passageAbove (η w) x).toNNReal + t) - x)) := by
    filter_upwards [hl, hab] with w hw he
    refine Prod.ext hw ?_
    funext s
    change η w ((passageAbove (η w) x).toNNReal + s) -
      η w (passageAbove (η w) x).toNNReal = _
    rw [he.2]
  let : IsProbabilityMeasure ν := hy.isProbabilityMeasure
  have hrawL : Measurable (fun w => (L w).1) := measurable_dloc_coe.comp hL
  have hrawU : Measurable (fun w => (U w).1) := measurable_dloc_coe.comp hU
  have hrawR : Measurable (fun w => (R w).1) := measurable_dloc_coe.comp hR
  have hrawD : Measurable (fun w => (D w).1) := measurable_dloc_coe.comp hD
  let K := windowDriver
  have hK : Measurable K := measurable_windowDriver
  have hre : (ν.restrict E).map (fun w => (L w, R w)) =
      ((ν.restrict E).map L).prod (ν.map D) := by
    have hh := h.map_prePassage_restart hm hy hx
    dsimp only at hh
    rw [← Measure.map_congr hpair, ← Measure.map_congr hl] at hh
    have he := congrArg (Measure.map (Prod.map K K)) hh
    change ((ν.restrict E).map (fun w => ((L w).1, (R w).1))).map (Prod.map K K) =
      (((ν.restrict E).map fun w => (L w).1).prod (ν.map fun w => (D w).1)).map
        (Prod.map K K) at he
    rw [Measure.map_map (hK.prodMap hK) (hrawL.prodMk hrawR),
      ← Measure.map_prod_map _ _ hK hK, Measure.map_map hK hrawL,
      Measure.map_map hK hrawD] at he
    simpa only [Function.comp_apply, Function.comp_def, Prod.map_apply, K, windowDriver_coe] using he
  have hes : νp.map U = a • (ν.restrict E).map L := by
    have hh := h.map_prePassage_upper hm hp hy hyp hx
    rw [← Measure.map_congr hl, ← Measure.map_congr hu] at hh
    have he := congrArg (Measure.map K) hh
    rw [Measure.map_map hK hrawU, Measure.map_smul a
      (hK.aemeasurable (μ := (ν.restrict E).map fun w => (L w).1)),
      Measure.map_map hK hrawL] at he
    simpa only [Function.comp_def, K, windowDriver_coe] using he
  change (a • ν.restrict E).map (fun w => (L w, R w)) = (νp.map U).prod (ν.map D)
  rw [Measure.map_smul a (hL.prodMk hR).aemeasurable, hre, hes, Measure.prod_smul_left]

end GrowthFragmentationArea.N7
