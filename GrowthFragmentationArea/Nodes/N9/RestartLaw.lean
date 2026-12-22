/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N9.RestartWindow

/-! # The joint law of the restart and its independent marks -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N9

open GrowthFragmentationMartingales GrowthFragmentationArea.N7
open GrowthFragmentationMartingales.N17 (upperPassage windowDriver windowDriver_coe
  measurable_windowDriver)
open BGW.Skorokhod (DLoc)

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {c cm cp : Characteristics} {q p : ℝ} {μ : Measure Ω} {ν : Measure X} {νp : Measure Y}
  {A : Ω → ℝ} {η : X → Path} {ηp : Y → Path} {ζ : X → ℝ≥0∞} {ζp : Y → ℝ≥0∞}
  {Z : X → Marks}

/-- Lower-driver paths are bounded above, their supremum times are finite, and their
exponential jump weights are summable almost surely. -/
theorem ae_lower_path (h : IsStanding c q p) (hm : cm.IsShiftOf c q) (hη : IsDriver cm η ζ ν) :
    ∀ᵐ w ∂ν, BddAbove (range (η w)) ∧ supTime (η w) ≠ ⊤ ∧
      jumpPowerSum (expPath (η w)) q ⊤ ≠ ⊤ := by
  have hk := N13.killing_eq_zero_of_shift h.kappa_lower hm
  have hzero : cm.Psi 0 = 0 := by simpa [h.kappa_lower] using hm 0 le_rfl
  obtain ⟨d, hd, hder⟩ := lower_shift_derivative h.isUpperRoot h.isLowerRoot hm hη
  filter_upwards [ae_tendsto_atBot_of_neg_deriv hη hk hzero hd hder,
    (N6.ae_eve_jumpPowers_ne_top (α := 0) h hm hη).mono (fun _ hw => hw.1),
    DriverLLN.ae_lifetime_eq_top cm η ζ ν hη hk] with w hw hf hl
  obtain ⟨hb, ht⟩ := bddAbove_range_and_supTime_ne_top (hη.cadlag w) hw
  refine ⟨hb, ht, ?_⟩
  have he := motherPath_zero_one_eq_expPath (GrowthFragmentationMartingales.N4.driverPath hη w)
  change cellProcess 0 1 (η w) ⊤ = expPath (η w) at he
  simpa only [hl, he] using hf

theorem measure_le_pathSup (h : IsStanding c q p) (hm : cm.IsShiftOf c q)
    (hη : IsDriver cm η ζ ν) {a : ℝ} (ha : 0 < a) :
    ν {w | pathSup (η w) ≤ a} = 1 - ENNReal.ofReal (Real.exp (-(a * (p - q)))) := by
  have : IsProbabilityMeasure ν := hη.isProbabilityMeasure
  let E : Set X := {w | passageAbove (η w) a < ⊤}
  have hE : MeasurableSet E := measurableSet_lt (measurable_passageAbove hη ha) measurable_const
  have he : {w | pathSup (η w) ≤ a} =ᵐ[ν] Eᶜ := by
    filter_upwards [ae_lower_path h hm hη] with w hw
    simp [E, passageAbove_eq_upperPassage (hη.zero w) ha,
      upperPassage_lt_top_iff_lt_sup hw.1]
  rw [measure_congr he, measure_compl hE (measure_ne_top _ _), measure_univ,
    h.measure_passageAbove_lt_top hm hη ha]

theorem ae_pathSup_pos (h : IsStanding c q p) (hm : cm.IsShiftOf c q)
    (hη : IsDriver cm η ζ ν) :
    ∀ᵐ w ∂ν, 0 < pathSup (η w) := by
  rw [ae_iff]
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (f := fun a : ℝ => ENNReal.ofReal
    (1 - Real.exp (-(a * (p - q))))) (x := 𝓝[>] (0 : ℝ))
  · have hc : Continuous (fun a : ℝ => ENNReal.ofReal (1 - Real.exp (-(a * (p - q))))) :=
      ENNReal.continuous_ofReal.comp (continuous_const.sub (Real.continuous_exp.comp ((continuous_id.mul_const (p - q)).neg)))
    have hh := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using hh
  · filter_upwards [self_mem_nhdsWithin] with a ha
    rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one,
      ← measure_le_pathSup h hm hη ha]
    exact measure_mono fun w hw => (le_of_not_gt hw).trans ha.le

theorem map_driver_marks (hm : IsAreaMarked cm μ A η ζ Z ν)
    (hA : Measurable A) [IsProbabilityMeasure μ] :
    let D := GrowthFragmentationMartingales.N4.driverPath hm.isDriver
    ν.map (fun w => (D w, Z w)) = (ν.map D).prod (iidMarks (μ.map A)) := by
  intro D
  let : IsProbabilityMeasure ν := hm.isDriver.isProbabilityMeasure
  have hD := GrowthFragmentationMartingales.N4.measurable_driverPath hm.isDriver
  have he : (fun w => windowDriver (η w)) = D := by
    funext w
    exact windowDriver_coe (D w)
  have hind := hm.indepFun.symm.comp (measurable_windowDriver.comp measurable_fst) measurable_id
  have hInd : IndepFun D Z ν := by simpa only [Function.comp_def, id_eq, he] using hind
  rw [hInd.map_prod_eq_prod_map_map hD.aemeasurable hm.measurable_marks.aemeasurable,
    isAreaMarked_map_marks_eq hm hA]
  rfl

noncomputable def restartAt (hη : IsDriver cm η ζ ν) (a : ℝ) (w : X) : DLoc :=
  DLoc.shift (driverCut hη a w).2 (driverCut hη a w).1

theorem measurable_restartAt (hη : IsDriver cm η ζ ν) {a : ℝ} (ha : 0 < a) :
    Measurable (restartAt hη a) :=
  measurable_restartDriver.comp (measurable_driverCut hη ha)

theorem map_restart_marks (h : IsStanding c q p) (hcm : cm.IsShiftOf c q) (hcp : cp.IsShiftOf c p)
    (hm : IsAreaMarked cm μ A η ζ Z ν) (hp : IsDriver cp ηp ζp νp)
    (hA : Measurable A) [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) :
    let E : Set X := {w | passageAbove (η w) a < ⊤}
    (ν.restrict E).map (fun w => (restartAt hm.isDriver a w, Z w)) =
      ν E • ν.map (fun w => (GrowthFragmentationMartingales.N4.driverPath hm.isDriver w, Z w)) := by
  intro E
  let D := GrowthFragmentationMartingales.N4.driverPath hm.isDriver
  let R (f : DLoc) := DLoc.shift (upperPassage a f.1).toNNReal f
  let B : Set DLoc := {f | upperPassage a f.1 < ⊤}
  let Q := iidMarks (μ.map A)
  let J (w : X) := (D w, Z w)
  let b := ENNReal.ofReal (Real.exp (a * (p - q)))
  let : IsProbabilityMeasure ν := hm.isDriver.isProbabilityMeasure
  let : IsProbabilityMeasure νp := hp.isProbabilityMeasure
  let : IsProbabilityMeasure (μ.map A) := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr ‹_›
  let : IsProbabilityMeasure Q := by unfold Q iidMarks; infer_instance
  have hτ : Measurable (fun f : DLoc => upperPassage a f.1) :=
    GrowthFragmentationMartingales.N17.measurable_upperPassage measurable_const
      DLoc.measurable_eval fun f => f.2
  have hB : MeasurableSet B := measurableSet_lt hτ measurable_const
  have hR : Measurable R :=
    measurable_restartDriver.comp (measurable_id.prodMk hτ.ennreal_toNNReal)
  have hD := GrowthFragmentationMartingales.N4.measurable_driverPath hm.isDriver
  have hJ : Measurable J := hD.prodMk hm.measurable_marks
  have he : D ⁻¹' B = E := by
    ext w
    exact iff_of_eq (congrArg (· < (⊤ : ℝ≥0∞))
      (passageAbove_eq_upperPassage (hm.isDriver.zero w) ha).symm)
  have hJlaw : ν.map J = (ν.map D).prod Q := map_driver_marks hm hA
  have hj : (ν.restrict E).map J = ((ν.restrict E).map D).prod Q := by
    have hh := Measure.restrict_map (μ := ν) hJ (hB.prod MeasurableSet.univ)
    rw [hJlaw, ← Measure.restrict_prod_eq_prod_univ, Measure.restrict_map hD hB, he] at hh
    have hevent : J ⁻¹' (B ×ˢ univ) = E := by
      rw [← he]
      ext w
      simp [J]
    rw [hevent] at hh
    exact hh.symm
  have hrw (w : X) : restartAt hm.isDriver a w = (R ∘ D) w := by
    simp only [restartAt, driverCut, R, D, Function.comp_apply,
      passageAbove_eq_upperPassage (hm.isDriver.zero w) ha]
    rfl
  have hshift : (ν.restrict E).map (R ∘ D) = ν E • ν.map D := by
    have hh := map_stoppedDriver_restart h hcm hcp hm.isDriver hp ha
    change (b • ν.restrict E).map
      (fun w => (stoppedDriver (driverCut hm.isDriver a w), restartAt hm.isDriver a w)) =
        (νp.map (stoppedDriver ∘ driverCut hp a)).prod (ν.map D) at hh
    have hs := congrArg (Measure.map Prod.snd) hh
    have hp' : Measurable
        (fun w => (stoppedDriver (driverCut hm.isDriver a w), restartAt hm.isDriver a w)) :=
      (measurable_stoppedDriver.comp (measurable_driverCut hm.isDriver ha)).prodMk
        (measurable_restartAt hm.isDriver ha)
    rw [Measure.map_map measurable_snd hp',
      show Prod.snd ∘ (fun w => (stoppedDriver (driverCut hm.isDriver a w),
        restartAt hm.isDriver a w)) = restartAt hm.isDriver a from rfl,
      Measure.map_snd_prod, Measure.map_apply_of_aemeasurable
        (measurable_stoppedDriver.comp (measurable_driverCut hp ha)).aemeasurable MeasurableSet.univ,
      preimage_univ, measure_univ, one_smul,
      Measure.map_smul b (measurable_restartAt hm.isDriver ha).aemeasurable] at hs
    rw [show restartAt hm.isDriver a = R ∘ D from funext hrw] at hs
    have haE := h.measure_passageAbove_lt_top hcm hm.isDriver ha
    have hmul : ν E * b = 1 := by
      rw [haE, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one]
    have hq := congrArg (fun m : Measure DLoc => ν E • m) hs
    change ν E • (b • (ν.restrict E).map (R ∘ D)) = _ at hq
    simpa only [smul_smul, hmul, one_smul] using hq
  simp_rw [hrw]
  change (ν.restrict E).map (Prod.map R id ∘ J) = _
  rw [← Measure.map_map (hR.prodMap measurable_id) hJ, hj, ← Measure.map_prod_map _ _ hR measurable_id,
    Measure.map_id, Measure.map_map hR hD, hshift, Measure.prod_smul_left, hJlaw]

end GrowthFragmentationArea.N9
