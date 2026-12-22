/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N7.CutLaw
public import GrowthFragmentationArea.Statements.Sections13

/-! # Measure-theoretic assembly of Lemma 3.2 (LB) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N7

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N17
open BGW.Skorokhod (DLoc)

private theorem map_markedDriver {Ω S X : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → ℝ}
    {ν : Measure S} {c : Characteristics} {η : S → Path} {ζ : S → ℝ≥0∞} {Z : S → Marks}
    (h : IsAreaMarked c μ A η ζ Z ν) (hA : Measurable A)
    {B : Set DLoc} (hB : MeasurableSet B) (a : ℝ≥0∞) {F : DLoc → X} (hF : Measurable F) :
    let D := GrowthFragmentationMartingales.N4.driverPath h.isDriver
    let P := a • ν.restrict (D ⁻¹' B)
    (P.map fun w => (F (D w), Z w)) = (P.map (F ∘ D)).prod (iidMarks (μ.map A)) := by
  intro D P
  let : IsProbabilityMeasure ν := h.isDriver.isProbabilityMeasure
  let Q := iidMarks (μ.map A)
  let : IsProbabilityMeasure (μ.map A) := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr ‹_›
  let : IsProbabilityMeasure Q := by unfold Q iidMarks; infer_instance
  have hD : Measurable D := GrowthFragmentationMartingales.N4.measurable_driverPath h.isDriver
  have he : (fun w => windowDriver (η w)) = D := by
    funext w
    exact windowDriver_coe (D w)
  have hind := h.indepFun.symm.comp (measurable_windowDriver.comp measurable_fst) measurable_id
  have hInd : IndepFun D Z ν := by simpa only [Function.comp_def, id_eq, he] using hind
  let J (w : S) := (D w, Z w)
  have hJ : Measurable J := hD.prodMk h.measurable_marks
  have hJlaw : ν.map J = (ν.map D).prod Q := by
    rw [hInd.map_prod_eq_prod_map_map hD.aemeasurable h.measurable_marks.aemeasurable,
      isAreaMarked_map_marks_eq h hA]
    rfl
  have hres : (ν.restrict (D ⁻¹' B)).map J = ((ν.restrict (D ⁻¹' B)).map D).prod Q := by
    have hh := Measure.restrict_map (μ := ν) hJ (hB.prod MeasurableSet.univ)
    rw [hJlaw, ← Measure.restrict_prod_eq_prod_univ, Measure.restrict_map hD hB] at hh
    have hevent : J ⁻¹' (B ×ˢ univ) = D ⁻¹' B := by
      ext w
      simp [J]
    rw [hevent] at hh
    exact hh.symm
  have hP : P.map J = (P.map D).prod Q := by
    change (a • ν.restrict (D ⁻¹' B)).map J = ((a • ν.restrict (D ⁻¹' B)).map D).prod Q
    rw [Measure.map_smul a hJ.aemeasurable, Measure.map_smul a hD.aemeasurable, hres,
      Measure.prod_smul_left]
  change P.map (Prod.map F id ∘ J) = _
  rw [← Measure.map_map (hF.prodMap measurable_id) hJ, hP,
    ← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id, Measure.map_map hF hD]

private noncomputable def cutOf (x : ℝ) (f : DLoc) : CutPath :=
  (f, (upperPassage x f.1).toNNReal)

private theorem measurable_cutOf (x : ℝ) : Measurable (cutOf x) :=
  measurable_id.prodMk
    ((measurable_upperPassage (a := fun _ : DLoc => x) measurable_const DLoc.measurable_eval
      (fun f => f.2)).ennreal_toNNReal)

private theorem cutOf_driver {S : Type*} [MeasurableSpace S] {ν : Measure S}
    {c : Characteristics} {η : S → Path} {ζ : S → ℝ≥0∞} (hη : IsDriver c η ζ ν)
    {x : ℝ} (hx : 0 < x) (w : S) :
    cutOf x (GrowthFragmentationMartingales.N4.driverPath hη w) = driverCut hη x w := by
  change (_, (upperPassage x (η w)).toNNReal) = (_, (passageAbove (η w) x).toNNReal)
  rw [passageAbove_eq_upperPassage (hη.zero w) hx]

private theorem marked_map_real_of_ennreal {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure S} {R : Measure T} {F : S → ℝ≥0∞} {G H : T → ℝ≥0∞}
    (hF : Measurable F) (hG : AEMeasurable G R) (hH : AEMeasurable H R)
    {b : ℝ} (hb : 0 < b) (hfin : ∀ᵐ w ∂P, F w ≠ ⊤)
    (hlaw : P.map F = R.map (fun v => G v + ENNReal.ofReal b * H v)) :
    P.map (fun w => (F w).toReal) = R.map (fun v => (G v).toReal + b * (H v).toReal) := by
  have hm : AEMeasurable (fun v => G v + ENNReal.ofReal b * H v) R :=
    hG.add (hH.const_mul (ENNReal.ofReal b))
  have hs : MeasurableSet {z : ℝ≥0∞ | z ≠ ⊤} := (measurableSet_singleton ⊤).compl
  have hsum : ∀ᵐ v ∂R, G v + ENNReal.ofReal b * H v ≠ ⊤ := by
    apply (ae_map_iff hm hs).mp
    rw [← hlaw]
    exact (ae_map_iff hF.aemeasurable hs).mpr hfin
  have heq : (fun v => (G v + ENNReal.ofReal b * H v).toReal) =ᵐ[R]
      (fun v => (G v).toReal + b * (H v).toReal) := by
    filter_upwards [hsum] with v hv
    have hne := ENNReal.add_ne_top.mp hv
    rw [ENNReal.toReal_add hne.1 hne.2, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le]
  calc
    _ = (P.map F).map ENNReal.toReal := (Measure.map_map ENNReal.measurable_toReal hF).symm
    _ = R.map (fun v => (G v + ENNReal.ofReal b * H v).toReal) := by
      rw [hlaw, ENNReal.measurable_toReal.aemeasurable.map_map_of_aemeasurable hm]
      rfl
    _ = _ := Measure.map_congr heq

/-- Prove the unnormalised first-passage identity through the marked ENNReal law. -/
theorem firstPassageLaw : Lemma3_2 := by
  intro c cm cp q p α h hcm hcp Ω _ μ ξ ζ hξ Ωm _ νm ηm ζm Zm hm
    Ωp _ νp ηp ζp Zp hp x hx Am Ap E
  let A (w : Ω) := area α 1 q (ξ w) (ζ w)
  let ρ := μ.map A
  let Q := iidMarks ρ
  let a := ENNReal.ofReal (Real.exp (x * (p - q)))
  let b := Real.exp (x * q)
  let P := a • νm.restrict E
  let D := GrowthFragmentationMartingales.N4.driverPath hm.isDriver
  let C := driverCut hm.isDriver x
  let L := stoppedDriver ∘ driverCut hp.isDriver x
  let M (w : Ωm) := driverMarked q (D w, Zm w)
  let U (w : Ωp) := driverMarked q (L w, Zp w)
  let U' (w : Ωp) :=
    markedSum (expPath (ηp w)) q (Zp w) (Iio (passageAbove (ηp w) x))
  have hA : Measurable A := measurable_area hξ
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure νm := hm.isDriver.isProbabilityMeasure
  let : IsProbabilityMeasure νp := hp.isDriver.isProbabilityMeasure
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr ‹_›
  let : IsProbabilityMeasure Q := by unfold Q iidMarks; infer_instance
  have hnorm : νm E * a = 1 := by
    have hE := h.measure_passageAbove_lt_top hcm hm.isDriver hx
    change νm E = _ at hE
    rw [hE, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one]
  let : IsProbabilityMeasure P := ⟨by
    change (a • νm.restrict E) univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, mul_comm, hnorm]⟩
  have haP : νm E • P = νm.restrict E := by
    change νm E • (a • νm.restrict E) = _
    rw [smul_smul, hnorm, one_smul]
  have hE : MeasurableSet E :=
    measurableSet_lt (measurable_passageAbove hm.isDriver hx) measurable_const
  have hevent : ∀ᵐ w ∂P, passageAbove (ηm w) x < ⊤ :=
    Measure.ae_smul_measure (ae_restrict_mem hE) a
  have hhit : ∀ᵐ w ∂P, (C w).1.1 (C w).2 = x := by
    filter_upwards [hevent, Measure.ae_smul_measure
      (ae_restrict_of_ae (s := E) (h.ae_eq_at_passageAbove_lower hcm hm.isDriver hx)) a]
      with w hw he
    exact he hw
  have hwgt : ∀ᵐ w ∂νm, jumpPowerSum (expPath (D w).1) q ⊤ ≠ ⊤ := by
    filter_upwards [GrowthFragmentationArea.N6.ae_eve_jumpPowers_ne_top (α := 0) h hcm hm.isDriver,
      DriverLLN.ae_lifetime_eq_top cm ηm ζm νm hm.isDriver
        (N13.killing_eq_zero_of_shift h.kappa_lower hcm)] with w hw hl
    have he := motherPath_zero_one_eq_expPath (D w)
    change cellProcess 0 1 (ηm w) ⊤ = expPath (D w).1 at he
    simpa only [hl, he] using hw.1
  have hwgtP := Measure.ae_smul_measure (ae_restrict_of_ae (s := E) hwgt) a
  have hC : Measurable C := measurable_driverCut hm.isDriver hx
  have hD : Measurable D := GrowthFragmentationMartingales.N4.measurable_driverPath hm.isDriver
  have hL : Measurable L := measurable_stoppedDriver.comp (measurable_driverCut hp.isDriver hx)
  let PC := P.map C
  let PL := νp.map L
  let PR := νm.map D
  let : IsProbabilityMeasure PC := (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).mpr ‹_›
  let : IsProbabilityMeasure PL := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr ‹_›
  let : IsProbabilityMeasure PR := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr ‹_›
  have hfPC : ∀ᵐ v ∂PC, jumpPowerSum (expPath v.1.1) q ⊤ ≠ ⊤ :=
    (ae_map_iff hC.aemeasurable
      (measurableSet_eq_fun ((measurable_jumpPowerSum_expPath q).comp measurable_fst)
        measurable_const).compl).mpr hwgtP
  have hxPC : ∀ᵐ v ∂PC, v.1.1 v.2 = x :=
    (ae_map_iff hC.aemeasurable (measurableSet_eq_fun DLoc.measurable_eval₂ measurable_const)).mpr hhit
  have hbPC : PC.map (fun v => (stoppedDriver v, DLoc.shift v.2 v.1)) = PL.prod PR := by
    have hB := measurable_stoppedDriver.prodMk measurable_restartDriver
    change (P.map C).map _ = _
    rw [Measure.map_map hB hC]
    exact map_stoppedDriver_restart h hcm hcp hm.isDriver hp.isDriver hx
  have h0 : (P.map fun w => (C w, Zm w)) = PC.prod Q := by
    let B : Set DLoc := {f | upperPassage x f.1 < ⊤}
    have hB : MeasurableSet B :=
      measurableSet_lt (measurable_upperPassage (a := fun _ : DLoc => x) measurable_const
        DLoc.measurable_eval fun f => f.2) measurable_const
    have he : D ⁻¹' B = E := by
      ext w
      exact iff_of_eq (congrArg (· < (⊤ : ℝ≥0∞))
        (passageAbove_eq_upperPassage (hm.isDriver.zero w) hx).symm)
    have hh := map_markedDriver hm hA hB a (measurable_cutOf x)
    dsimp only at hh
    change ((a • νm.restrict (D ⁻¹' B)).map fun w => (cutOf x (D w), Zm w)) =
      ((a • νm.restrict (D ⁻¹' B)).map (cutOf x ∘ D)).prod Q at hh
    have hc : ∀ w, cutOf x (D w) = C w := cutOf_driver hm.isDriver hx
    rw [he] at hh
    change (P.map fun w => (cutOf x (D w), Zm w)) =
      (P.map fun w => cutOf x (D w)).prod Q at hh
    simpa only [hc] using hh
  have hPL :
      (νp.map fun w => (L w, Zp w)) = PL.prod Q := by
    have hh := map_markedDriver hp hA (MeasurableSet.univ : MeasurableSet (univ : Set DLoc))
      1 (measurable_stoppedDriver.comp (measurable_cutOf x))
    dsimp only at hh
    simpa only [preimage_univ, Measure.restrict_univ, one_smul, Function.comp_def,
      cutOf_driver hp.isDriver hx, L, PL, Q, ρ] using hh
  have hPR : (νm.map fun w => (D w, Zm w)) = PR.prod Q := by
    have hh := map_markedDriver hm hA (MeasurableSet.univ : MeasurableSet (univ : Set DLoc))
      1 (measurable_id : Measurable (id : DLoc → DLoc))
    dsimp only at hh
    simpa only [preimage_univ, Measure.restrict_univ, one_smul, Function.id_comp, id_eq, D, PR,
      Q, ρ] using hh
  have hobs : Measurable (fun v : CutPath × Marks => driverMarked q (v.1.1, v.2)) :=
    (measurable_driverMarked q).comp (measurable_fst.fst.prodMk measurable_snd)
  have hM : Measurable M :=
    (measurable_driverMarked q).comp (hD.prodMk hm.measurable_marks)
  have hU : Measurable U :=
    (measurable_driverMarked q).comp (hL.prodMk hp.measurable_marks)
  have hMlaw :
      P.map M = (PC.prod Q).map (fun v => driverMarked q (v.1.1, v.2)) := by
    rw [← h0, Measure.map_map hobs (hC.prodMk hm.measurable_marks)]
    rfl
  have hUlaw : (PL.prod Q).map (driverMarked q) = νp.map U := by
    rw [← hPL, Measure.map_map (measurable_driverMarked q) (hL.prodMk hp.measurable_marks)]
    rfl
  have hRlaw : (PR.prod Q).map (driverMarked q) = νm.map M := by
    rw [← hPR, Measure.map_map (measurable_driverMarked q) (hD.prodMk hm.measurable_marks)]
    rfl
  have hUeq : U =ᵐ[νp] U' := by
    filter_upwards [h.ae_eq_at_passageAbove_upper hcp hp.isDriver hx] with w hw
    exact (driverMarked_eq_markedSum q h.pos _ _).trans
      (markedSum_before_eq_stopped hp.isDriver hx hw.1 hw.2 _).symm
  have hprodEq : (fun v : Ωp × Ωm => affine (ENNReal.ofReal b) (U v.1, M v.2)) =ᵐ[νp.prod νm]
      (fun v => U' v.1 + ENNReal.ofReal b * M v.2) := by
    filter_upwards [ae_prod_left (Q := νm) hUeq] with v hv
    exact congrArg (fun z => z + ENNReal.ofReal b * M v.2) hv
  have hLaw : P.map M = (νp.prod νm).map (fun v => U' v.1 + ENNReal.ofReal b * M v.2) := by
    rw [hMlaw, map_driverMarked_split PC ρ PL PR h.pos hfPC hxPC hbPC, hUlaw, hRlaw,
      Measure.map_prod_map _ _ hU hM,
      Measure.map_map (measurable_affine (ENNReal.ofReal b)) (hU.prodMap hM)]
    exact Measure.map_congr hprodEq
  have hρ : (∫⁻ z, ENNReal.ofReal z ∂ρ) ≠ ⊤ := by
    rw [lintegral_map ENNReal.measurable_ofReal hA]
    have hle : (∫⁻ w, ENNReal.ofReal (A w) ∂μ) ≤
        ∫⁻ w, genLimit α 1 (ξ w) (ζ w) q ∂μ :=
      lintegral_mono fun _ => ENNReal.ofReal_toReal_le
    rw [h.lintegral_genLimit hξ] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hfinite : ∀ᵐ w ∂P, M w ≠ ⊤ := by
    have he : ∀ᵐ v ∂PC.prod Q, driverMarked q (v.1.1, v.2) ≠ ⊤ :=
      ae_weightedMarks_ne_top hρ
        (fun j => (measurable_driverWeights q j).comp measurable_fst)
        (hfPC.mono fun _ => sum_negJumpSize_rpow_ne_top_of_jumpPowerSum h.pos)
    rw [← h0] at he
    exact ae_of_ae_map (hC.prodMk hm.measurable_marks).aemeasurable he
  have hreal := marked_map_real_of_ennreal hM
    ((hU.aemeasurable.congr hUeq).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    (hM.comp measurable_snd).aemeasurable (Real.exp_pos (x * q)) hfinite hLaw
  have hAm : (fun w => (M w).toReal) = Am := funext fun w =>
    congrArg ENNReal.toReal (driverMarked_eq_markedSum q h.pos (D w) (Zm w))
  change P.map (fun w => (M w).toReal) =
    (νp.prod νm).map (fun v => Ap v.1 + b * (M v.2).toReal) at hreal
  rw [← haP, ← hAm]
  have hMm : Measurable (fun w => (M w).toReal) := ENNReal.measurable_toReal.comp hM
  rw [Measure.map_smul _ hMm.aemeasurable, hreal]

end GrowthFragmentationArea.N7
