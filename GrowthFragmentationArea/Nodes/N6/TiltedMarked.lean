/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N6.PopulationLimit
public import GrowthFragmentationMartingales.Proofs.ExistsAreaTiltedLaw
public import GrowthFragmentationMartingales.Proofs.ExistsAreaMeasure
public import GrowthFragmentationMartingales.Proofs.ExistsMarkedDriver

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationArea.N6

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 (DrivingArray KilledDriver drivingArray measurable_drivingArray killedDriverLaw_eq)
open GrowthFragmentationMartingales.N28

private noncomputable def areaObservation (q : ℝ) (P : ℝ≥0 → Measure ℝ) : ℝ :=
  (liminf (fun n : ℕ => populationMass q (P n)) atTop).toReal

private theorem measurable_areaObservation (q : ℝ) : Measurable (areaObservation q) :=
  ENNReal.measurable_toReal.comp (Measurable.liminf fun (n : ℕ) =>
    (measurable_populationMass q).comp (measurable_pi_apply (n : ℝ≥0)))

/-- The area under the lower-root tilt has the marked-jump law at the
homogeneous index, using the side populations of the spine. -/
theorem map_markedSum_eq_biased_zero (h11 : Theorem1_1)
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {c cm : Characteristics} {q p : ℝ} {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {ν' : Measure Ω'} {η' : Ω' → Path} {ζ' : Ω' → ℝ≥0∞} {Z : Ω' → ℕ → ℝ}
    (h : IsStanding c q p) (hshift : cm.IsShiftOf c q) (hξ : IsCellDriving c ξ ζ μ)
    (hZ : IsAreaMarked cm μ (fun w => area 0 1 q (ξ w) (ζ w)) η' ζ' Z ν') :
    ν'.map (fun w => (markedSum (expPath (η' w)) q (Z w) univ).toReal) =
      volume.withDensity fun r => ENNReal.ofReal (r * areaDensity 0 q μ ξ ζ r) := by
  let := (hξ.isDriver []).isProbabilityMeasure
  obtain ⟨A, hAm, hA⟩ := existsAreaMeasure_proof c p q 0 1 h.isAdmissible h.isLowerRoot
    one_pos Ω μ ξ ζ hξ
  obtain ⟨P, _, hP⟩ := existsAreaTiltedLaw_proof c p q 0 1 h.isAdmissible h.isLowerRoot
    one_pos Ω μ ξ ζ hξ A hAm hA
  obtain ⟨B, _, ν, η, N, hη⟩ := existsMarkedDriver_proof c p q h.isAdmissible (.inr h.isLowerRoot)
  let hy := N13.isDriver_of_isMarkedDriver h.kappa_lower hshift hη
  let := hη.isProbabilityMeasure
  let E (w : B) : DLoc := ⟨expPath (η w), (hη.cadlag w).continuous_comp Real.continuous_exp⟩
  let D (w : B) : KilledDriver := (N4.driverPath hy w, ⊤)
  let Q : Measure (ℕ → Ω) := Measure.infinitePi fun _ => μ
  let a (w : Ω) := area 0 1 q (ξ w) (ζ w)
  let Y (v : DLoc × (ℕ → Ω)) (t : ℝ≥0) := eveSidePopulation v.1.1
    (fun j z d => pop 0 z (ξ (v.2 j)) (ζ (v.2 j)) d) t
  let K (v : B × (ℕ → Ω)) := (E v.1, v.2)
  let G (v : B × (ℕ → Ω)) := areaObservation q (Y (K v))
  let V (v : B × (ℕ → Ω)) := weightedSum q (eveDaughterSize (E v.1).1) (fun j => a (v.2 j))
  let W (v : B × (ℕ → Ω)) := weightedSum q (negJumpSize (E v.1).1) (fun j => a (v.2 j))
  have hE : Measurable E := N21.measurable_dloc_of_eval fun t => (hη.measurable t).exp
  have hD : Measurable D := (N4.measurable_driverPath hy).prodMk measurable_const
  have ha : Measurable a := measurable_area_one hξ
  have hK : Measurable K := (hE.comp measurable_fst).prodMk measurable_snd
  have hKlaw : (ν.prod Q).map K = (ν.map E).prod Q := by
    change (ν.prod Q).map (Prod.map E id) = (ν.map E).prod Q
    rw [← Measure.map_prod_map ν Q hE (measurable_id (α := ℕ → Ω)), Measure.map_id]
  obtain ⟨hpoplaw, hY⟩ := map_homogeneous_population h hξ hA hP hη hshift
  have hG : AEMeasurable G (ν.prod Q) := by
    have hh : AEMeasurable Y ((ν.prod Q).map K) := hKlaw.symm ▸ hY
    exact (measurable_areaObservation q).comp_aemeasurable (hh.comp_measurable hK)
  have hV : Measurable V := ENNReal.measurable_toReal.comp (Measurable.tsum fun j =>
    (ENNReal.measurable_ofReal.comp (((measurable_eveRank_dloc j).2.comp
      (hE.comp measurable_fst)).pow_const q)).mul
      (ENNReal.measurable_ofReal.comp (ha.comp ((measurable_pi_apply j).comp measurable_snd))))
  have hW : Measurable W := by
    apply ENNReal.measurable_toReal.comp
    refine Measurable.tsum fun j => ?_
    have hj : (fun v : B × (ℕ → Ω) => ENNReal.ofReal (negJumpSize (E v.1).1 j ^ q)) =
        fun v => N19.daughterWeight 0 q j (D v.1) := by
      funext v
      rw [daughterWeight_eq_ranked h.pos]
      have he : cellProcess 0 1 (η v.1) ⊤ = (E v.1).1 := by
        funext t
        simpa [E, expPath] using C67.homogeneous_cellProcess (hη.cadlag v.1) zero_lt_one t
      simp only [D, N4.driverPath, he]
    have hm : Measurable (fun v : B × (ℕ → Ω) =>
        N19.daughterWeight 0 q j (D v.1) * ENNReal.ofReal (a (v.2 j))) :=
      ((N19.measurable_daughterWeight 0 q j).comp (hD.comp measurable_fst)).mul
      (ENNReal.measurable_ofReal.comp (ha.comp ((measurable_pi_apply j).comp measurable_snd)))
    convert hm using 1
    funext v
    exact congrArg (fun x => x * ENNReal.ofReal (a (v.2 j))) (congrFun hj v)
  have hpop := ((N26.theorem3_7_proof c p q 0 1 h.isAdmissible h.isLowerRoot one_pos
    Ω μ ξ ζ hξ A hA).2 le_rfl).2.2
  obtain ⟨r, hr, hψ⟩ := exists_negative_shift_exponent h hshift
  have hedec : ∀ᵐ w ∂ν, Tendsto (E w).1 atTop (𝓝 0) := by
    filter_upwards [ae_driver_tendsto_bot hy (N13.killing_eq_zero_of_shift h.kappa_lower hshift)
      hr hψ] with w hw
    exact Real.tendsto_exp_atBot.comp hw.2
  have hweights : ∀ᵐ w ∂ν, jumpPowerSum (E w).1 q ⊤ ≠ ⊤ ∧
      (∑' j, ENNReal.ofReal (negJumpSize (E w).1 j ^ q)) ≠ ⊤ := by
    filter_upwards [ae_eve_jumpPowers_ne_top (α := 0) h hshift hy] with w hw
    have he : cellProcess 0 1 (η w) ⊤ = (E w).1 := by
      funext t
      simpa [E, expPath] using C67.homogeneous_cellProcess (hη.cadlag w) zero_lt_one t
    exact he ▸ hw
  have hdec : ∀ᵐ w ∂ν, Tendsto (discountedJump (E w).1) atTop (𝓝 0) := by
    filter_upwards [hedec] with w hw
    apply discountedJump_tendsto_zero_of_eveEnvelope (E w).2
    apply eveEnvelope_of_eventually_le_exp (c := 1)
    filter_upwards [hw.eventually (Iio_mem_nhds zero_lt_one), eventually_ge_atTop (0 : ℝ≥0)] with t ht ht0
    exact ht.le.trans (by simpa using Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (t : ℝ) / 2))
  have hGV : G =ᵐ[ν.prod Q] V := by
    have hmk := Measure.ae_ae_of_ae_prod hG.ae_eq_mk
    have hm : hG.mk G =ᵐ[ν.prod Q] V := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hG.measurable_mk hV)).mpr
      filter_upwards [hmk, hedec, hweights, hdec] with w hw hwe hww hwd
      have hsum : (∑' j, ENNReal.ofReal (eveDaughterSize (E w).1 j ^ q)) ≠ ⊤ :=
        (tsum_discount_eq_ranked h.pos (E w).2 hwd hww.1).symm ▸ hww.2
      have hf := ae_eveSide_liminf h hξ (E w) hwe hsum hpop
      exact Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hw) hf
    exact hG.ae_eq_mk.trans hm
  have hVW : (ν.prod Q).map V = (ν.prod Q).map W := by
    ext S hS
    rw [Measure.map_apply hV hS, Measure.map_apply hW hS, Measure.prod_apply (hV hS),
      Measure.prod_apply (hW hS)]
    apply lintegral_congr_ae
    filter_upwards [hweights, hdec] with w hw hd
    have hh := congrArg (fun m : Measure ℝ => m S)
      (weightedLaw_discount_eq_ranked (μ := μ) ha h.pos (E w).2 hd hw.1)
    change Q.map (V ∘ Prod.mk w) S = Q.map (W ∘ Prod.mk w) S at hh
    have hVw : Measurable (V ∘ Prod.mk w) := hV.comp (measurable_const.prodMk measurable_id)
    have hWw : Measurable (W ∘ Prod.mk w) := hW.comp (measurable_const.prodMk measurable_id)
    rwa [Measure.map_apply hVw hS, Measure.map_apply hWw hS] at hh
  have hGW : (ν.prod Q).map G = (ν.prod Q).map W := (Measure.map_congr hGV).trans hVW
  let marks (v : ℕ → Ω) (j : ℕ) := a (v j)
  have hmm : Measurable marks := measurable_pi_iff.mpr fun j => ha.comp (measurable_pi_apply j)
  have hWL : (ν.prod Q).map W = ((ν.map D).prod (Q.map marks)).map (markedObservation q) := by
    rw [Measure.map_prod_map ν Q hD hmm, Measure.map_map (measurable_markedObservation q) (hD.prodMap hmm)]
    congr 1
    funext v
    unfold W markedObservation weightedSum
    congr 1
    exact tsum_congr fun j => by
      rw [daughterWeight_eq_ranked h.pos]
      change _ = ENNReal.ofReal (negJumpSize (cellProcess 0 1 (η v.1) ⊤) j ^ q) * _
      rw [show cellProcess 0 1 (η v.1) ⊤ = (E v.1).1 from funext fun t => by
        simpa [E, expPath] using C67.homogeneous_cellProcess (hη.cadlag v.1) zero_lt_one t]
      rfl
  have hmark := map_markedSum_product h.pos h.kappa_lower hshift hZ
  rw [hZ.law_marks, killedDriverLaw_eq hZ.isDriver hy] at hmark
  change _ = ((ν.map D).prod (Q.map marks)).map (markedObservation q) at hmark
  rw [hmark, ← hWL, ← hGW]
  have hPpop : Measurable (fun v : Ω × (ℕ → ℕ) => pop 0 1 (ξ v.1) (ζ v.1)) :=
    (N21.measurable_arrayPop 0).comp
      (measurable_const.prodMk ((measurable_drivingArray hξ).comp measurable_fst))
  have hGmap : (ν.prod Q).map G = (P.map (fun v => pop 0 1 (ξ v.1) (ζ v.1))).map
      (areaObservation q) := by
    rw [hpoplaw, ← hKlaw]
    have hY' : AEMeasurable Y ((ν.prod Q).map K) := hKlaw.symm ▸ hY
    rw [AEMeasurable.map_map_of_aemeasurable hY' hK.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (measurable_areaObservation q).aemeasurable
        (hY'.comp_measurable hK)]
    rfl
  rw [hGmap, Measure.map_map (measurable_areaObservation q) hPpop,
    ← map_areaTilted_genLimit_eq_biased h11 h hξ hA hP]
  apply Measure.map_congr
  have hfst := T68P.map_fst_areaTilted_eq_withDensity_genLimit hA hP
  have hquasi : QuasiMeasurePreserving Prod.fst P μ :=
    ⟨measurable_fst, hfst.symm ▸ withDensity_absolutelyContinuous _ _⟩
  filter_upwards [hquasi.ae hpop] with v hv
  change (liminf (fun n : ℕ => populationMass q (pop 0 1 (ξ v.1) (ζ v.1) n)) atTop).toReal = _
  simp_rw [populationMass_pop]
  exact congrArg ENNReal.toReal (hv.comp tendsto_natCast_atTop_atTop).liminf_eq

end GrowthFragmentationArea.N6
