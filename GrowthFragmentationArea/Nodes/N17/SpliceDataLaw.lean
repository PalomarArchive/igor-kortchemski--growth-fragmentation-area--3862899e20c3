/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N17.SpliceMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open GrowthFragmentationMartingales
open N6 (KilledDriver DrivingArray)
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationArea.N17

private def forgetDriver : KilledDriver → Path × ℝ≥0∞ :=
  Prod.map (fun d : DLoc => d.1) id

private def forgetArray (d : DrivingArray) : (Ulam → Path) × (Ulam → ℝ≥0∞) :=
  (fun u => (d u).1.1, fun u => (d u).2)

private theorem comap_forgetDriver :
    (inferInstance : MeasurableSpace (Path × ℝ≥0∞)).comap forgetDriver =
      (inferInstance : MeasurableSpace KilledDriver) := by
  change _ = (inferInstance : MeasurableSpace DLoc).prod inferInstance
  rw [forgetDriver, Prod.instMeasurableSpace, MeasurableSpace.comap_prodMap,
    ← GrowthFragmentationMartingales.N17.dloc_measurableSpace_eq_comap, MeasurableSpace.comap_id]

private theorem comap_forgetArray :
    (inferInstance : MeasurableSpace ((Ulam → Path) × (Ulam → ℝ≥0∞))).comap forgetArray =
      (inferInstance : MeasurableSpace DrivingArray) := by
  have hm : Measurable forgetArray :=
    (measurable_pi_iff.mpr fun u => (measurable_pi_iff.mpr DLoc.measurable_eval).comp
      (measurable_pi_apply u).fst).prodMk (measurable_pi_iff.mpr fun u => (measurable_pi_apply u).snd)
  refine le_antisymm hm.comap_le ?_
  rw [MeasurableSpace.pi]
  refine iSup_le fun u => ?_
  let F (p : (Ulam → Path) × (Ulam → ℝ≥0∞)) := (p.1 u, p.2 u)
  have hU : Measurable F :=
    ((measurable_pi_apply u).comp measurable_fst).prodMk
      ((measurable_pi_apply u).comp measurable_snd)
  calc
    _ = MeasurableSpace.comap (fun d : DrivingArray => forgetDriver (d u)) inferInstance :=
      (congrArg (MeasurableSpace.comap (fun d : DrivingArray => d u)) comap_forgetDriver.symm).trans
        (MeasurableSpace.comap_comp)
    _ = MeasurableSpace.comap (F ∘ forgetArray) inferInstance := rfl
    _ ≤ _ := (MeasurableSpace.comap_comp (f := F) (g := forgetArray)).symm.le.trans
      (MeasurableSpace.comap_mono hU.comap_le)

variable {c cm cp : Characteristics} {ωm ωp α : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Z : Ω → Path} {η : Ω → Path} {l : Ω → ℝ≥0∞}
variable {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

noncomputable def lowerData (hη : IsDriver cm η l μ) (w : Ω) : KilledDriver :=
  (N4.driverPath hη w, l w)

theorem measurable_lowerData (hη : IsDriver cm η l μ) : Measurable (lowerData hη) :=
  (N4.measurable_driverPath hη).prodMk hη.measurable_lifetime

noncomputable def jointDataLaw (μ : Measure Ω) (Z : Ω → Path)
    (hη : IsDriver cm η l μ) (hξ : IsCellDriving c ξ ζ μ) :
    Measure (Path × (KilledDriver × DrivingArray)) :=
  (μ.map Z).prod ((μ.map (lowerData hη)).prod (μ.map (N6.drivingArray hξ)))

theorem map_spliceData
    (hZ : IsEntranceLaw cp α Z μ) (hη : IsDriver cm η l μ) (hξ : IsCellDriving c ξ ζ μ)
    (hI₁ : IndepFun Z (fun w => ((η w, l w), (ξ w, ζ w))) μ)
    (hI₂ : IndepFun (fun w => (η w, l w)) (fun w => (ξ w, ζ w)) μ) :
    μ.map (fun w => (Z w, lowerData hη w, N6.drivingArray hξ w)) = jointDataLaw μ Z hη hξ := by
  let := hZ.1
  have hI₁' : IndepFun Z (fun w => (lowerData hη w, N6.drivingArray hξ w)) μ := by
    have hc : MeasurableSpace.comap (Prod.map forgetDriver forgetArray) inferInstance =
        (inferInstance : MeasurableSpace (KilledDriver × DrivingArray)) := by
      rw [Prod.instMeasurableSpace, MeasurableSpace.comap_prodMap,
        comap_forgetDriver, comap_forgetArray]
      rfl
    unfold IndepFun Kernel.IndepFun
    have he := (congrArg (MeasurableSpace.comap (fun w =>
      (lowerData hη w, N6.drivingArray hξ w))) hc.symm).trans (MeasurableSpace.comap_comp)
    rw [he]
    exact hI₁
  have hI₂' : IndepFun (lowerData hη) (N6.drivingArray hξ) μ := by
    unfold IndepFun Kernel.IndepFun
    have he₁ := (congrArg (MeasurableSpace.comap (lowerData hη))
      comap_forgetDriver.symm).trans (MeasurableSpace.comap_comp)
    have he₂ := (congrArg (MeasurableSpace.comap (N6.drivingArray hξ))
      comap_forgetArray.symm).trans (MeasurableSpace.comap_comp)
    rw [he₁, he₂]
    exact hI₂
  rw [hI₁'.map_prod_eq_prod_map_map (measurable_pi_iff.mpr hZ.2.1).aemeasurable
    ((measurable_lowerData hη).prodMk (N6.measurable_drivingArray hξ)).aemeasurable,
    hI₂'.map_prod_eq_prod_map_map (measurable_lowerData hη).aemeasurable
      (N6.measurable_drivingArray hξ).aemeasurable]
  rfl

theorem jointDataLaw_eq
    {Ω' : Type} [MeasurableSpace Ω'] {μ' : Measure Ω'} {Z' : Ω' → Path}
    {η' : Ω' → Path} {l' : Ω' → ℝ≥0∞} {ξ' : Ω' → Ulam → Path} {ζ' : Ω' → Ulam → ℝ≥0∞}
    (hZ : IsEntranceLaw cp α Z μ) (hη : IsDriver cm η l μ) (hξ : IsCellDriving c ξ ζ μ)
    (hZ' : IsEntranceLaw cp α Z' μ') (hη' : IsDriver cm η' l' μ')
    (hξ' : IsCellDriving c ξ' ζ' μ') :
    jointDataLaw μ Z hη hξ = jointDataLaw μ' Z' hη' hξ' := by
  let := hZ.1
  let := hZ'.1
  have hZeq := N28.map_path_eq_of_fdd (measurable_pi_iff.mpr hZ.2.1)
    (measurable_pi_iff.mpr hZ'.2.1) (N28.fdd_eq_of_isEntranceLaw hZ hZ')
  have hηeq : μ.map (lowerData hη) = μ'.map (lowerData hη') := N6.killedDriverLaw_eq hη hη'
  have hξeq : μ.map (N6.drivingArray hξ) = μ'.map (N6.drivingArray hξ') := by
    rw [show μ.map (N6.drivingArray hξ) = Measure.infinitePi
        (fun u => μ.map (fun v => N6.drivingArray hξ v u)) from
      (N6.iIndepFun_drivingArray hξ).map_fun_eq_infinitePi_map
        (fun u => (measurable_pi_apply u).comp (N6.measurable_drivingArray hξ))]
    rw [show μ'.map (N6.drivingArray hξ') = Measure.infinitePi
        (fun u => μ'.map (fun v => N6.drivingArray hξ' v u)) from
      (N6.iIndepFun_drivingArray hξ').map_fun_eq_infinitePi_map
        (fun u => (measurable_pi_apply u).comp (N6.measurable_drivingArray hξ'))]
    congr 1
    funext u
    exact N6.killedDriverLaw_eq (hξ.isDriver u) (hξ'.isDriver u)
  unfold jointDataLaw
  rw [hZeq, hηeq, hξeq]

theorem lintegral_spliceMeasure_data
    (h : IsStanding c ωm ωp) (hm : cm.IsShiftOf c ωm) (hp : cp.IsShiftOf c ωp)
    (hα : α < 0) (hZ : IsEntranceLaw cp α Z μ) (hη : IsDriver cm η l μ)
    (hξ : IsCellDriving c ξ ζ μ)
    (hI₁ : IndepFun Z (fun w => ((η w, l w), (ξ w, ζ w))) μ)
    (hI₂ : IndepFun (fun w => (η w, l w)) (fun w => (ξ w, ζ w)) μ)
    {t : ℝ≥0} (ht : 0 < t) (δ : ℝ)
    {G : CellSys → ℝ≥0∞} (hG : Measurable G)
    {K : Path × DrivingArray → ℝ≥0∞} (hK : Measurable K)
    (heK : ∀ (e : Path) (d : DrivingArray), IsCadlag e →
        (∀ u, IsCadlag (cellWithEve α e (fun v => (d v).1.1) (fun v => (d v).2) u)) →
        K (e, d) = G (sysWithEve α e (fun v => (d v).1.1) (fun v => (d v).2))) :
    (∫⁻ X, G X ∂spliceMeasure α δ t μ Z η l ξ ζ) =
      ∫⁻ p, ENNReal.ofReal (p.1 t ^ (-δ)) * K (spliceEve α t p.1 p.2.1, p.2.2)
        ∂jointDataLaw μ Z hη hξ := by
  let J (p : Path × (KilledDriver × DrivingArray)) :=
    ENNReal.ofReal (p.1 t ^ (-δ)) * K (spliceEve α t p.1 p.2.1, p.2.2)
  have hJ : Measurable J :=
    ((((measurable_pi_apply t).comp measurable_fst).pow_const _).ennreal_ofReal).mul
      (hK.comp (((measurable_spliceEve α t).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
        measurable_snd.snd))
  rw [lintegral_spliceMeasure h hm hp hα hZ hη hξ ht δ hG,
    ← map_spliceData hZ hη hξ hI₁ hI₂]
  change _ = ∫⁻ p, J p ∂(μ.map _)
  rw [lintegral_map hJ ((measurable_pi_iff.mpr hZ.2.1).prodMk
    ((measurable_lowerData hη).prodMk (N6.measurable_drivingArray hξ)))]
  apply lintegral_congr_ae
  filter_upwards [ae_splice_cadlag h hm hp hα hZ hη ht,
    ae_sysWithEve_cadlag h hξ α] with w hw hc
  change _ = ENNReal.ofReal (Z w t ^ (-δ)) * K
    (spliceEve α t (Z w) (lowerData hη w), N6.drivingArray hξ w)
  exact congrArg (fun q => ENNReal.ofReal (Z w t ^ (-δ)) * q)
    (heK _ (N6.drivingArray hξ w) hw (hc _ hw)).symm

end GrowthFragmentationArea.N17
