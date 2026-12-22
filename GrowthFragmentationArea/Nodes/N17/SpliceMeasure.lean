/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N17.SystemReadout
public import GrowthFragmentationArea.Nodes.N17.Survival

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open GrowthFragmentationMartingales
open N6 (KilledDriver DrivingArray)

namespace GrowthFragmentationArea.N17

variable {c cm cp : Characteristics} {ωm ωp α : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Z : Ω → Path} {η : Ω → Path} {l : Ω → ℝ≥0∞}
variable {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

noncomputable def spliceEve (α : ℝ) (t : ℝ≥0) (f : Path) (d : KilledDriver) : Path :=
  concatAt f t (cellProcess α (f t) d.1.1 d.2)

theorem measurable_spliceEve (α : ℝ) (t : ℝ≥0) :
    Measurable (fun p : Path × KilledDriver => spliceEve α t p.1 p.2) :=
  measurable_concatAt measurable_fst
    (measurable_pi_iff.mpr fun _ => N6.measurable_cellProcess_eval
      ((measurable_pi_apply t).comp measurable_fst) measurable_snd.fst measurable_snd.snd
      measurable_const α)

def eveAt (t : ℝ≥0) (X : CellSys) : ℝ := (X []).1 t

theorem measurable_eveAt (t : ℝ≥0) : Measurable (eveAt t) :=
  (measurable_pi_apply t).comp (measurable_subtype_coe.comp (measurable_pi_apply []))

noncomputable def spliceSystem (α : ℝ) (t : ℝ≥0) (Z : Ω → Path) (η : Ω → Path)
    (l : Ω → ℝ≥0∞) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (w : Ω) : CellSys :=
  sysWithEve α (concatAt (Z w) t (cellProcess α (Z w t) (η w) (l w))) (ξ w) (ζ w)

noncomputable def spliceMeasure (α δ : ℝ) (t : ℝ≥0) (μ : Measure Ω) (Z : Ω → Path)
    (η : Ω → Path) (l : Ω → ℝ≥0∞) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) :
    Measure CellSys :=
  (μ.map (spliceSystem α t Z η l ξ ζ)).withDensity
    (fun X => ENNReal.ofReal (eveAt t X ^ (-δ)))

section
variable (h : IsStanding c ωm ωp) (hm : cm.IsShiftOf c ωm) (hp : cp.IsShiftOf c ωp)
  (hα : α < 0) (hZ : IsEntranceLaw cp α Z μ) (hη : IsDriver cm η l μ)
  (hξ : IsCellDriving c ξ ζ μ) {t : ℝ≥0} (ht : 0 < t)

include h hm hp hα hZ hη ht in
theorem ae_splice_cadlag :
    ∀ᵐ w ∂μ, IsCadlag (concatAt (Z w) t (cellProcess α (Z w t) (η w) (l w))) := by
  filter_upwards [hZ.2.2.1, ae_pos_of_isEntranceLaw h hp hα hZ ht,
    ae_isCadlag_cellProcess_cm_all (α := α) h hm hη] with w hcad hpos hd
  refine isCadlag_concatAt hcad ?_ t
  rw [hd.1]
  exact hd.2 _ hpos

include h hm hp hα hZ hη ht in
theorem ae_splice_eveAt :
    ∀ᵐ w ∂μ, eveAt t (spliceSystem α t Z η l ξ ζ w) = Z w t := by
  filter_upwards [ae_splice_cadlag h hm hp hα hZ hη ht,
    ae_pos_of_isEntranceLaw h hp hα hZ ht,
    ae_isCadlag_cellProcess_cm_all (α := α) h hm hη] with w hcad hpos hd
  let e := concatAt (Z w) t (cellProcess α (Z w t) (η w) (l w))
  have he : (toCPath e).1 = e := by simp [toCPath, e, hcad]
  change (toCPath e).1 t = Z w t
  rw [he]
  simp only [e, concatAt, lt_irrefl, ite_false, tsub_self]
  rw [hd.1]
  exact cellProcess_zero_top (hη.cadlag w) (hη.zero w) hpos

include h hm hp hα hZ hη hξ ht

theorem aemeasurable_spliceSystem :
    AEMeasurable (spliceSystem α t Z η l ξ ζ) μ := by
  apply aemeasurable_sysWithEve h hξ α ?_ (ae_splice_cadlag h hm hp hα hZ hη ht)
  exact (measurable_spliceEve α t).comp ((measurable_pi_iff.mpr hZ.2.1).prodMk
    ((N4.measurable_driverPath hη).prodMk hη.measurable_lifetime))

theorem sigmaFinite_spliceMeasure (δ : ℝ) :
    SigmaFinite (spliceMeasure α δ t μ Z η l ξ ζ) := by
  let := hZ.1
  let : IsProbabilityMeasure (μ.map (spliceSystem α t Z η l ξ ζ)) :=
    (Measure.isProbabilityMeasure_map_iff (aemeasurable_spliceSystem h hm hp hα hZ hη hξ ht)).mpr
      inferInstance
  unfold spliceMeasure
  infer_instance

theorem lintegral_spliceMeasure (δ : ℝ) {G : CellSys → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ X, G X ∂spliceMeasure α δ t μ Z η l ξ ζ) =
      ∫⁻ w, ENNReal.ofReal (Z w t ^ (-δ)) * G (spliceSystem α t Z η l ξ ζ w) ∂μ := by
  have hw : Measurable (fun X => ENNReal.ofReal (eveAt t X ^ (-δ))) :=
    ((measurable_eveAt t).pow_const _).ennreal_ofReal
  rw [spliceMeasure, lintegral_withDensity_eq_lintegral_mul _ hw hG,
    lintegral_map' (hw.mul hG).aemeasurable (aemeasurable_spliceSystem h hm hp hα hZ hη hξ ht)]
  apply lintegral_congr_ae
  filter_upwards [ae_splice_eveAt (ξ := ξ) (ζ := ζ) h hm hp hα hZ hη ht] with z hz
  simp only [Pi.mul_apply, hz]

/-- On a splice measure the frozen lifetime restriction agrees with the
measurable positive-evaluation restriction. -/
theorem ae_splice_survival (δ : ℝ) {r : ℝ≥0} (hr : 0 < r) :
    {X | (r : ℝ≥0∞) < pathLifetime (X []).1} =ᵐ[spliceMeasure α δ t μ Z η l ξ ζ]
      {X | 0 < eveAt r X} := by
  let X := spliceSystem α t Z η l ξ ζ
  have ha := aemeasurable_spliceSystem h hm hp hα hZ hη hξ ht
  have hM : MeasurableSet {X : CellSys | survivalCertificate r (X []).1} :=
    (measurable_subtype_coe.comp (measurable_pi_apply []) : Measurable
      (fun X : CellSys => (X []).1)) (measurableSet_survivalCertificate r)
  have hc : ∀ᵐ Y ∂μ.map X, survivalCertificate r (Y []).1 := by
    refine (ae_map_iff ha hM).mpr ?_
    filter_upwards [ae_splice_cadlag h hm hp hα hZ hη ht,
      ae_splice_survivalCertificate (t := t) h hp hα hZ hη hr] with w hw hc
    simpa [X, spliceSystem, sysWithEve, cellWithEve, toCPath, hw] using hc
  have hc' : ∀ᵐ Y ∂spliceMeasure α δ t μ Z η l ξ ζ, survivalCertificate r (Y []).1 :=
    (withDensity_absolutelyContinuous _ _).ae_le hc
  apply hc'.mono
  intro Y hY
  unfold survivalCertificate at hY
  exact propext (lt_pathLifetime_iff_of_bounds (Y []).2 hr hY.1 hY.2)


end

end GrowthFragmentationArea.N17
