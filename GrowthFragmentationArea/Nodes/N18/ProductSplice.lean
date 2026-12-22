/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N18.SpliceJumps
public import GrowthFragmentationArea.Nodes.N6.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales

namespace GrowthFragmentationArea.N18

variable {c cm cp : Characteristics} {q p α : ℝ} {N : Measure CellSys}
  {A B D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
  {ν : Measure A} {ρ : Measure B} {μ : Measure D}
  {Z : A → Path} {η : B → Path} {l : B → ℝ≥0∞}
  {ξ : D → Ulam → Path} {ζ : D → Ulam → ℝ≥0∞}

theorem canonical_lintegral_prod (h : IsStanding c q p) (hm : cm.IsShiftOf c q) (hp : cp.IsShiftOf c p)
    (hα : α < 0) (hN : IsCanonicalMeasure c cm cp α q p N)
    (hZ : IsEntranceLaw cp α Z ν) (hη : IsDriver cm η l ρ)
    (hξ : IsCellDriving c ξ ζ μ) {t : ℝ≥0} (ht : 0 < t)
    {G : CellSys → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ X in {X | (t : ℝ≥0∞) < pathLifetime (X []).1}, G X ∂N) =
      ∫⁻ z, ENNReal.ofReal (Z z t ^ (-(p - q))) *
        (∫⁻ w, ∫⁻ d, G (sysWithEve α
          (concatAt (Z z) t (cellProcess α (Z z t) (η w) (l w))) (ξ d) (ζ d)) ∂μ ∂ρ) ∂ν := by
  let _ := hZ.1
  let _ := hη.isProbabilityMeasure
  let _ := (hξ.isDriver []).isProbabilityMeasure
  let T := B × D
  let ν' := ν.prod (ρ.prod μ)
  let Z' (w : A × T) := Z w.1
  let η' (w : A × T) := η w.2.1
  let l' (w : A × T) := l w.2.1
  let ξ' (w : A × T) := ξ w.2.2
  let ζ' (w : A × T) := ζ w.2.2
  have hZ' : IsEntranceLaw cp α Z' ν' := N17.entranceLaw_prod hZ
  let hf : MeasurePreserving (Prod.fst : T → B) (ρ.prod μ) ρ := measurePreserving_fst
  let hs : MeasurePreserving (Prod.snd : T → D) (ρ.prod μ) μ := measurePreserving_snd
  let ht' : MeasurePreserving (Prod.snd : A × T → T) ν' (ρ.prod μ) := measurePreserving_snd
  have hη' : IsDriver cm η' l' ν' := N1.driver_comp (hf.comp ht') hη
  have hξ' : IsCellDriving c ξ' ζ' ν' := N17.cellDriving_comp (hs.comp ht') hξ
  have hηm : Measurable (fun w => (η w, l w)) :=
    (measurable_pi_iff.mpr hη.measurable).prodMk hη.measurable_lifetime
  have hξm : Measurable (fun d => (ξ d, ζ d)) :=
    (measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr (hξ.isDriver u).measurable).prodMk
      (measurable_pi_iff.mpr fun u => (hξ.isDriver u).measurable_lifetime)
  have hI₁ : IndepFun Z' (fun w => ((η' w, l' w), (ξ' w, ζ' w))) ν' :=
    indepFun_prod (measurable_pi_iff.mpr hZ.2.1)
      ((hηm.comp measurable_fst).prodMk (hξm.comp measurable_snd))
  have hI₂ : IndepFun (fun w => (η' w, l' w)) (fun w => (ξ' w, ζ' w)) ν' :=
    N17.indepFun_snd_prod (indepFun_prod hηm hξm)
  rw [hN.2.2 (A × T) ν' Z' η' l' ξ' ζ' hZ' hη' hξ' hI₁ hI₂ t ht G hG]
  let J (w : A × T) := G (N17.spliceSystem α t Z' η' l' ξ' ζ' w)
  have hJ : AEMeasurable J ν' := hG.comp_aemeasurable
    (N17.aemeasurable_spliceSystem h hm hp hα hZ' hη' hξ' ht)
  let W (z : A) := ENNReal.ofReal (Z z t ^ (-(p - q)))
  have hW : Measurable W := ((hZ.2.1 t).pow_const _).ennreal_ofReal
  change (∫⁻ w, W w.1 * J w ∂ν') = _
  have hWJ : AEMeasurable (fun w : A × T => W w.1 * J w) ν' :=
    (hW.comp measurable_fst).aemeasurable.mul hJ
  rw [lintegral_prod _ hWJ]
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hJ.ae_eq_mk] with z hz
  change (∫⁻ w, W z * J (z, w) ∂ρ.prod μ) = _
  have hzw : (fun w : T => J (z, w)) =ᵐ[ρ.prod μ] (fun w => hJ.mk J (z, w)) := hz
  have hJz : AEMeasurable (fun w : T => J (z, w)) (ρ.prod μ) :=
    ((hJ.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr (Filter.EventuallyEq.symm hzw))
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod _ hJz]
  rfl

theorem canonical_restrict_apply_prod (h : IsStanding c q p) (hm : cm.IsShiftOf c q)
    (hp : cp.IsShiftOf c p) (hα : α < 0) (hN : IsCanonicalMeasure c cm cp α q p N)
    (hZ : IsEntranceLaw cp α Z ν) (hη : IsDriver cm η l ρ)
    (hξ : IsCellDriving c ξ ζ μ) {t : ℝ≥0} (ht : 0 < t) {E : Set CellSys} (hE : MeasurableSet E) :
    N (E ∩ {X | (t : ℝ≥0∞) < pathLifetime (X []).1}) =
      ∫⁻ z, ENNReal.ofReal (Z z t ^ (-(p - q))) *
        (∫⁻ w, μ {d | sysWithEve α
          (concatAt (Z z) t (cellProcess α (Z z t) (η w) (l w))) (ξ d) (ζ d) ∈ E} ∂ρ) ∂ν := by
  rw [← Measure.restrict_apply hE, ← lintegral_indicator_one hE]
  let G := E.indicator (fun _ : CellSys => (1 : ℝ≥0∞))
  have hG : Measurable G := measurable_const.indicator hE
  change (∫⁻ X in {X | (t : ℝ≥0∞) < pathLifetime (X []).1}, G X ∂N) = _
  rw [canonical_lintegral_prod h hm hp hα hN hZ hη hξ ht hG]
  apply lintegral_congr_ae
  filter_upwards [hZ.2.2.1, N17.ae_pos_of_isEntranceLaw h hp hα hZ ht] with z hz hzpos
  congr 1
  apply lintegral_congr_ae
  filter_upwards [N17.ae_isCadlag_cellProcess_cm_all (α := α) h hm hη] with w hw
  let e := concatAt (Z z) t (cellProcess α (Z z t) (η w) (l w))
  have he : IsCadlag e := N17.isCadlag_concatAt hz (hw.1.symm ▸ hw.2 _ hzpos) t
  let F (d : D) := sysWithEve α e (ξ d) (ζ d)
  have hF : AEMeasurable F μ :=
    N17.aemeasurable_sysWithEve h hξ α measurable_const (Eventually.of_forall fun _ => he)
  change (∫⁻ d, G (F d) ∂μ) = μ (F ⁻¹' E)
  rw [← lintegral_map' hG.aemeasurable hF]
  exact (lintegral_indicator_one hE).trans (Measure.map_apply_of_aemeasurable hF hE)

end GrowthFragmentationArea.N18
