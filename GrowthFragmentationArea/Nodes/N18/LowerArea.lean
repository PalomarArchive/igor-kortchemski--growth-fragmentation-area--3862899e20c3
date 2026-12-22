/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N18.PostSpliceLaw
public import GrowthFragmentationArea.Nodes.N18.ProductSplice
public import GrowthFragmentationArea.Statements.Sections13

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

noncomputable def lowerSystem (α x : ℝ) (η : B → Path) (l : B → ℝ≥0∞)
    (ξ : D → Ulam → Path) (ζ : D → Ulam → ℝ≥0∞) (w : B × D) : CellSys :=
  sysWithEve α (cellProcess α x (η w.1) (l w.1)) (ξ w.2) (ζ w.2)

private theorem aemeasurable_lowerSystem (h : IsStanding c q p) (hm : cm.IsShiftOf c q)
    (hη : IsDriver cm η l ρ) (hξ : IsCellDriving c ξ ζ μ) {x : ℝ} (hx : 0 < x) :
    AEMeasurable (lowerSystem α x η l ξ ζ) (ρ.prod μ) := by
  let _ := hη.isProbabilityMeasure
  let _ := (hξ.isDriver []).isProbabilityMeasure
  let η' (w : B × D) := η w.1
  let l' (w : B × D) := l w.1
  have hη' : IsDriver cm η' l' (ρ.prod μ) := N1.driver_comp measurePreserving_fst hη
  have hξ' : IsCellDriving c (fun w : B × D => ξ w.2) (fun w => ζ w.2) (ρ.prod μ) :=
    N17.cellDriving_comp measurePreserving_snd hξ
  have hc : ∀ᵐ w ∂ρ.prod μ, IsCadlag (cellProcess α x (η' w) (l' w)) :=
    (N17.ae_isCadlag_cellProcess_cm_all h hm hη').mono fun _ hw => hw.1.symm ▸ hw.2 _ hx
  exact N17.aemeasurable_sysWithEve h hξ' α (N17.measurable_cellProcess_driver hη' α x) hc

noncomputable def lowerTail (ρ : Measure B) (μ : Measure D) (α q : ℝ) (η : B → Path)
    (l : B → ℝ≥0∞) (ξ : D → Ulam → Path) (ζ : D → Ulam → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  (ρ.prod μ) {w | r < sysArea q (lowerSystem α 1 η l ξ ζ w)}

theorem measurable_lowerTail :
    Measurable (lowerTail ρ μ α q η l ξ ζ) := by
  apply Antitone.measurable
  intro r s hrs
  exact measure_mono fun w hw => hrs.trans_lt hw

theorem lowerArea_tail_and_finite (h31 : Lemma3_1) (h : IsStanding c q p) (hm : cm.IsShiftOf c q)
    (hη : IsDriver cm η l ρ) (hξ : IsCellDriving c ξ ζ μ)
    {C : ℝ} (hC : IsTailConstant α q p μ ξ ζ C) :
    (∀ᵐ w ∂ρ.prod μ, sysAreaE q (lowerSystem α 1 η l ξ ζ w) ≠ ⊤) ∧
    Tendsto (fun r : ℝ => (lowerTail ρ μ α q η l ξ ζ r).toReal / r ^ (-((p - q) / q))) atTop
      (𝓝 (C * (p / (p - q)))) := by
  let _ := hη.isProbabilityMeasure
  let _ := (hξ.isDriver []).isProbabilityMeasure
  let η' (w : B × D) := η w.1
  let l' (w : B × D) := l w.1
  let ξ' (w : B × D) := ξ w.2
  let ζ' (w : B × D) := ζ w.2
  have hη' : IsDriver cm η' l' (ρ.prod μ) := N1.driver_comp measurePreserving_fst hη
  have hξ' : IsCellDriving c ξ' ζ' (ρ.prod μ) := N17.cellDriving_comp measurePreserving_snd hξ
  have hI : IndepFun (fun w => (η' w, l' w)) (fun w => (ξ' w, ζ' w)) (ρ.prod μ) :=
    indepFun_prod ((measurable_pi_iff.mpr hη.measurable).prodMk hη.measurable_lifetime)
      ((measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr (hξ.isDriver u).measurable).prodMk
        (measurable_pi_iff.mpr fun u => (hξ.isDriver u).measurable_lifetime))
  have h31' := h31 c cm q p α h hm (B × D) (ρ.prod μ) ξ' ζ' η' l' hξ' hη' hI
  have hC' : IsTailConstant α q p (ρ.prod μ) ξ' ζ' C := by
    refine hC.congr' (Eventually.of_forall fun r => ?_)
    have hset : MeasurableSet {w | r < area α 1 q (ξ w) (ζ w)} :=
      measurableSet_lt measurable_const (N6.measurable_area_one hξ)
    have he := Measure.map_apply (μ := ρ.prod μ) measurable_snd hset
    rw [measurePreserving_snd.map_eq] at he
    change μ {w | r < area α 1 q (ξ w) (ζ w)} =
      (ρ.prod μ) {w | r < area α 1 q (ξ' w) (ζ' w)} at he
    rw [he]
  refine ⟨?_, h31'.2.2 C hC'⟩
  let F := fun w => sysArea q (lowerSystem α 1 η l ξ ζ w)
  have hF : AEMeasurable F (ρ.prod μ) :=
    (measurable_sysArea q).comp_aemeasurable (aemeasurable_lowerSystem h hm hη hξ one_pos)
  have he : (ρ.prod μ).map F {0} = 0 := by
    have hl := h31'.1
    change (ρ.prod μ).map F = _ at hl
    rw [hl, withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton,
      Real.volume_singleton, zero_smul, lintegral_zero_measure]
  rw [Measure.map_apply_of_aemeasurable hF (measurableSet_singleton _)] at he
  refine ae_iff.mpr (measure_mono_null ?_ he)
  intro w hw
  change F w ∈ ({0} : Set ℝ)
  change ¬ sysAreaE q (lowerSystem α 1 η l ξ ζ w) ≠ ⊤ at hw
  simp [F, sysArea, not_ne_iff.mp hw]

theorem canonical_post_tail (h : IsStanding c q p) (hm : cm.IsShiftOf c q)
    (hp : cp.IsShiftOf c p) (hα : α < 0) (hN : IsCanonicalMeasure c cm cp α q p N)
    (hZ : IsEntranceLaw cp α Z ν) (hη : IsDriver cm η l ρ) (hξ : IsCellDriving c ξ ζ μ)
    (hfinite : ∀ᵐ w ∂ρ.prod μ, sysAreaE q (lowerSystem α 1 η l ξ ζ w) ≠ ⊤)
    {t : ℝ≥0} (ht : 0 < t) {r : ℝ} (hr : 0 < r) :
    N ({X | ENNReal.ofReal r < areaAfter q t X} ∩ {X | (t : ℝ≥0∞) < pathLifetime (X []).1}) =
      ∫⁻ z, ENNReal.ofReal (Z z t ^ (-(p - q))) *
        lowerTail ρ μ α q η l ξ ζ (r / Z z t ^ q) ∂ν := by
  let _ := hη.isProbabilityMeasure
  let _ := (hξ.isDriver []).isProbabilityMeasure
  rw [canonical_restrict_apply_prod h hm hp hα hN hZ hη hξ ht
    (measurableSet_lt measurable_const (measurable_areaAfter q t))]
  apply lintegral_congr_ae
  have hpast := N28.entranceJumpSummable_of_realization N28.entranceRealizationSummable_proof
    c cp p α h.isAdmissible hα h.spineNonLattice hp A ν Z hZ t q h.pos h.kappa_lower.le
  filter_upwards [hZ.2.2.1, N17.ae_pos_of_isEntranceLaw h hp hα hZ ht, hpast] with z hz hx hpre
  congr 1
  let x := Z z t
  let s := r / x ^ q
  let V := {u : ℝ | s < u}
  let U := {u : ℝ≥0∞ | ENNReal.ofReal r < u}
  let F (w : B × D) := sysArea q (lowerSystem α 1 η l ξ ζ w)
  have hF : AEMeasurable F (ρ.prod μ) :=
    (measurable_sysArea q).comp_aemeasurable (aemeasurable_lowerSystem h hm hη hξ one_pos)
  have hV : MeasurableSet V := measurableSet_Ioi
  have hU : MeasurableSet U := measurableSet_Ioi
  have hI : Measurable (V.indicator (fun _ : ℝ => (1 : ℝ≥0∞))) := measurable_const.indicator hV
  have htail : lowerTail ρ μ α q η l ξ ζ s =
      ∫⁻ w, ∫⁻ d, V.indicator (fun _ => (1 : ℝ≥0∞)) (F (w,d)) ∂μ ∂ρ := by
    change (ρ.prod μ) (F ⁻¹' V) = _
    rw [← Measure.map_apply_of_aemeasurable hF hV, ← lintegral_indicator_one hV]
    let I := V.indicator (fun _ : ℝ => (1 : ℝ≥0∞))
    change (∫⁻ y, I y ∂(ρ.prod μ).map F) = _
    rw [lintegral_map' hI.aemeasurable hF]
    change (∫⁻ y, (I ∘ F) y ∂ρ.prod μ) = _
    rw [lintegral_prod _ (hI.comp_aemeasurable hF)]
    rfl
  change (∫⁻ w, μ {d | sysWithEve α
    (concatAt (Z z) t (cellProcess α x (η w) (l w))) (ξ d) (ζ d) ∈
      {X | ENNReal.ofReal r < areaAfter q t X}} ∂ρ) = lowerTail ρ μ α q η l ξ ζ s
  rw [htail]
  apply lintegral_congr_ae
  filter_upwards [N17.ae_isCadlag_cellProcess_cm_all (α := α) h hm hη,
    N6.ae_eve_jumpPowers_ne_top (α := α) h hm hη, Measure.ae_ae_of_ae_prod hfinite] with w hw hfin hwfin
  let g := cellProcess α x (η w) (l w)
  let g₁ := cellProcess α 1 (η w) (l w)
  let e := concatAt (Z z) t g
  have hg : IsCadlag g := by dsimp [g]; rw [hw.1]; exact hw.2 _ hx
  have hg₁ : IsCadlag g₁ := by dsimp [g₁]; rw [hw.1]; exact hw.2 _ one_pos
  have he : IsCadlag e := N17.isCadlag_concatAt hz hg t
  have hgfin : jumpPowerSum g q ⊤ ≠ ⊤ :=
    jumpPowerSum_cellProcess_ne_top_of_unit hx (hη.cadlag w) hfin.1
  have hefin : jumpPowerSum e q ⊤ ≠ ⊤ := jumpPowerSum_concatAt_ne_top hz hg hpre hgfin
  let P (d : D) := areaAfter q t (sysWithEve α e (ξ d) (ζ d))
  let Q (d : D) := sysAreaE q (sysWithEve α g (ξ d) (ζ d))
  have hP : AEMeasurable P μ := (measurable_areaAfter q t).comp_aemeasurable
    (N17.aemeasurable_sysWithEve h hξ α measurable_const (Eventually.of_forall fun _ => he))
  have hQ : AEMeasurable Q μ := (measurable_sysAreaE q).comp_aemeasurable
    (N17.aemeasurable_sysWithEve h hξ α measurable_const (Eventually.of_forall fun _ => hg))
  change μ (P ⁻¹' U) = _
  rw [← Measure.map_apply_of_aemeasurable hP hU, map_areaAfter_sysWithEve h hξ hg he hefin hgfin,
    Measure.map_apply_of_aemeasurable hQ hU]
  have hFw : AEMeasurable (fun d => F (w,d)) μ := (measurable_sysArea q).comp_aemeasurable
    (N17.aemeasurable_sysWithEve h hξ α (e := fun _ => g₁) measurable_const
      (Eventually.of_forall fun _ => hg₁))
  rw [← lintegral_map' hI.aemeasurable hFw]
  change μ (Q ⁻¹' U) = ∫⁻ u, V.indicator 1 u ∂μ.map (fun d => F (w,d))
  rw [lintegral_indicator_one hV, Measure.map_apply_of_aemeasurable hFw hV]
  apply measure_congr
  filter_upwards [hwfin, N17.ae_sysWithEve_cadlag h hξ α] with d hd hc
  have hscale : sysWithEve α g (ξ d) (ζ d) = scaleSys α x (sysWithEve α g₁ (ξ d) (ζ d)) := by
    rw [sysWithEve_scale α hx g₁ (ξ d) (ζ d) (hc g₁ hg₁)]
    congr 1
    funext a
    simpa only [g, g₁, mul_one] using N28.cellProcess_scale α hx 1 (η w) (l w) a
  apply propext
  change ENNReal.ofReal r < Q d ↔ s < F (w,d)
  unfold Q
  rw [hscale, sysAreaE_scaleSys α hx]
  have hxq := Real.rpow_pos_of_pos hx q
  have hsg : 0 ≤ s := (div_pos hr hxq).le
  have hE : ENNReal.ofReal r = ENNReal.ofReal (x ^ q) * ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_mul hxq.le, show x ^ q * s = r by rw [mul_comm]; exact div_mul_cancel₀ _ hxq.ne']
  rw [hE, ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hxq).ne' ENNReal.ofReal_ne_top]
  exact ENNReal.ofReal_lt_iff_lt_toReal hsg hd

end GrowthFragmentationArea.N18
