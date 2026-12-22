/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N17.Uniqueness
public import GrowthFragmentationArea.Nodes.N17.MeasureGlue
public import GrowthFragmentationArea.Nodes.N17.SpliceDataLaw
public import GrowthFragmentationArea.Nodes.N17.SpliceConsistency

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open GrowthFragmentationMartingales
open N6 (KilledDriver DrivingArray)

namespace GrowthFragmentationArea.N17

variable {c cm cp : Characteristics} {ωm ωp α : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Z : Ω → Path} {η : Ω → Path} {l : Ω → ℝ≥0∞}
variable {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private theorem lintegral_jointDataLaw
    (hZ : IsEntranceLaw cp α Z μ) (hη : IsDriver cm η l μ) (hξ : IsCellDriving c ξ ζ μ)
    (t : ℝ≥0) (δ : ℝ) {K : Path × DrivingArray → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ p, ENNReal.ofReal (p.1 t ^ (-δ)) * K (spliceEve α t p.1 p.2.1, p.2.2)
        ∂jointDataLaw μ Z hη hξ) =
      ∫⁻ z, ENNReal.ofReal (Z z t ^ (-δ)) *
        ∫⁻ m, ∫⁻ d, K (concatAt (Z z) t (cellProcess α (Z z t) (η m) (l m)), d)
          ∂(μ.map (N6.drivingArray hξ)) ∂μ ∂μ := by
  let := hZ.1
  let μm := μ.map (lowerData hη)
  let μd := μ.map (N6.drivingArray hξ)
  let : IsProbabilityMeasure μm :=
    (Measure.isProbabilityMeasure_map_iff (measurable_lowerData hη).aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure μd :=
    (Measure.isProbabilityMeasure_map_iff (N6.measurable_drivingArray hξ).aemeasurable).mpr inferInstance
  let J (p : Path × (KilledDriver × DrivingArray)) :=
    K (spliceEve α t p.1 p.2.1, p.2.2)
  let W (f : Path) := ENNReal.ofReal (f t ^ (-δ))
  have hW : Measurable W := ((measurable_pi_apply t).pow_const _).ennreal_ofReal
  have hJ : Measurable J :=
    hK.comp (((measurable_spliceEve α t).comp
      (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
  change (∫⁻ p, W p.1 * J p ∂(μ.map Z).prod (μm.prod μd)) = _
  have hWJ : Measurable (fun p : Path × (KilledDriver × DrivingArray) => W p.1 * J p) :=
    (hW.comp measurable_fst).mul hJ
  rw [lintegral_prod _ hWJ.aemeasurable]
  have hfactor (f : Path) :
      (∫⁻ p, W f * J (f, p) ∂(μm.prod μd)) = W f * ∫⁻ p, J (f, p) ∂(μm.prod μd) :=
    lintegral_const_mul _ (hJ.comp measurable_prodMk_left)
  simp_rw [hfactor]
  have hL : Measurable (fun f : Path => W f * ∫⁻ p, J (f, p) ∂(μm.prod μd)) :=
    hW.mul hJ.lintegral_prod_right'
  rw [lintegral_map hL (measurable_pi_iff.mpr hZ.2.1)]
  apply lintegral_congr
  intro z
  congr 1
  have hJz : Measurable (fun p : KilledDriver × DrivingArray => J (Z z, p)) :=
    hJ.comp measurable_prodMk_left
  rw [lintegral_prod _ hJz.aemeasurable, lintegral_map (hJz.lintegral_prod_right') (measurable_lowerData hη)]
  rfl

theorem spliceMeasure_consistent
    (h : IsStanding c ωm ωp) (hm : cm.IsShiftOf c ωm) (hp : cp.IsShiftOf c ωp)
    (hα : α < 0) (hZ : IsEntranceLaw cp α Z μ) (hη : IsDriver cm η l μ)
    (hξ : IsCellDriving c ξ ζ μ)
    (hI₁ : IndepFun Z (fun w => ((η w, l w), (ξ w, ζ w))) μ)
    (hI₂ : IndepFun (fun w => (η w, l w)) (fun w => (ξ w, ζ w)) μ)
    {t u : ℝ≥0} (ht : 0 < t) (htu : t ≤ u) :
    (spliceMeasure α (ωp - ωm) t μ Z η l ξ ζ).restrict
        {X | (u : ℝ≥0∞) < pathLifetime (X []).1} =
      spliceMeasure α (ωp - ωm) u μ Z η l ξ ζ := by
  classical
  let := hZ.1
  have hu := ht.trans_le htu
  obtain ⟨P, mP, μp, ηp, lp, hηp⟩ := exists_driver cp
  let _ := mP
  rw [Measure.restrict_congr_set (ae_splice_survival h hm hp hα hZ hη hξ ht _ hu)]
  ext B hB
  let G := B.indicator (fun _ : CellSys => (1 : ℝ≥0∞))
  have hG : Measurable G := measurable_const.indicator hB
  obtain ⟨K, hK, heK⟩ := exists_sysWithEve_test α hG
  let U := {X | 0 < eveAt u X}
  let V := {f : Path | 0 < f u}
  let K' (p : Path × DrivingArray) := if p.1 ∈ V then K p else 0
  have hU : MeasurableSet U := measurableSet_lt measurable_const (measurable_eveAt u)
  have hV : MeasurableSet V := measurableSet_lt measurable_const (measurable_pi_apply u)
  have hK' : Measurable K' := hK.ite (measurable_fst hV) measurable_const
  have heK' (e : Path) (d : DrivingArray) (hc : IsCadlag e)
      (hd : ∀ j, IsCadlag (cellWithEve α e (fun v => (d v).1.1) (fun v => (d v).2) j)) :
      K' (e, d) = U.indicator G (sysWithEve α e (fun v => (d v).1.1) (fun v => (d v).2)) := by
    have he : eveAt u (sysWithEve α e (fun v => (d v).1.1) (fun v => (d v).2)) = e u := by
      simp [eveAt, sysWithEve, cellWithEve, toCPath, hc]
    simp only [K', indicator_apply, U, V, mem_ofPred_eq, he, heK e d hc hd]
  rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB]
  change (∫⁻ X in U, G X ∂_) = ∫⁻ X, G X ∂_
  rw [← lintegral_indicator hU,
    lintegral_spliceMeasure_data h hm hp hα hZ hη hξ hI₁ hI₂ ht _
      (hG.indicator hU) hK' heK',
    lintegral_spliceMeasure_data h hm hp hα hZ hη hξ hI₁ hI₂ hu _ hG hK heK,
    lintegral_jointDataLaw hZ hη hξ t _ hK', lintegral_jointDataLaw hZ hη hξ u _ hK]
  let F (e : Path) := ∫⁻ d, K (e, d) ∂(μ.map (N6.drivingArray hξ))
  let : IsProbabilityMeasure (μ.map (N6.drivingArray hξ)) :=
    (Measure.isProbabilityMeasure_map_iff (N6.measurable_drivingArray hξ).aemeasurable).mpr inferInstance
  have hF : Measurable F := hK.lintegral_prod_right'
  have heF (e : Path) :
      (∫⁻ d, K' (e, d) ∂(μ.map (N6.drivingArray hξ))) = V.indicator F e := by
    by_cases he : e ∈ V <;> simp [F, K', he]
  simp_rw [heF]
  let E (v : ℝ≥0) (z m : Ω) :=
    concatAt (Z z) v (cellProcess α (Z z v) (η m) (l m))
  have he (z : Ω) : Measurable (E t z) :=
    measurable_concatAt measurable_const (measurable_cellProcess_driver hη α (Z z t))
  have hind (z : Ω) :
      (∫⁻ m, V.indicator F (E t z m) ∂μ) =
        ∫⁻ m in {m | 0 < E t z m u}, F (E t z m) ∂μ := by
    exact lintegral_indicator (he z hV) (fun m => F (E t z m))
  change (∫⁻ z, _ * ∫⁻ m, V.indicator F (E t z m) ∂μ ∂μ) =
    ∫⁻ z, _ * ∫⁻ m, F (E u z m) ∂μ ∂μ
  simp_rw [hind]
  exact lintegral_entrance_lower_consistent h hm hp hα hZ hη hηp ht htu hF

/-- Construction of the canonical cell-system measure by gluing the
compatible positive-time restrictions. -/
theorem exists_isCanonicalMeasure (h : IsStanding c ωm ωp) (hm : cm.IsShiftOf c ωm)
    (hp : cp.IsShiftOf c ωp) (hα : α < 0) :
    ∃ N : Measure CellSys, IsCanonicalMeasure c cm cp α ωm ωp N := by
  obtain ⟨Ω, mΩ, μ, Z, η, l, ξ, ζ, hZ, hη, hξ, hI₁, hI₂⟩ :=
    exists_canonical_data h hm hp hα
  let _ := mΩ
  let T := Ioi (0 : ℝ≥0)
  let S (t : T) := {X : CellSys | (t.1 : ℝ≥0∞) < pathLifetime (X []).1}
  let ν (t : T) := spliceMeasure α (ωp - ωm) t.1 μ Z η l ξ ζ
  let τ (n : ℕ) : T := ⟨((n + 1 : ℕ) : ℝ≥0)⁻¹, by
    change (0 : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0)⁻¹
    positivity⟩
  have hτ (r : ℝ≥0∞) (hr : 0 < r) : ∃ n : ℕ, ((τ n).1 : ℝ≥0∞) < r := by
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hr.ne'
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact ⟨k, by simpa [τ, ENNReal.coe_inv (by positivity : ((k + 1 : ℕ) : ℝ≥0) ≠ 0)] using hn⟩
  have htime (t : T) : ∃ n, τ n ≤ t := by
    obtain ⟨n, hn⟩ := hτ (t.1 : ℝ≥0∞) (ENNReal.coe_pos.mpr t.2)
    exact ⟨n, (ENNReal.coe_lt_coe.mp hn).le⟩
  have hS : Antitone S := fun _ _ hab _ hx => (ENNReal.coe_le_coe.mpr hab).trans_lt hx
  have hmeas (t u : T) : NullMeasurableSet (S t) (ν u) :=
    ⟨{X | 0 < eveAt t.1 X}, measurableSet_lt measurable_const (measurable_eveAt t.1),
      ae_splice_survival h hm hp hα hZ hη hξ u.2 _ t.2⟩
  have hrest (t u : T) (htu : t ≤ u) : (ν t).restrict (S u) = ν u :=
    spliceMeasure_consistent h hm hp hα hZ hη hξ hI₁ hI₂ t.2 htu
  obtain ⟨N, hNσ, hN0, hN⟩ := exists_measure_of_restrict S ν τ htime hS hmeas hrest
    (fun t => sigmaFinite_spliceMeasure h hm hp hα hZ hη hξ t.2 _)
  have hzero : (⋃ n, S (τ n))ᶜ = {X | pathLifetime (X []).1 = 0} := by
    ext X
    constructor
    · intro hX
      by_contra hn
      obtain ⟨n, hn⟩ := hτ _ (pos_of_ne_zero hn)
      exact hX (mem_iUnion.mpr ⟨n, hn⟩)
    · intro hX hmem
      obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
      change (τ n).1 < pathLifetime (X []).1 at hn
      rw [show pathLifetime (X []).1 = 0 from hX] at hn
      exact (not_lt_of_ge zero_le) hn
  refine ⟨N, hNσ, hzero ▸ hN0, ?_⟩
  intro Ω' mΩ' μ' Z' η' l' ξ' ζ' hZ' hη' hξ' hI₁' hI₂' t ht G hG
  obtain ⟨K, hK, heK⟩ := exists_sysWithEve_test α hG
  change (∫⁻ X, G X ∂N.restrict (S ⟨t, ht⟩)) = _
  rw [hN ⟨t, ht⟩]
  change (∫⁻ X, G X ∂spliceMeasure α (ωp - ωm) t μ Z η l ξ ζ) = _
  rw [lintegral_spliceMeasure_data h hm hp hα hZ hη hξ hI₁ hI₂ ht _ hG hK heK,
    jointDataLaw_eq hZ hη hξ hZ' hη' hξ',
    ← lintegral_spliceMeasure_data h hm hp hα hZ' hη' hξ' hI₁' hI₂' ht _ hG hK heK]
  exact lintegral_spliceMeasure h hm hp hα hZ' hη' hξ' ht _ hG

end GrowthFragmentationArea.N17
