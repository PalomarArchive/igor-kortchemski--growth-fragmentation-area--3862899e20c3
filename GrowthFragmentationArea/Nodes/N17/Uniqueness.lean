/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N17.EveMarginal
public import GrowthFragmentationMartingales.Proofs.ExistsEntranceLaw

/-!
# Uniqueness of the canonical measure

Uniqueness in `ExistsCanonicalMeasure`, derived from the splice identity and
`Measure.restrict_iUnion_congr`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales

namespace GrowthFragmentationArea.N17

variable {c cm cp : Characteristics} {ωm ωp α : ℝ}

/-- A simultaneous realization of the entrance law and the independent drivers. -/
theorem exists_canonical_data (h : IsStanding c ωm ωp) (_hcm : cm.IsShiftOf c ωm)
    (hcp : cp.IsShiftOf c ωp) (hα : α < 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (Z : Ω → Path) (η : Ω → Path)
      (ζη : Ω → ℝ≥0∞) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞),
      IsEntranceLaw cp α Z μ ∧ IsDriver cm η ζη μ ∧ IsCellDriving c ξ ζ μ ∧
      IndepFun Z (fun ω => ((η ω, ζη ω), (ξ ω, ζ ω))) μ ∧
      IndepFun (fun ω => (η ω, ζη ω)) (fun ω => (ξ ω, ζ ω)) μ := by
  obtain ⟨Ωz, mz, μz, Z₀, hZ₀⟩ := existsEntranceLaw_proof c cp ωp α h.isAdmissible hα
    h.spineNonLattice hcp
  obtain ⟨Ωm, mm, μm, η, ζη, hη⟩ := exists_driver cm
  obtain ⟨Ωξ, mξ, μξ, ξ, ζ, hξ⟩ := existsCellDriving_proof c
  let _ := mz
  let _ := mm
  let _ := mξ
  let _ : IsProbabilityMeasure μz := hZ₀.1
  let _ : IsProbabilityMeasure μm := hη.isProbabilityMeasure
  let _ : IsProbabilityMeasure μξ := (hξ.isDriver []).isProbabilityMeasure
  let Pair := Ωm × Ωξ
  let ν : Measure Pair := μm.prod μξ
  let _ : IsProbabilityMeasure ν := inferInstance
  let _ : IsProbabilityMeasure (μz.prod ν) := inferInstance
  refine ⟨Ωz × Pair, inferInstance, μz.prod ν,
    fun p => Z₀ p.1, fun p => η p.2.1, fun p => ζη p.2.1,
    fun p => ξ p.2.2, fun p => ζ p.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact entranceLaw_prod (μ := ν) hZ₀
  · exact N1.driver_comp ((measurePreserving_fst (μ := μm) (ν := μξ)).comp
      (measurePreserving_snd (μ := μz) (ν := ν))) hη
  · exact cellDriving_comp ((measurePreserving_snd (μ := μm) (ν := μξ)).comp
      (measurePreserving_snd (μ := μz) (ν := ν))) hξ
  · have hηmeas0 : Measurable fun a : Ωm => (η a, ζη a) :=
      (Measurable.of_eval hη.measurable).prodMk hη.measurable_lifetime
    have hξmeas0 : Measurable fun b : Ωξ => (ξ b, ζ b) :=
      (measurable_pi_iff.mpr fun u =>
        (measurable_pi_iff.mpr fun s => (hξ.isDriver u).measurable s)).prodMk
        (measurable_pi_iff.mpr fun u => (hξ.isDriver u).measurable_lifetime)
    have hY : Measurable fun q : Pair => ((η q.1, ζη q.1), (ξ q.2, ζ q.2)) :=
      (hηmeas0.comp measurable_fst).prodMk (hξmeas0.comp measurable_snd)
    exact indepFun_prod (measurable_pi_iff.mpr hZ₀.2.1) hY
  · have hηmeas0 : Measurable fun a : Ωm => (η a, ζη a) :=
      (Measurable.of_eval hη.measurable).prodMk hη.measurable_lifetime
    have hξmeas0 : Measurable fun b : Ωξ => (ξ b, ζ b) :=
      (measurable_pi_iff.mpr fun u =>
        (measurable_pi_iff.mpr fun s => (hξ.isDriver u).measurable s)).prodMk
        (measurable_pi_iff.mpr fun u => (hξ.isDriver u).measurable_lifetime)
    exact indepFun_snd_prod (indepFun_prod hηmeas0 hξmeas0)

/-- For any realization of the data, two canonical measures agree on each survival layer
`{t < ζ_∅}`. -/
theorem restrict_survival_eq_of_isCanonicalMeasure (_h : IsStanding c ωm ωp)
    (_hcm : cm.IsShiftOf c ωm) (_hcp : cp.IsShiftOf c ωp) (_hα : α < 0)
    {N N' : Measure CellSys} (hN : IsCanonicalMeasure c cm cp α ωm ωp N)
    (hN' : IsCanonicalMeasure c cm cp α ωm ωp N')
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → Path} {η : Ω → Path}
    {ζη : Ω → ℝ≥0∞} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hZ : IsEntranceLaw cp α Z μ) (hη : IsDriver cm η ζη μ) (hξ : IsCellDriving c ξ ζ μ)
    (hInd1 : IndepFun Z (fun ω => ((η ω, ζη ω), (ξ ω, ζ ω))) μ)
    (hInd2 : IndepFun (fun ω => (η ω, ζη ω)) (fun ω => (ξ ω, ζ ω)) μ)
    {t : ℝ≥0} (ht : 0 < t) :
    N.restrict {𝒳 | (t : ℝ≥0∞) < pathLifetime (𝒳 []).1} =
      N'.restrict {𝒳 | (t : ℝ≥0∞) < pathLifetime (𝒳 []).1} := by
  apply Measure.ext
  intro B hB
  let S := {𝒳 : CellSys | (t : ℝ≥0∞) < pathLifetime (𝒳 []).1}
  let G : CellSys → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hG : Measurable G := measurable_const.indicator hB
  have hNid := hN.2.2 Ω μ Z η ζη ξ ζ hZ hη hξ hInd1 hInd2 t ht G hG
  have hN'id := hN'.2.2 Ω μ Z η ζη ξ ζ hZ hη hξ hInd1 hInd2 t ht G hG
  calc
    (N.restrict S) B = ∫⁻ 𝒳 in S, G 𝒳 ∂N := by
      rw [show G = B.indicator (fun _ => 1) from rfl]
      exact (lintegral_indicator_one hB).symm
    _ = ∫⁻ 𝒳 in S, G 𝒳 ∂N' := by rw [hNid, hN'id]
    _ = (N'.restrict S) B := by
      rw [show G = B.indicator (fun _ => 1) from rfl]
      exact lintegral_indicator_one hB

/-- Uniqueness of the canonical measure characterized by `IsCanonicalMeasure`. -/
theorem isCanonicalMeasure_unique (h : IsStanding c ωm ωp) (hcm : cm.IsShiftOf c ωm)
    (hcp : cp.IsShiftOf c ωp) (hα : α < 0)
    {N N' : Measure CellSys} (hN : IsCanonicalMeasure c cm cp α ωm ωp N)
    (hN' : IsCanonicalMeasure c cm cp α ωm ωp N') : N = N' := by
  obtain ⟨Ω, mΩ, μ, Z, η, ζη, ξ, ζ, hZ, hη, hξ, hInd1, hInd2⟩ :=
    exists_canonical_data (c := c) (cm := cm) (cp := cp) (ωm := ωm) (ωp := ωp) (α := α)
      h hcm hcp hα
  let _ := mΩ
  let S : ℕ → Set CellSys := fun k =>
    {𝒳 | ((((k + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) < pathLifetime (𝒳 []).1}
  have hS (k : ℕ) : N.restrict (S k) = N'.restrict (S k) := by
    dsimp only [S]
    exact restrict_survival_eq_of_isCanonicalMeasure h hcm hcp hα hN hN'
      hZ hη hξ hInd1 hInd2 (t := (((k + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0)) (by positivity)
  have hUnion : (⋃ k : ℕ, S k) = {𝒳 : CellSys | (0 : ℝ≥0∞) < pathLifetime (𝒳 []).1} := by
    ext 𝒳
    simp only [mem_iUnion, mem_ofPred_eq, S]
    constructor
    · rintro ⟨k, hk⟩
      exact (ENNReal.coe_lt_coe.mpr (show (0 : ℝ≥0) < (((k + 1 : ℕ) : ℝ≥0)⁻¹) from by positivity)).trans hk
    · intro hpos
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
      have hn0 : n ≠ 0 := by
        intro h0
        rw [h0] at hn
        simp at hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      refine ⟨k, ?_⟩
      have hcoe : (((k + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) = ((k + 1 : ℕ) : ℝ≥0∞) := by norm_num
      have hinv : ((((k + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) =
          ((((k + 1 : ℕ) : ℝ≥0) : ℝ≥0∞)⁻¹) :=
        ENNReal.coe_inv (by positivity : (((k + 1 : ℕ) : ℝ≥0) ≠ 0))
      rw [hinv, hcoe]
      exact hn
  have hrestrict : N.restrict {𝒳 : CellSys | (0 : ℝ≥0∞) < pathLifetime (𝒳 []).1} =
      N'.restrict {𝒳 : CellSys | (0 : ℝ≥0∞) < pathLifetime (𝒳 []).1} := by
    rw [← hUnion]
    exact (Measure.restrict_iUnion_congr (μ := N) (ν := N') (s := S)).mpr hS
  have hN0 : N {𝒳 : CellSys | pathLifetime (𝒳 []).1 = 0} = 0 := hN.2.1
  have hN'0 : N' {𝒳 : CellSys | pathLifetime (𝒳 []).1 = 0} = 0 := hN'.2.1
  have hNae : ∀ᵐ 𝒳 ∂N, (0 : ℝ≥0∞) < pathLifetime (𝒳 []).1 := by
    have hcompl : {𝒳 : CellSys | ¬ (0 : ℝ≥0∞) < pathLifetime (𝒳 []).1} =
        {𝒳 : CellSys | pathLifetime (𝒳 []).1 = 0} := by
      ext 𝒳
      simp only [mem_ofPred_eq, not_lt]
      exact ⟨fun h => le_antisymm h (zero_le), fun h => by rw [h]⟩
    rw [ae_iff, hcompl]
    exact hN0
  have hN'ae : ∀ᵐ 𝒳 ∂N', (0 : ℝ≥0∞) < pathLifetime (𝒳 []).1 := by
    have hcompl : {𝒳 : CellSys | ¬ (0 : ℝ≥0∞) < pathLifetime (𝒳 []).1} =
        {𝒳 : CellSys | pathLifetime (𝒳 []).1 = 0} := by
      ext 𝒳
      simp only [mem_ofPred_eq, not_lt]
      exact ⟨fun h => le_antisymm h (zero_le), fun h => by rw [h]⟩
    rw [ae_iff, hcompl]
    exact hN'0
  have hN_eq : N.restrict {𝒳 : CellSys | (0 : ℝ≥0∞) < pathLifetime (𝒳 []).1} = N :=
    Measure.restrict_eq_self_of_ae_mem hNae
  have hN'_eq : N'.restrict {𝒳 : CellSys | (0 : ℝ≥0∞) < pathLifetime (𝒳 []).1} = N' :=
    Measure.restrict_eq_self_of_ae_mem hN'ae
  rw [← hN_eq, ← hN'_eq, hrestrict]

end GrowthFragmentationArea.N17
