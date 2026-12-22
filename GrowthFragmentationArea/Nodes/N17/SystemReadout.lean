/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N17.EveMarginal
public import GrowthFragmentationArea.Nodes.N15.Drift
public import GrowthFragmentationMartingales.Proofs.L32.PastRanks
public import GrowthFragmentationMartingales.Proofs.Entrance.RawWindow

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open GrowthFragmentationMartingales
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationArea.N17

open N6 (DrivingArray)

variable {c : Characteristics} {ωm ωp : ℝ}

theorem measurable_rawSystem (α : ℝ) :
    Measurable (fun p : DLoc × DrivingArray =>
      cellWithEve α p.1.1 (fun u => (p.2 u).1.1) (fun u => (p.2 u).2)) := by
  let X (p : DLoc × DrivingArray) :=
    cellWithEve α p.1.1 (fun u => (p.2 u).1.1) (fun u => (p.2 u).2)
  have hD (u : Ulam) : Measurable (fun p : DLoc × DrivingArray => p.2 u) :=
    (measurable_pi_apply u).comp measurable_snd
  apply measurable_pi_iff.mpr
  intro u
  change Measurable (fun p => X p u)
  have hstart (j : ℕ) (u : Ulam) : Measurable (fun p => negJumpSize (X p u) j) := by
    induction u generalizing j with
    | nil =>
      exact (N6.measurable_rankedNegJump_dloc j).2.comp measurable_fst
    | cons k u ih =>
      exact (N6.measurable_ranked_cellProcess (ih k) (hD (k :: u)).fst
        (hD (k :: u)).snd α j).2
  cases u with
  | nil => exact measurable_pi_iff.mpr fun t => (DLoc.measurable_eval t).comp measurable_fst
  | cons j u =>
    exact measurable_pi_iff.mpr fun _ => N6.measurable_cellProcess_eval
      (hstart j u) (hD (j :: u)).fst (hD (j :: u)).snd measurable_const α

/-- A measurable system test extends to the coordinate space of raw paths. -/
theorem exists_rawSystem_test {G : CellSys → ℝ≥0∞} (hG : Measurable G) :
    ∃ B : (Ulam → Path) → ℝ≥0∞, Measurable B ∧
      ∀ X : CellSys, B (fun u => (X u).1) = G X := by
  let val (X : CellSys) (u : Ulam) := (X u).1
  have he : MeasurableSpace.comap val inferInstance = (inferInstance : MeasurableSpace CellSys) := by
    rw [show val = (fun X u => (X u).1) from rfl, MeasurableSpace.comap_process_pi]
    change (⨆ u : Ulam, (inferInstance : MeasurableSpace Path).comap
      ((fun f : CPath => f.1) ∘ fun X : CellSys => X u)) =
      ⨆ u : Ulam, (inferInstance : MeasurableSpace CPath).comap (fun X : CellSys => X u)
    simp only [← MeasurableSpace.comap_comp, CPath.instMeasurableSpace,
      Subtype.instMeasurableSpace]
    rfl
  obtain ⟨B, hB, heB⟩ := (show Measurable[MeasurableSpace.comap val inferInstance] G from
    he.symm ▸ hG).exists_eq_measurable_comp
  exact ⟨B, hB, fun X => (congrFun heB X).symm⟩

/-- A measurable version of the system test with Eve as an explicit path input. -/
theorem exists_sysWithEve_test (α : ℝ) {G : CellSys → ℝ≥0∞} (hG : Measurable G) :
    ∃ K : Path × DrivingArray → ℝ≥0∞, Measurable K ∧
      ∀ (e : Path) (d : DrivingArray), IsCadlag e →
        (∀ u, IsCadlag (cellWithEve α e (fun v => (d v).1.1) (fun v => (d v).2) u)) →
        K (e, d) = G (sysWithEve α e (fun v => (d v).1.1) (fun v => (d v).2)) := by
  obtain ⟨B, hB, heB⟩ := exists_rawSystem_test hG
  obtain ⟨K, hK, heK⟩ := GrowthFragmentationMartingales.N17.exists_measurable_rawPath_observation
    (hB.comp (measurable_rawSystem α))
  refine ⟨K, hK, fun e d he hc => ?_⟩
  rw [heK (⟨e, he⟩ : DLoc), ← heB]
  apply congrArg B
  funext u
  simp [sysWithEve, toCPath, hc u]

theorem ae_sysWithEve_cadlag (h : IsStanding c ωm ωp)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (α : ℝ) :
    ∀ᵐ w ∂μ, ∀ e : Path, IsCadlag e →
      ∀ u, IsCadlag (cellWithEve α e (ξ w) (ζ w) u) := by
  have hd : ∀ᵐ w ∂μ, ∀ u : Ulam, Tendsto (ξ w u) atTop atBot :=
    ae_all_iff.mpr fun u => h.ae_tendsto_atBot_driver (hξ.isDriver u)
  have hl : ∀ᵐ w ∂μ, ∀ u : Ulam, ζ w u = ⊤ :=
    ae_all_iff.mpr fun u => DriverLLN.ae_lifetime_eq_top c (fun w => ξ w u)
      (fun w => ζ w u) μ (hξ.isDriver u) h.killing_eq
  filter_upwards [hd, hl] with w hw hwl e he u
  cases u with
  | nil => exact he
  | cons j u =>
    change IsCadlag (cellProcess α _ (ξ w (j :: u)) (ζ w (j :: u)))
    rw [hwl]
    by_cases hx : 0 < negJumpSize (cellWithEve α e (ξ w) (ζ w) u) j
    · exact isCadlag_cellProcess_of_tendsto_atBot ((hξ.isDriver (j :: u)).cadlag w) (hw _) hx
    · have hzero : (cellProcess α (negJumpSize (cellWithEve α e (ξ w) (ζ w) u) j)
          (ξ w (j :: u)) ⊤) = fun _ => 0 := funext fun _ => by simp [cellProcess, hx]
      rw [hzero]
      exact IsCadlag.const

/-- A system assembled from an almost surely càdlàg Eve path has measurable
coordinates up to a null set. -/
theorem aemeasurable_sysWithEve (h : IsStanding c ωm ωp)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {e : Ω → Path}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (α : ℝ)
    (he : Measurable e) (hc : ∀ᵐ w ∂μ, IsCadlag (e w)) :
    AEMeasurable (fun w => sysWithEve α (e w) (ξ w) (ζ w)) μ := by
  obtain ⟨f, hf, hef⟩ := N28.exists_dloc_version (fun t => (measurable_pi_apply t).comp he) hc
  let g (w : Ω) := cellWithEve α (f w).1 (ξ w) (ζ w)
  have hm : Measurable g :=
    (measurable_rawSystem α).comp (hf.prodMk (N6.measurable_drivingArray hξ))
  rw [aemeasurable_pi_iff]
  intro u
  have hcad : ∀ᵐ w ∂μ, IsCadlag (g w u) :=
    (ae_sysWithEve_cadlag h hξ α).mono fun w hw => hw (f w).1 (f w).2 u
  obtain ⟨d, hd, hed⟩ := N28.exists_dloc_version
    (fun t => (measurable_pi_apply t).comp ((measurable_pi_apply u).comp hm)) hcad
  refine ⟨fun w => (⟨(d w).1, (d w).2⟩ : CPath), ?_, ?_⟩
  · exact Measurable.subtype_mk ((measurable_pi_iff.mpr DLoc.measurable_eval).comp hd)
  · filter_upwards [hef, hed] with w hw hdw
    change toCPath (cellWithEve α (e w) (ξ w) (ζ w) u) = _
    change (f w).1 = e w at hw
    change (d w).1 = cellWithEve α (f w).1 (ξ w) (ζ w) u at hdw
    rw [← hw, ← hdw]
    simp [toCPath, (d w).2]
    rfl

end GrowthFragmentationArea.N17
