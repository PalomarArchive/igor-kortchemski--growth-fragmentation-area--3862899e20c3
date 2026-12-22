/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N6.Basic
public import GrowthFragmentationMartingales.Proofs.T68P.AreaRoot

/-!
# Node N6: the law of `𝒜` under the area-tilted law

The area-tilted law on `Ω × ∂𝕌` projects to `μ.withDensity genLimit`, so the law of `𝒜`
under it is the size-biased law `r a(r) dr` by Theorem 1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

namespace N6

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The law of `𝒜` under the area-tilted law is the size-biased law of Theorem 1.1. -/
theorem map_areaTilted_genLimit_eq_biased (h11 : Theorem1_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ)
    {Ar : Ω → Measure (ℕ → ℕ)}
    (hAr : ∀ᵐ w ∂μ, IsAreaMeasure α 1 (ξ w) (ζ w) ωm (Ar w))
    {P : Measure (Ω × (ℕ → ℕ))} (hP : IsAreaTiltedLaw 1 μ ωm Ar P) :
    P.map (fun p => area α 1 ωm (ξ p.1) (ζ p.1)) =
      volume.withDensity (fun r => ENNReal.ofReal (r * areaDensity α ωm μ ξ ζ r)) := by
  have hfst := T68P.map_fst_areaTilted_eq_withDensity_genLimit (α := α) (q := ωm) hAr hP
  have hmapA : P.map (fun p => genLimit α 1 (ξ p.1) (ζ p.1) ωm) =
      (μ.withDensity (fun w => genLimit α 1 (ξ w) (ζ w) ωm)).map
        (fun w => genLimit α 1 (ξ w) (ζ w) ωm) := by
    calc
      P.map (fun p => genLimit α 1 (ξ p.1) (ζ p.1) ωm)
          = (P.map Prod.fst).map (fun w => genLimit α 1 (ξ w) (ζ w) ωm) := by
            rw [Measure.map_map (measurable_genLimit_one (α := α) (ωm := ωm) hξ) measurable_fst]
            rfl
      _ = _ := by rw [hfst]
  have hlt := h.ae_genLimit_lt_top (α := α) hξ
  have hgen : (fun w => genLimit α 1 (ξ w) (ζ w) ωm) =ᵐ[μ]
      fun w => ENNReal.ofReal (area α 1 ωm (ξ w) (ζ w)) :=
    hlt.mono fun w hw => (ENNReal.ofReal_toReal hw.ne).symm
  have hmeas : Measurable fun w => genLimit α 1 (ξ w) (ζ w) ωm :=
    measurable_genLimit_one (α := α) (ωm := ωm) hξ
  have hmapA' : P.map (fun p => (genLimit α 1 (ξ p.1) (ζ p.1) ωm).toReal) =
      (μ.withDensity (fun w => genLimit α 1 (ξ w) (ζ w) ωm)).map
        (fun w => (genLimit α 1 (ξ w) (ζ w) ωm).toReal) := by
    rw [show (fun p : Ω × (ℕ → ℕ) => (genLimit α 1 (ξ p.1) (ζ p.1) ωm).toReal) =
        (fun w => (genLimit α 1 (ξ w) (ζ w) ωm).toReal) ∘ Prod.fst from rfl,
      ← Measure.map_map (g := fun w => (genLimit α 1 (ξ w) (ζ w) ωm).toReal) (f := Prod.fst)
        (ENNReal.measurable_toReal.comp hmeas) measurable_fst, hfst]
  have heq : (μ.withDensity (fun w => genLimit α 1 (ξ w) (ζ w) ωm)).map
        (fun w => (genLimit α 1 (ξ w) (ζ w) ωm).toReal) =
      (μ.withDensity (fun w => ENNReal.ofReal (area α 1 ωm (ξ w) (ζ w)))).map
        (fun w => area α 1 ωm (ξ w) (ζ w)) := by
    rw [withDensity_congr_ae hgen]
    rfl
  rw [show (fun p : Ω × (ℕ → ℕ) => area α 1 ωm (ξ p.1) (ζ p.1)) =
      fun p => (genLimit α 1 (ξ p.1) (ζ p.1) ωm).toReal from rfl]
  rw [hmapA', heq, ← biased_eq_map_withDensity_area h11 h hξ]

end N6

end GrowthFragmentationArea
