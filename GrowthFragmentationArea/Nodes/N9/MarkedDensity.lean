/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N6SizeBias
public import GrowthFragmentationArea.Nodes.N5bDecay

/-! # The density of the total marked sum -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N9

open GrowthFragmentationMartingales

theorem map_totalMarked_eq_biased {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {c cm : Characteristics} {q p α : ℝ} {μ : Measure Ω} {ν : Measure X}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {η : X → Path} {ζm : X → ℝ≥0∞} {Z : X → ℕ → ℝ}
    (h : IsStanding c q p) (hcm : cm.IsShiftOf c q) (hξ : IsCellDriving c ξ ζ μ)
    (hZ : IsAreaMarked cm μ (fun w => area α 1 q (ξ w) (ζ w)) η ζm Z ν) :
    ν.map (fun w => (markedSum (expPath (η w)) q (Z w) univ).toReal) =
      volume.withDensity (fun r => ENNReal.ofReal (r * areaDensity α q μ ξ ζ r)) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have he : (fun w => area α 1 q (ξ w) (ζ w)) =ᵐ[μ]
      fun w => area 0 1 q (ξ w) (ζ w) :=
    (C67.ae_genLimit_index_eq hξ α 0 1 q).mono fun _ hw => congrArg ENNReal.toReal hw
  have hd : areaDensity α q μ ξ ζ = areaDensity 0 q μ ξ ζ :=
    congrArg distDensity (Measure.map_congr he)
  have hzlaw :
      (Measure.infinitePi fun _ : ℕ => μ).map (fun w j => area α 1 q (ξ (w j)) (ζ (w j))) =
      (Measure.infinitePi fun _ : ℕ => μ).map (fun w j => area 0 1 q (ξ (w j)) (ζ (w j))) := by
    have hh := fun j : ℕ => Measure.infinitePi_map_eval (fun _ : ℕ => μ) j
    have hp (j : ℕ) : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => μ).map (fun w => w j),
        area α 1 q (ξ w) (ζ w) = area 0 1 q (ξ w) (ζ w) := by
      rwa [hh]
    exact Measure.map_congr ((ae_all_iff.mpr fun j =>
      ae_of_ae_map (measurable_pi_apply j).aemeasurable (hp j)).mono fun _ fp => funext fp)
  have hZ0 : IsAreaMarked cm μ (fun w => area 0 1 q (ξ w) (ζ w)) η ζm Z ν :=
    { hZ with law_marks := hZ.law_marks.trans hzlaw }
  simpa only [hd] using N6.map_markedSum_eq_biased_zero theorem1_1_proof h hcm hξ hZ0

end GrowthFragmentationArea.N9
