/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N13Martingale
public import GrowthFragmentationArea.Nodes.N15Scaling
public import GrowthFragmentationArea.Nodes.N14.Disintegration
public import GrowthFragmentationArea.Statements.Section4

/-!
# Node N14: Corollary 4.2 (conditioning on the area: existence, measurability, disintegration)

`corollary4_2_of` assumes the frozen `Theorem4_1`. Route: for each `r > 0` the consistent family `B ↦ a(r)⁻¹ 𝓔₁(a(ℬ(n), r) 𝟙_B)` on `𝒢(n)` (consistency from the martingale property) extends to a probability measure on `CellSys` (Kolmogorov's extension, built from the Ionescu-Tulcea theorem in `Nodes/N14/Kolmogorov.lean`); measurability in `r` from that of `r ↦ a(x, r)`; the disintegration for `𝒢(n)`-measurable `G` by Tonelli and the conditional density, then the monotone class theorem (`MeasurableSpace.induction_on_inter` with the π-system `⋃ₙ 𝒢(n)`). Uniqueness of a projective limit gives the formula for every `K` satisfying `IsAreaConditioning`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

theorem corollary4_2_of (h41 : Theorem4_1) : Corollary4_2 := by
  intro c ωm ωp α h Ω _ μ ξ ζ hξ
  refine ⟨?_, ?_, ?_⟩
  · exact GrowthFragmentationArea.N14.exists_isAreaConditioning (α := α) (ωm := ωm) h41 h hξ
  · intro K hK B hB
    exact GrowthFragmentationArea.N14.measurable_apply_of_isAreaConditioning
      (α := α) (ωm := ωm) h hξ hK B hB
  · intro K hK f G hf hG
    exact GrowthFragmentationArea.N14.disintegration_of_isAreaConditioning
      (α := α) (ωm := ωm) h41 h hξ hK hf hG

end GrowthFragmentationArea
