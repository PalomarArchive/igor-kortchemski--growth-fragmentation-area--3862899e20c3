/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N1Bridges
public import GrowthFragmentationArea.Nodes.N4Passage
public import GrowthFragmentationArea.Nodes.N17.EveMarginal
public import GrowthFragmentationArea.Nodes.N17.Uniqueness
public import GrowthFragmentationArea.Nodes.N17.Existence
public import GrowthFragmentationArea.Statements.Section4

/-!
# Node N17: the canonical measure `𝒩⁻₀` (existence, uniqueness, Eve marginal)

Route (paper, Section 4.3). The entrance law `Q⁺₀` exists (dependency `ExistsEntranceLaw`, with the non-lattice condition
from `N28.spineNonLattice_of_levy_Ioi_eq_zero` and the bridges of N1). Define `N` on survival
events `{ζ_∅ > t}` by the splice: under `Q⁺₀ ⊗ (η⁻, ζη) ⊗ (ξ, ζ)` (independent), Eve follows `Z`
up to `t` then `cellProcess α (Z t) η⁻`, weighted by `Z(t)^{-ω_Δ}`; consistency between times
`t < t'` is the Markov property at `t` and the change of measure `x^{-ω_Δ} Q⁻_x(X(t)^{ω_Δ} 𝟙_B, ζ > t) = Q⁺_x(B)`
(N4 and the dependency's stopping and Esscher tools). Take `N` as the supremum of the increasing
family of restrictions (or `Measure.sum` over the layers `{1/(k+1) < ζ_∅ ≤ 1/k}`), σ-finite by
localising to `X(t) ≥ 1/n`. Uniqueness: the survival restrictions determine `N` since
`N {ζ_∅ = 0} = 0` (`Measure.restrict_iUnion_congr`). The Eve marginal: test the splice with
`G = 𝟙_{(𝒳 ∅) ∈ B}` and `concatAt` agreeing with `Z` on `[0, t)` (`B` is `𝓕_t`-measurable),
with `cellProcess α (Z t) …` at `0` equal to `Z t` almost surely.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

theorem existsCanonicalMeasure_proof : ExistsCanonicalMeasure := by
  intro c cm cp ωm ωp α h hm hp hα
  exact ⟨N17.exists_isCanonicalMeasure h hm hp hα,
    fun _ _ hN hN' => N17.isCanonicalMeasure_unique h hm hp hα hN hN'⟩

theorem canonicalEveMarginal_proof : CanonicalEveMarginal := by
  intro c cm cp ωm ωp α h hcm hcp hα N hN Ω _ μ Z hZ t ht B hB
  exact GrowthFragmentationArea.N17.canonicalEveMarginal_of_isCanonicalMeasure
    h hcm hcp hα hN hZ ht hB

end GrowthFragmentationArea
