/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N1Bridges
public import GrowthFragmentationArea.Nodes.N4Passage
public import GrowthFragmentationArea.Nodes.N6SizeBias
public import GrowthFragmentationArea.Nodes.N7.Assembly
public import GrowthFragmentationArea.Statements.Sections13

/-!
# Node N7: Lemma 3.2 (decomposition of `𝒜⁻` at the first passage above `x`)

Route (paper, Section 3.3, Lemma 3.2 and the facts before it). Split the marked sum `𝒜⁻ = ∑_t |Δ e^{η⁻}(t)|^{ω₋} 𝒜_t` at `t⁻(x)`:
* jumps before `t⁻(x)`: on `{t⁻(x) < ∞}` the pre-passage path of `η⁻` has, after weighting by
  `P(t⁻(x) < ∞)`, the law of the pre-passage path of `η⁺` (N4, `map_prePassage_upper`, and
  `measure_passageAbove_lt_top`); this gives `𝒜⁺(x)`, a marked sum over the window `[0, t⁺(x))`;
* passage is continuous (no positive jumps; N4 `ae_eq_at_passageAbove_lower`), so
  `η⁻(t⁻(x)) = x`, and the jumps after `t⁻(x)` are those of `e^{x} e^{η̃}` with `η̃` the restarted
  process, independent of the past with the law of `η⁻` (strong Markov, N4
  `map_prePassage_restart`); their contribution is `e^{x ω₋} 𝒜⁻'` with `𝒜⁻'` an independent copy;
* the marks `Z` are i.i.d. and independent of the drivers (`IsAreaMarked`), so they split between
  the two windows into independent i.i.d. families (any enumeration: the law of a marked sum with
  i.i.d. marks does not depend on the ranking, as in `Nodes/N6/Reindex.lean` and
  `Nodes/N6/MarkedLaw.lean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

theorem lemma3_2_proof : Lemma3_2 := by
  exact N7.firstPassageLaw

end GrowthFragmentationArea
