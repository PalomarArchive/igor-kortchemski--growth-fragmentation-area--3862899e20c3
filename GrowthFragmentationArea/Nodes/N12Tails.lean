/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N12.TailLower
public import GrowthFragmentationArea.Statements.Sections13

/-!
# Node N12: Corollaries 3.6 and 3.7 (density tails of `𝒜_x`), from Theorems 1.1, 1.2 and Lemma 3.5

Conditional proofs: the hypotheses are the frozen statements `Theorem1_1`, `Theorem1_2` and
`Lemma3_5` (proved in other nodes); `Results.lean` discharges them.

Route (source, Section 3.5, proofs of Corollaries 3.6 and 3.7).
* 3.6: induction on the number of positive terms. With one term `x₁`, `x₁^{ω₋} 𝒜₁` has density
  `x₁^{-ω₋} a(r x₁^{-ω₋})` and Theorem 1.2(i) gives the claim. For `m + 1` terms, `𝒜_x` has the
  law of `x₁^{ω₋}𝒜₁ + 𝒜_{x'}` (independent), and the heavy-tail convolution estimate for densities
  (Luxemburg, Theorem 2.2: if `f(r) ∼ A r^{-1-κ}`, `g(r) ∼ B r^{-1-κ}`, both bounded probability
  densities on `(0, ∞)`, then `(f * g)(r) ∼ (A + B) r^{-1-κ}`) closes the induction.
* 3.7: for `ε > 0` and `r > 2 r₀`, the events
  `Ω_j = {𝒜_x ∈ [r, r + ε), 𝒜_{x(j)} ≤ r₀}`, with `𝒜_{x(j)} = 𝒜_x - x_j^{ω₋} 𝒜_j`, are pairwise
  disjoint; bound `P(𝒜_x ∈ [r, r+ε))` below by `∑_{j ≤ J} P(Ω_j)`, use independence of `𝒜_j` and
  `𝒜_{x(j)}`, Theorem 1.2(i) for the density of `𝒜_j`, then let `ε → 0` (the density is
  continuous, Lemma 3.5), `r → ∞`, `r₀ → ∞`, `J → ∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

theorem corollary3_6_of (h11 : Theorem1_1) (h12 : Theorem1_2) (h35 : Lemma3_5) :
    Corollary3_6 := by
  exact (fun _ : Theorem1_1 => N12.corollary3_6_aux h12 h35) h11

theorem corollary3_7_of (h11 : Theorem1_1) (h12 : Theorem1_2) (h35 : Lemma3_5) :
    Corollary3_7 := by
  exact (fun _ : Theorem1_1 => N12.corollary3_7_aux h12 h35) h11

end GrowthFragmentationArea
