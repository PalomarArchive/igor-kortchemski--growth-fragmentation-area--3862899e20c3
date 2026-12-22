/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N2Area
public import GrowthFragmentationArea.Nodes.N11.Main
public import GrowthFragmentationArea.Nodes.N5aFourier
public import GrowthFragmentationArea.Nodes.N5bDecay
public import GrowthFragmentationArea.Statements.Sections13

/-!
# Node N11: Lemma 3.5 (densities of series of independent intrinsic areas)

Route (source, Section 3.5, proof of Lemma 3.5). The characteristic function of `𝒜_x` is
`φ(x, θ) = ∏_j φ(x_j^{ω₋} θ)`, with `φ` that of `𝒜` under `𝒫₁`; for a `j` with `x_j > 0`,
`|φ(x, θ)| ≤ |φ(x_j^{ω₋} θ)| = O(|θ|^{-b})` for every `b` (N5b, `IsStanding.charFun_areaLaw_decay`).
Fourier inversion (N5a, `smoothDensity_of_charFun_decay`) gives the density, continuous, `0` on
`(-∞, 0]`, vanishing at `0⁺` and `∞` (the law is carried by `(0, ∞)`). For the continuity in `x`:
if `x(n) → x` in `ℓ^{ω₋}`, then `𝒜_{x(n)} → 𝒜_x` in `L¹`, so `φ(x(n), ·) → φ(x, ·)` pointwise, with
the domination `|φ(x(n), θ)| ≤ |φ(x_j(n)^{ω₋} θ)|` for `x_j(n) > x_j / 2`; dominated convergence gives
`L¹(dθ)` convergence and Fourier inversion the uniform convergence of densities. The statement's
`ε–δ` form is the uniform version of this sequential continuity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

theorem lemma3_5_proof : Lemma3_5 := by
  exact N11.lemma3_5_main

end GrowthFragmentationArea
