/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N13.Martingale

/-!
# Node N13: Theorem 4.1 (the density martingale `a(ℬ(n), r)`)

`theorem4_1_of` assumes the frozen statement `Theorem1_2` (for `a(r) > 0`, its third clause);
Theorem 1.1 and Lemma 3.5 are used through their proofs `theorem1_1_proof` (N5b) and
`lemma3_5_proof` (N11). `Results.lean` discharges the hypothesis.

The generation decomposition and the product law of the driving variables give the joint law of
the area and each event in the generation filtration. Lemma 3.5 identifies the density of each
weighted sum. Tonelli's theorem then identifies the density of the area law restricted by an event
of the filtration as the set integral of the weighted density.

Fourier estimates bound the weighted density by a constant times a negative power of one
positive birth mass. The largest-jump moment estimate `E:mom-b` gives integrability along the
line obtained by taking the largest daughter at each generation. Dominated convergence makes
the set integrals continuous in the area variable. Uniqueness of densities then gives the
set-integral identities at every positive area, which characterize the conditional expectation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

theorem theorem4_1_of (h12 : Theorem1_2) : Theorem4_1 := by
  exact N13.theorem4_1_density h12

end GrowthFragmentationArea
