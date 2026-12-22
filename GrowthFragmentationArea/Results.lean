/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Statements.Sections13
public import GrowthFragmentationArea.Statements.Section4
public import GrowthFragmentationArea.Proofs

/-!
# The results

The 18 compared theorems: the 16 numbered results of the paper (Theorems 1.1 and 1.2, Lemmas
3.1–3.5, Corollaries 3.6 and 3.7, Theorem 4.1, Corollary 4.2, Lemma 4.3, Corollaries 4.4 and
4.5, Lemma 4.6, Proposition 4.7) and the two companion statements on the canonical measure.
Each `sorry` is a frozen hole, to be replaced by a proof.
-/

@[expose] public section

namespace GrowthFragmentationArea

/-- `Theorem1_1`, the hole for its proof. -/
theorem theorem1_1 : Theorem1_1 := by
  exact theorem1_1_proof

/-- `Theorem1_2`, the hole for its proof. -/
theorem theorem1_2 : Theorem1_2 := by
  exact theorem1_2_of (lemma3_3_of lemma3_2_proof)
    (lemma3_4_of lemma3_2_proof (lemma3_3_of lemma3_2_proof))

/-- `Lemma3_1`, the hole for its proof. -/
theorem lemma3_1 : Lemma3_1 := by
  exact lemma3_1_of theorem1_1 theorem1_2

/-- `Lemma3_2`, the hole for its proof. -/
theorem lemma3_2 : Lemma3_2 := by
  exact lemma3_2_proof

/-- `Lemma3_3`, the hole for its proof. -/
theorem lemma3_3 : Lemma3_3 := by
  exact lemma3_3_of lemma3_2

/-- `Lemma3_4`, the hole for its proof. -/
theorem lemma3_4 : Lemma3_4 := by
  exact lemma3_4_of lemma3_2 lemma3_3

/-- `Lemma3_5`, the hole for its proof. -/
theorem lemma3_5 : Lemma3_5 := by
  exact lemma3_5_proof

/-- `Corollary3_6`, the hole for its proof. -/
theorem corollary3_6 : Corollary3_6 := by
  exact corollary3_6_of theorem1_1 theorem1_2 lemma3_5

/-- `Corollary3_7`, the hole for its proof. -/
theorem corollary3_7 : Corollary3_7 := by
  exact corollary3_7_of theorem1_1 theorem1_2 lemma3_5

/-- `Theorem4_1`, the hole for its proof. -/
theorem theorem4_1 : Theorem4_1 := by
  exact theorem4_1_of theorem1_2

/-- `Corollary4_2`, the hole for its proof. -/
theorem corollary4_2 : Corollary4_2 := by
  exact corollary4_2_of theorem4_1

/-- `Lemma4_3`, the hole for its proof. -/
theorem lemma4_3 : Lemma4_3 := by
  exact lemma4_3_proof

/-- `Corollary4_4`, the hole for its proof. -/
theorem corollary4_4 : Corollary4_4 := by
  exact corollary4_4_of corollary4_2

/-- `Corollary4_5`, the hole for its proof. -/
theorem corollary4_5 : Corollary4_5 := by
  exact corollary4_5_of theorem1_2 theorem4_1 corollary4_2 corollary3_7

/-- `ExistsCanonicalMeasure`, the hole for its proof. -/
theorem existsCanonicalMeasure : ExistsCanonicalMeasure := by
  exact existsCanonicalMeasure_proof

/-- `CanonicalEveMarginal`, the hole for its proof. -/
theorem canonicalEveMarginal : CanonicalEveMarginal := by
  exact canonicalEveMarginal_proof

/-- `Lemma4_6`, the hole for its proof. -/
theorem lemma4_6 : Lemma4_6 := by
  exact lemma4_6_of lemma3_1

/-- `Proposition4_7`, the hole for its proof. -/
theorem proposition4_7 : Proposition4_7 := by
  exact proposition4_7_of lemma4_6

end GrowthFragmentationArea
