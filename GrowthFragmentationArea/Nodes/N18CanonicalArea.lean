/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N6SizeBias
public import GrowthFragmentationArea.Nodes.N15Scaling
public import GrowthFragmentationArea.Nodes.N17Canonical
public import GrowthFragmentationArea.Nodes.N18.CanonicalTail
public import GrowthFragmentationArea.Nodes.N18.Disintegration
public import GrowthFragmentationArea.Nodes.N18.PositiveArea
public import GrowthFragmentationArea.Statements.Section4

/-!
# Node N18: Lemma 4.6 and Proposition 4.7 (the area under the canonical measure)

`lemma4_6_of` assumes the frozen statement `Lemma3_1` (its tail clause), and `proposition4_7_of`
assumes `Lemma4_6`; `Results.lean` discharges them.

* Lemma 4.6 (`L1`). At a deterministic time, retain the contributions of daughters born
  strictly after the splice. The restart law and independent daughter areas identify the tail
  of this sum. As the splice times decrease to zero, the daughter sums increase to the full area,
  and the tail clause of Lemma 3.1 gives the limit.
* Proposition 4.7 (`P2`). Scaling the entrance law and the splice gives self-similarity of the
  canonical measure. The area and the system rescaled to area one then have a product law,
  which yields the disintegration.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

theorem lemma4_6_of (h31 : Lemma3_1) : Lemma4_6 := by
  intro c cm cp ωm ωp α h hm hp hα Ω _ μ ξ ζ hξ C hC N hN r hr
  obtain ⟨A, mA, ν, Z, hZ⟩ :=
    existsEntranceLaw_proof c cp ωp α h.isAdmissible hα h.spineNonLattice hp
  obtain ⟨B, mB, ρ, η, l, hη⟩ := exists_driver cm
  let _ := mA
  let _ := mB
  exact N18.canonical_tail h31 h hm hp hα hN hZ hη hξ hC hr

theorem proposition4_7_of (h46 : Lemma4_6) : Proposition4_7 := by
  intro c cm cp ωm ωp α h hm hp hα Ω _ μ ξ ζ hξ C hC N hN
  let δ := ωp - ωm
  let D := C * (ωp / (ωp - ωm))
  have hδ : 0 < δ := sub_pos.mpr h.lt
  obtain ⟨C', hC'pos, hC'⟩ := h.exists_isTailConstant (α := α) hξ
  have hCpos : 0 < C := isTailConstant_unique hC hC' ▸ hC'pos
  have hD : 0 < D := mul_pos hCpos (div_pos (h.pos.trans h.lt) hδ)
  have htail := h46 c cm cp ωm ωp α h hm hp hα Ω μ ξ ζ hξ C hC N hN
  have hzero := N18.canonical_area_zero h hm hp hα hN
  have htop := N18.measure_area_top_eq_zero (div_pos hδ h.pos) htail
  have hreal (r : ℝ) (hr : 0 < r) := (N18.tail_sysArea hr htop).trans (htail r hr)
  have hone : N {X | 1 < sysArea ωm X} = ENNReal.ofReal D := by simpa [D] using hreal 1 one_pos
  have hp0 : ∀ᵐ X ∂N, sysAreaE ωm X ≠ 0 := by simpa [ae_iff] using hzero
  have hpTop : ∀ᵐ X ∂N, sysAreaE ωm X ≠ ⊤ := by simpa [ae_iff] using htop
  have hpos : ∀ᵐ X ∂N, 0 < sysArea ωm X := by
    filter_upwards [hp0, hpTop] with X hX0 hXTop
    exact ENNReal.toReal_pos hX0 hXTop
  have hscale (b : ℝ) (hb : 0 < b) := N18.canonical_map_scaleSys h hm hp hα hN hb
  obtain ⟨hprob, hmeas⟩ := N18.areaConditioning_properties (α := α) h.pos hD hone
  refine ⟨hzero, htop, hprob, hmeas, fun B hB => ?_⟩
  have hdis := N18.disintegrate h.pos hδ hD hpos hscale hreal B hB
  have hcoef : D * (δ / ωm) = C * (ωp / ωm) := by
    dsimp [D, δ] at *
    field_simp [hδ.ne']
  simpa only [hcoef, N18.areaNormalization] using hdis

end GrowthFragmentationArea
