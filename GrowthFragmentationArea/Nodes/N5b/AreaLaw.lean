/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N5b.Smoothing
public import GrowthFragmentationArea.Nodes.N3MomB
public import GrowthFragmentationMartingales.Proofs.P22.JumpMoments
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Area law and Eve weights for the vanishing argument

The tail constant provides positive support points of the area law. At the lower cumulant root,
the mean of the sum of all Eve weights is one, and the third positive weight makes the first two
weights have expected sum strictly below one.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N5b

open GrowthFragmentationMartingales

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

lemma exists_two_areaLaw_support_points
    (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧
      x ∈ (areaLaw α ωm μ ξ ζ).support ∧ y ∈ (areaLaw α ωm μ ξ ζ).support := by
  obtain ⟨C, hC, htail⟩ := h.exists_isTailConstant (α := α) hξ
  have hratio := htail.eventually (lt_mem_nhds hC)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hratio
  have hmass (r : ℝ) (hr : R ≤ r) : 0 < areaLaw α ωm μ ξ ζ (Ioi r) := by
    rw [areaLaw, Measure.map_apply (measurable_area hξ) measurableSet_Ioi]
    by_contra! hzero
    have hz : μ {ω | r < area α 1 ωm (ξ ω) (ζ ω)} = 0 := nonpos_iff_eq_zero.mp hzero
    have hp := hR r hr
    simp [hz] at hp
  obtain ⟨x, hx, hxs⟩ := Measure.nonempty_inter_support_of_pos
    (hmass (max R 0) (le_max_left _ _))
  obtain ⟨y, hy, hys⟩ := Measure.nonempty_inter_support_of_pos
    (hmass (max R x) (le_max_left _ _))
  exact ⟨x, y, (le_max_right R 0).trans_lt hx, (le_max_right R x).trans_lt hy, hxs, hys⟩

lemma ae_eveWeight_pos
    (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) (j : ℕ) :
    ∀ᵐ ω ∂μ, 0 < eveWeight α ωm (ξ ω) (ζ ω) j :=
  (h.ae_negJumpSize_pos hξ).mono fun _ hω => Real.rpow_pos_of_pos (hω j) _

/-- The expected sum of the first two Eve weights is strictly below one. -/
lemma integrable_add_eveWeight_lt_one
    (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    let W := fun (ω : Ω) (j : ℕ) => eveWeight α ωm (ξ ω) (ζ ω) j
    Integrable (fun ω => W ω 0 + W ω 1) μ ∧ (∫ ω, W ω 0 + W ω 1 ∂μ) < 1 := by
  intro W
  let S : Ω → ℝ≥0∞ := fun ω => ∑' j, ENNReal.ofReal (W ω j)
  let pair : Ω → ℝ := fun ω => W ω 0 + W ω 1
  have n5bProbability : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hroot : c.IsRoot ωm := ⟨h.pos.le, h.kappa_lower⟩
  have hS : ∀ᵐ ω ∂μ, S ω = N5.driverJumpPowerSum ωm (ξ ω []) (ζ ω []) ⊤ := by
    simpa only [S, W, ENNReal.rpow_one, one_mul, birthWeight_eq_ofReal_eveWeight h.pos] using
      N19.ae_sum_daughter_birthWeight_rpow hξ hroot h.isAdmissible.1 α (r := 1) zero_lt_one
  have hmean : (∫⁻ ω, S ω ∂μ) = 1 :=
    (lintegral_congr_ae hS).trans
      (N5.lintegral_driverJumpPowerSum_top (hξ.isDriver []) hroot h.isAdmissible.1)
  have hW (j : ℕ) : Measurable fun ω => W ω j := measurable_eveWeight hξ h.pos α j
  have hSm : Measurable S := Measurable.tsum fun j => ENNReal.measurable_ofReal.comp (hW j)
  have hpair : AEStronglyMeasurable pair μ := ((hW 0).add (hW 1)).aestronglyMeasurable
  have hW0 (ω : Ω) (j : ℕ) : 0 ≤ W ω j := eveWeight_nonneg α ωm (ξ ω) (ζ ω) j
  have hpair0 : 0 ≤ᵐ[μ] pair := ae_of_all _ fun ω => add_nonneg (hW0 ω 0) (hW0 ω 1)
  have hlt : ∀ᵐ ω ∂μ, ENNReal.ofReal (pair ω) < S ω := by
    filter_upwards [ae_eveWeight_pos (α := α) h hξ 2] with ω h2
    have htail : 0 < ∑' j : ℕ, ENNReal.ofReal (W ω (j + 2)) :=
      (ENNReal.ofReal_pos.mpr h2).trans_le (ENNReal.le_tsum (f := fun j : ℕ => ENNReal.ofReal (W ω (j + 2))) 0)
    change ENNReal.ofReal (W ω 0 + W ω 1) < ∑' j, ENNReal.ofReal (W ω j)
    rw [tsum_nat_eq_add_add, ENNReal.ofReal_add (hW0 ω 0) (hW0 ω 1)]
    simpa only [add_zero] using ENNReal.add_lt_add_left
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) htail
  have hfin : (∫⁻ ω, ENNReal.ofReal (pair ω) ∂μ) ≠ ⊤ := by
    have hle := lintegral_mono_ae (hlt.mono fun _ hw => hw.le)
    rw [hmean] at hle
    exact (hle.trans_lt ENNReal.one_lt_top).ne
  have hlint := lintegral_strict_mono (IsProbabilityMeasure.ne_zero μ) hSm.aemeasurable hfin hlt
  rw [hmean] at hlint
  change Integrable pair μ ∧ (∫ ω, pair ω ∂μ) < 1
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hpair hpair0).mp hfin, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hpair0 hpair, ← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr hlint

end GrowthFragmentationArea.N5b
