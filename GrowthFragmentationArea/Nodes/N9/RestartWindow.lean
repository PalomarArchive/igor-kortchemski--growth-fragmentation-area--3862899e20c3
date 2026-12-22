/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N9.RankBounds
public import GrowthFragmentationArea.Nodes.N9.PassageLimit
public import GrowthFragmentationArea.Nodes.N7.CutLaw

/-! # Transport of a ranked window under a restart -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N9

open GrowthFragmentationMartingales GrowthFragmentationArea.N7
open GrowthFragmentationMartingales.N17 (upperPassage le_level_before_upperPassage)
open BGW.Skorokhod (DLoc)

private theorem exp_shift_eq (f : DLoc) (t s : ℝ≥0) :
    expPath f.1 (t + s) = Real.exp (f.1 t) * expPath (DLoc.shift t f).1 s := by
  change Real.exp (f.1 (t + s)) = Real.exp (f.1 t) * Real.exp (f.1 (t + s) - f.1 t)
  rw [← Real.exp_add]
  congr 1
  ring

private theorem negJump_exp_shift (f : DLoc) (t : ℝ≥0) {s : ℝ≥0} (hs : 0 < s) :
    negJump (expPath f.1) (t + s) =
      Real.exp (f.1 t) * negJump (expPath (DLoc.shift t f).1) s := by
  let c := Real.exp (f.1 t)
  let g := expPath (DLoc.shift t f).1
  have hc : 0 < c := Real.exp_pos _
  have hf : IsCadlag (expPath f.1) := f.2.continuous_comp Real.continuous_exp
  have hg : IsCadlag g := (DLoc.shift t f).2.continuous_comp Real.continuous_exp
  have hcg : IsCadlag (fun u => c * g u) :=
    hg.continuous_comp (continuous_const.mul continuous_id)
  have hl := BGW.StableTrees.leftLim_add_time_of_eq hf hcg (a := t) hs (c := 0)
    (fun u => (exp_shift_eq f t u).trans (zero_add _).symm)
  have hleft : Function.leftLim (fun u => c * g u) s = c * Function.leftLim g s := by
    let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
    exact leftLim_eq_of_tendsto ((hg.tendsto_nhdsLT_leftLim s).const_mul c)
  change negJump (expPath f.1) (t + s) = c * negJump g s
  rw [negJump, negJump, exp_shift_eq, hl, zero_add, hleft]
  change (if 0 < c * g s ∧ c * g s < c * Function.leftLim g s then _ else _) = _
  simp only [mul_pos_iff_of_pos_left hc, mul_lt_mul_iff_right₀ hc]
  split_ifs <;> ring

private theorem rankedIn_shift (f : DLoc) (t : ℝ≥0) (j : ℕ) {s : ℝ≥0} (hs : 0 < s) :
    IsRankedIn (windowJump (expPath f.1) (Ioi (t : ℝ≥0∞))) j (t + s) ↔
      IsRankedNegJump (expPath (DLoc.shift t f).1) j s := by
  let g := expPath (DLoc.shift t f).1
  let c := Real.exp (f.1 t)
  let w := windowJump (expPath f.1) (Ioi (t : ℝ≥0∞))
  have hc : 0 < c := Real.exp_pos _
  have hv (r : ℝ≥0) (hr : 0 < r) : w (t + r) = c * negJump g r := by
    have hmem : ((t + r : ℝ≥0) : ℝ≥0∞) ∈ Ioi (t : ℝ≥0∞) :=
      ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ hr)
    change windowJump (expPath f.1) (Ioi (t : ℝ≥0∞)) (t + r) = _
    rw [windowJump_eq_of_mem _ hmem, negJump_exp_shift f t hr]
  have hw (r : ℝ≥0) (hr : r ≤ t) : w r = 0 := by
    apply windowJump_eq_zero_of_not_mem
    simpa using hr
  have hpos : 0 < w (t + s) ↔ 0 < negJump g s := by rw [hv s hs, mul_pos_iff_of_pos_left hc]
  refine and_congr_right (fun hp => ?_) |>.trans (and_congr_left fun _ => hpos)
  change ({r | w (t+s) < w r ∨ (w r = w (t+s) ∧ t+s < r)} : Set ℝ≥0).encard = j ↔ _
  have hgs : 0 < negJump g s := hpos.mp hp
  let A : Set ℝ≥0 := {r | negJump g s < negJump g r ∨ (negJump g r = negJump g s ∧ s < r)}
  let B : Set ℝ≥0 := {r | w (t+s) < w r ∨ (w r = w (t+s) ∧ t+s < r)}
  have himg : (t + ·) '' A = B := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu₀ : 0 < u := by
        by_contra! h
        rw [le_antisymm h bot_le] at hu
        simp [A, N6.negJump_zero, not_lt_of_ge hgs.le] at hu
      simpa only [B, A, mem_ofPred_eq, hv _ hs, hv _ hu₀, mul_lt_mul_iff_right₀ hc,
        mul_right_inj' hc.ne', add_lt_add_iff_left] using hu
    · intro hr
      have htr : t < r := by
        by_contra! h
        change 0 < w (t + s) at hp
        simp [B, hw _ h, not_lt_of_ge hp.le, hp.ne] at hr
      let u := r - t
      have hu₀ : 0 < u := tsub_pos_of_lt htr
      have hu : t + u = r := add_tsub_cancel_of_le htr.le
      refine ⟨u, ?_, hu⟩
      rw [← hu] at hr
      simpa only [B, A, mem_ofPred_eq, hv _ hs, hv _ hu₀, mul_lt_mul_iff_right₀ hc,
        mul_right_inj' hc.ne', add_lt_add_iff_left] using hr
  change B.encard = j ↔ A.encard = j
  have hi : Function.Injective (t + ·) := fun _ _ h => add_left_cancel h
  rw [← himg, Function.Injective.encard_image hi]

theorem rankedVal_window_restart (f : DLoc) (t : ℝ≥0) (j : ℕ) :
    rankedVal (windowJump (expPath f.1) (Ioi (t : ℝ≥0∞))) j =
      Real.exp (f.1 t) * negJumpSize (expPath (DLoc.shift t f).1) j := by
  classical
  by_cases h : ∃ s, IsRankedNegJump (expPath (DLoc.shift t f).1) j s
  · obtain ⟨s, hs⟩ := h
    have hs₀ : 0 < s := by
      by_contra! he
      simpa [le_antisymm he bot_le, N6.negJump_zero] using hs.1
    rw [rankedVal_eq_of_rankedIn ((rankedIn_shift f t j hs₀).mpr hs),
      N6.negJumpSize_of_rank hs]
    have hmem : ((t + s : ℝ≥0) : ℝ≥0∞) ∈ Ioi (t : ℝ≥0∞) :=
      ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ hs₀)
    rw [windowJump_eq_of_mem _ hmem, negJump_exp_shift f t hs₀]
  · have h' : ¬ ∃ s, IsRankedIn (windowJump (expPath f.1) (Ioi (t : ℝ≥0∞))) j s := by
      rintro ⟨r, hr⟩
      have htr : t < r := by
        by_contra! he
        have hzero := windowJump_eq_zero_of_not_mem (expPath f.1)
          (W := Ioi (t : ℝ≥0∞)) (s := r) (by simpa using he)
        exact hr.1.ne' hzero
      have hr' : t + (r - t) = r := add_tsub_cancel_of_le htr.le
      apply h
      refine ⟨r - t, (rankedIn_shift f t j (tsub_pos_of_lt htr)).mp ?_⟩
      rwa [hr']
    rw [rankedVal, dite_eq_right h', N20.negJumpSize_eq_zero_of_unranked h, mul_zero]

theorem markedSum_window_restart (f : DLoc) (t : ℝ≥0) {q : ℝ} (hq : 0 < q) (Z : Marks) :
    markedSum (expPath f.1) q Z (Ioi (t : ℝ≥0∞)) =
      ENNReal.ofReal (Real.exp (f.1 t * q)) * driverMarked q (DLoc.shift t f, Z) := by
  rw [markedSum_eq_weightedMarks _ hq, driverMarked, weightedMarks, weightedMarks,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  rw [rankedVal_window_restart, Real.mul_rpow (Real.exp_pos _).le (N6.negJumpSize_nonneg _ _),
    ← Real.exp_mul, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  rfl

end GrowthFragmentationArea.N9
