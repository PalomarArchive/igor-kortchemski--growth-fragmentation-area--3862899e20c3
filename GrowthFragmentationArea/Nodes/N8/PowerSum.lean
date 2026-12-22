/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Data.Finset.Max

/-! A capped power of a jump sum is bounded by an ordered sum of its increments. -/

@[expose] public section

open scoped ENNReal BigOperators

namespace GrowthFragmentationArea.N8

private theorem add_pow_le_increment (u b : ℝ≥0∞) (n : ℕ) :
    (u + b) ^ (n + 1) ≤ u ^ (n + 1) + (n + 1 : ℝ≥0∞) * b * (u + b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (u + b) ^ (n + 2) = u * (u + b) ^ (n + 1) + b * (u + b) ^ (n + 1) := by
        rw [pow_succ', add_mul]
      _ ≤ u * (u ^ (n + 1) + (n + 1 : ℝ≥0∞) * b * (u + b) ^ n) +
          b * (u + b) ^ (n + 1) := by gcongr
      _ = u ^ (n + 2) + (n + 1 : ℝ≥0∞) * b * (u * (u + b) ^ n) +
          b * (u + b) ^ (n + 1) := by
        rw [show u ^ (n + 2) = u * u ^ (n + 1) from pow_succ' _ _, mul_add]; ac_rfl
      _ ≤ u ^ (n + 2) + (n + 1 : ℝ≥0∞) * b * ((u + b) * (u + b) ^ n) +
          b * (u + b) ^ (n + 1) := by gcongr; exact le_self_add
      _ = _ := by
        rw [← pow_succ' (u + b), Nat.cast_succ]
        simp only [add_mul, one_mul, add_assoc]

/-- A capped power of a sum with increments bounded by one, expressed using
only strictly earlier increments in each term on the right. -/
theorem min_tsum_pow_le_sum_prefix {ι : Type*} [LinearOrder ι]
    (a : ι → ℝ≥0∞) (ha : ∀ i, a i ≤ 1) (L : ℝ≥0∞) (n : ℕ) :
    min (∑' i, a i) L ^ (n + 1) ≤
      ∑' i, (n + 1 : ℝ≥0∞) * a i * (1 + min (∑' j : {j // j < i}, a j.1) L) ^ n := by
  classical
  let F (i : ι) := (n + 1 : ℝ≥0∞) * a i * (1 + min (∑' j : {j // j < i}, a j.1) L) ^ n
  have hstep (s : Finset ι) : min (∑ i ∈ s, a i) L ^ (n + 1) ≤ ∑ i ∈ s, F i := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hs : s.Nonempty
      · let i := s.max' hs
        have hi : i ∈ s := Finset.max'_mem s hs
        let r := s.erase i
        have hr : r ⊂ s := Finset.erase_ssubset hi
        have hj (j : r) : j.1 < i := lt_of_le_of_ne (Finset.le_max' s _ (Finset.mem_of_mem_erase j.2))
          (Finset.ne_of_mem_erase j.2)
        have hpre : (∑ j ∈ r, a j) ≤ ∑' j : {j // j < i}, a j.1 := by
          rw [← Finset.sum_attach]
          exact ENNReal.sum_le_tsum (s := r.attach) (f := fun j : r => a j.1) |>.trans
            (ENNReal.tsum_comp_le_tsum_of_injective
              (f := fun j : r => (⟨j.1, hj j⟩ : {j // j < i}))
              (fun _ _ h => Subtype.ext (congrArg (fun z : {j // j < i} => z.1) h)) (fun j => a j.1))
        have hsadd : (∑ j ∈ s, a j) = (∑ j ∈ r, a j) + a i :=
          (Finset.sum_erase_add s _ hi).symm
        have hm : min ((∑ j ∈ r, a j) + a i) L ≤ min (∑ j ∈ r, a j) L + a i := by
          rcases le_total (∑ j ∈ r, a j) L with h | h
          · rw [min_eq_left h]; exact min_le_left _ _
          · rw [min_eq_right h]; exact (min_le_right _ _).trans le_self_add
        rw [hsadd, ← Finset.sum_erase_add s _ hi]
        refine (pow_le_pow_left' hm _).trans ((add_pow_le_increment _ _ n).trans ?_)
        apply add_le_add (ih r hr)
        dsimp only [F]
        have hab : min (∑ j ∈ r, a j) L + a i ≤
            1 + min (∑' j : {j // j < i}, a j.1) L :=
          (add_le_add (min_le_min_right L hpre) (ha i)).trans_eq (add_comm _ _)
        exact mul_le_mul' le_rfl (pow_le_pow_left' hab n)
      · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  change _ ≤ ∑' i, F i
  rw [ENNReal.tsum_eq_iSup_sum, iSup_inf_eq, ENNReal.iSup_pow]
  exact iSup_le fun s => (hstep s).trans (ENNReal.sum_le_tsum s)

end GrowthFragmentationArea.N8
