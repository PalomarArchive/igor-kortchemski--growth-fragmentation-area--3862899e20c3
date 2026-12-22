/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.DefsSystems
public import GrowthFragmentationMartingales.Proofs.L23.Scaling
public import GrowthFragmentationMartingales.Proofs.S42.SystemScaling
public import GrowthFragmentationMartingales.Proofs.C67.Index

/-!
# Node N6: the cell system with a given Eve path

`cellWithEve_daughter`: the subtree of an Eve daughter `[j]` is an ordinary cell system started
from the size of that daughter.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

namespace N6

/-- Negative jump sizes are nonnegative. -/
theorem negJumpSize_nonneg (f : Path) (j : ℕ) : 0 ≤ negJumpSize f j := by
  unfold negJumpSize negJump
  split_ifs with h1 h2
  · exact sub_nonneg.mpr h2.2.le
  · exact le_rfl
  · exact le_rfl

/-- The subtree of the Eve daughter `[j]` is an ordinary cell system started from the size of
that daughter. -/
theorem cellWithEve_daughter (α : ℝ) (e : Path) (y : Ulam → Path) (ζ : Ulam → ℝ≥0∞) (j : ℕ)
    (v : Ulam) :
    cellWithEve α e y ζ (v ++ [j]) =
      cell α (negJumpSize e j) (fun w => y (w ++ [j])) (fun w => ζ (w ++ [j])) v := by
  induction v with
  | nil => rfl
  | cons k v ih =>
    obtain ⟨i, u, hiu⟩ : ∃ i u, v ++ [j] = i :: u := List.exists_cons_of_ne_nil (by simp)
    rw [List.cons_append, hiu, cellWithEve, ← hiu, ih, cell]
    rfl

/-- Splitting a `q`-power birth weight of a product of two nonnegative masses. -/
theorem birthWeight_mul_mass {q x z : ℝ} (hx : 0 ≤ x) :
    (if 0 < x * z then ENNReal.ofReal ((x * z) ^ q) else 0) =
      (if 0 < x then ENNReal.ofReal (x ^ q) else 0) *
        (if 0 < z then ENNReal.ofReal (z ^ q) else 0) := by
  by_cases hx0 : x = 0
  · have hz : x * z = 0 := by rw [hx0]; ring
    simp [hx0]
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    by_cases hz : 0 < z
    · have hxz : 0 < x * z := mul_pos hxpos hz
      simp only [hxpos, hz, hxz, ite_true]
      rw [Real.mul_rpow hxpos.le hz.le, ENNReal.ofReal_mul (Real.rpow_nonneg hxpos.le q)]
    · have hxz : ¬ 0 < x * z := by
        intro h
        exact hz (pos_of_mul_pos_left (by rwa [mul_comm] at h) hxpos.le)
      simp [hxpos, hz, hxz]

/-- The area of the Eve system depends on the ranked birth masses of Eve and the
birth sizes in her daughters' subtrees. -/
theorem sysGenSum_succ_eq_subtrees {α q : ℝ} (hq : 0 < q) (e : Path)
    (y : Ulam → Path) (l : Ulam → ℝ≥0∞)
    (hy : ∀ u, IsCadlag (y u)) (hy0 : ∀ u, y u 0 = 0) (hl : ∀ u, 0 < l u)
    (hc : ∀ u, u ≠ [] → IsCadlag (cellWithEve α e y l u)) (n : ℕ) :
    sysGenSum q (n + 1) (sysWithEve α e y l) =
      ∑' j, ENNReal.ofReal (negJumpSize e j ^ q) *
        N19.genBirthSum (ξ := fun (_ : Unit) u => y (u ++ [j]))
          (ζ := fun _ u => l (u ++ [j])) α 1 q n () := by
  classical
  unfold sysGenSum
  rw [N19.tsum_generation_snoc n (fun u =>
    if 0 < (sysWithEve α e y l u).1 0 then ENNReal.ofReal ((sysWithEve α e y l u).1 0 ^ q) else 0)]
  apply tsum_congr
  intro j
  rw [N19.genBirthSum, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro u
  let z := negJumpSize e j
  let Y : Ulam → Path := fun v => y (v ++ [j])
  let L : Ulam → ℝ≥0∞ := fun v => l (v ++ [j])
  have he : (sysWithEve α e y l (u.1 ++ [j])).1 0 =
      GrowthFragmentationMartingales.N6.initialSize α z Y L u.1 := by
    have hc' := hc (u.1 ++ [j]) (by simp)
    dsimp only [sysWithEve]
    have hpath : (toCPath (cellWithEve α e y l (u.1 ++ [j]))).1 =
        cellWithEve α e y l (u.1 ++ [j]) := by
      unfold toCPath
      erw [dite_eq_left hc']
    rw [hpath, cellWithEve_daughter]
    change cell α z Y L u.1 0 = _
    have hcell : cell α z Y L u.1 =
        cellProcess α (GrowthFragmentationMartingales.N6.initialSize α z Y L u.1)
          (Y u.1) (L u.1) := by
      cases u.1 <;> rfl
    rw [hcell]
    let m := GrowthFragmentationMartingales.N6.initialSize α z Y L u.1
    change cellProcess α m (Y u.1) (L u.1) 0 = m
    have hm : 0 ≤ m := N19.initialSize_nonneg (negJumpSize_nonneg e j) u.1
    rcases hm.eq_or_lt with hm | hm
    · simp [← hm, cellProcess]
    · simpa [Y, hy0] using N5.cellProcess_eventTime
        (α := α) (hy (u.1 ++ [j])) hm (s := 0)
        (by simpa using hl (u.1 ++ [j]))
  rw [he, N19.initialSize_eq_unit_mul (negJumpSize_nonneg e j) (fun v => hy (v ++ [j]))]
  change (if 0 < z * _ then _ else _) = _
  rw [birthWeight_mul_mass (negJumpSize_nonneg e j)]
  congr 1
  change (if 0 < z then ENNReal.ofReal (z ^ q) else 0) = ENNReal.ofReal (z ^ q)
  by_cases hz : 0 < z
  · simp [hz]
  · have hzero : z = 0 := le_antisymm (le_of_not_gt hz) (negJumpSize_nonneg e j)
    simp [hzero, Real.zero_rpow hq.ne']

end N6

end GrowthFragmentationArea
