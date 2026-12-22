/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Order.Disjointed

public section

open MeasureTheory Set

namespace GrowthFragmentationArea.N17

/-- Glue consistent restrictions along a countable coinitial sequence of times. -/
theorem exists_measure_of_restrict {E T : Type*} [MeasurableSpace E] [LinearOrder T]
    (S : T → Set E) (ν : T → Measure E) (time : ℕ → T)
    (htime : ∀ t, ∃ n, time n ≤ t) (hS : Antitone S)
    (hm : ∀ t u, NullMeasurableSet (S t) (ν u))
    (hν : ∀ t u, t ≤ u → (ν t).restrict (S u) = ν u)
    (hσ : ∀ t, SigmaFinite (ν t)) :
    ∃ N : Measure E, SigmaFinite N ∧ N (⋃ n, S (time n))ᶜ = 0 ∧
      ∀ t, N.restrict (S t) = ν t := by
  let L : ℕ → Set E := disjointed (S ∘ time)
  have hL (n : ℕ) : L n ⊆ S (time n) := disjointed_le (S ∘ time) n
  have hUnion : (⋃ n, L n) = ⋃ n, S (time n) := by
    simp only [← iSup_eq_iUnion, L, iSup_disjointed, Function.comp_apply]
  have hLm (n : ℕ) (u : T) : NullMeasurableSet (L n) (ν u) := by
    change NullMeasurableSet (disjointed (S ∘ time) n) (ν u)
    rw [disjointed_apply, Finset.sup_eq_iSup]
    exact (hm _ _).diff (NullMeasurableSet.iUnion fun i =>
      NullMeasurableSet.iUnion fun _ => hm (time i) u)
  let N := Measure.sum fun n => (ν (time n)).restrict (L n)
  have hN (t : T) : N.restrict (S t) = ν t := by
    dsimp only [N]
    rw [Measure.restrict_sum_of_countable]
    have hterm (n : ℕ) :
        ((ν (time n)).restrict (L n)).restrict (S t) = (ν t).restrict (L n) := by
      rcases le_total (time n) t with h | h
      · rw [Measure.restrict_restrict₀' (hLm n _), inter_comm,
          ← Measure.restrict_restrict₀' (hm _ _), hν _ _ h]
      · rw [Measure.restrict_restrict₀' (hLm n _),
          inter_eq_right.mpr ((hL n).trans (hS h)), ← hν _ _ h,
          Measure.restrict_restrict_of_subset (hL n)]
    simp_rw [hterm]
    rw [← Measure.restrict_iUnion_ae (disjoint_disjointed (S ∘ time)).aedisjoint
      (fun n => hLm n t), hUnion]
    obtain ⟨n, hn⟩ := htime t
    have hsub := (hS hn).trans (subset_iUnion (fun n => S (time n)) n)
    calc
      _ = ((ν t).restrict (S t)).restrict (⋃ n, S (time n)) :=
        congrArg (fun M : Measure E => M.restrict (⋃ n, S (time n))) (hν t t le_rfl).symm
      _ = ν t := by
        rw [Measure.restrict_restrict₀' (hm _ _), inter_eq_right.mpr hsub, hν t t le_rfl]
  have hN0 : N (⋃ n, S (time n))ᶜ = 0 := by
    dsimp only [N]
    rw [Measure.sum_apply_of_countable]
    apply ENNReal.tsum_eq_zero.mpr
    intro n
    rw [Measure.restrict_apply₀' (hLm n _), disjoint_iff_inter_eq_empty.mp ?_, measure_empty]
    exact disjoint_left.mpr fun _ hx hy => hx (mem_iUnion.mpr ⟨n, hL n hy⟩)
  refine ⟨N, ?_, hN0, hN⟩
  let A (p : ℕ × ℕ) : Set E := by
    letI := hσ (time p.1)
    exact S (time p.1) ∩ spanningSets (ν (time p.1)) p.2
  refine Measure.sigmaFinite_of_countable
    ((countable_range A).insert (⋃ n, S (time n))ᶜ) ?_ ?_
  · intro B hB
    rcases hB with rfl | ⟨⟨n, k⟩, rfl⟩
    · exact hN0.trans_lt (by simp)
    · let := hσ (time n)
      have hd := congrArg (fun M : Measure E => M (spanningSets (ν (time n)) k)) (hN (time n))
      rw [Measure.restrict_apply (measurableSet_spanningSets _ _), inter_comm] at hd
      exact hd.trans_lt (measure_spanningSets_lt_top _ _)
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ⋃ n, S (time n)
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      let := hσ (time n)
      obtain ⟨k, hk⟩ : ∃ k, x ∈ spanningSets (ν (time n)) k :=
        mem_iUnion.mp (by rw [iUnion_spanningSets]; exact mem_univ x)
      exact mem_sUnion_of_mem (show x ∈ A (n, k) from ⟨hn, hk⟩)
        (mem_insert_of_mem _ (mem_range_self (n, k)))
    · exact mem_sUnion_of_mem hx (mem_insert _ _)

end GrowthFragmentationArea.N17
