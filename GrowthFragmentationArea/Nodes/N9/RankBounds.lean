/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N9.Window
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import GrowthFragmentationArea.Nodes.N7.ProductLaws

/-! # Bounds for the ranks of subwindows -/

@[expose] public section

open Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N9

open GrowthFragmentationMartingales

private theorem le_rankedVal_iff {f : ℝ≥0 → ℝ} {m δ : ℝ} (hm : 0 ≤ m)
    (hf : (∑' s, ENNReal.ofReal (f s ^ m)) ≠ ⊤) (hδ : 0 < δ) (j : ℕ) :
    δ ≤ rankedVal f j ↔ (j : ℕ∞) < {s | δ ≤ f s}.encard := by
  classical
  let A : Set ℝ≥0 := {s | δ ≤ f s}
  let B (s : ℝ≥0) : Set ℝ≥0 := {u | f s < f u ∨ (f u = f s ∧ s < u)}
  have hA : A.Finite := by
    refine (ENNReal.finite_const_le_of_tsum_ne_top hf
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ m)).ne').subset ?_
    exact fun s hs => ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hδ.le hs hm)
  have hsub {s} (hs : s ∈ A) : B s ⊆ A :=
    fun u hu => (show δ ≤ f s from hs).trans (hu.elim le_of_lt fun h => h.1.ge)
  have hstrict {s} (hs : s ∈ A) : B s ⊂ A :=
    ssubset_iff_exists.mpr ⟨hsub hs, s, hs, by simp [B]⟩
  have hex (s : A) : ∃ k, IsRankedIn f k s :=
    exists_isRankedIn_of_tsum_ne_top hm hf (hδ.trans_le s.2)
  let rank (s : A) : ℕ := (hex s).choose
  have hspec (s : A) : IsRankedIn f (rank s) s := (hex s).choose_spec
  have hlt (s : A) : (rank s : ℕ∞) < A.encard :=
    (hspec s).2 ▸ (hA.subset (hsub s.2)).encard_lt_encard (hstrict s.2)
  let e (s : A) : Fin A.ncard :=
    ⟨rank s, by exact_mod_cast (hA.cast_ncard_eq.symm ▸ hlt s :
      (rank s : ℕ∞) < (A.ncard : ℕ∞))⟩
  have hinj : Function.Injective e := by
    intro s t h
    have hr : rank s = rank t := congrArg Fin.val h
    exact Subtype.ext (isRankedIn_unique (hspec s) (hr ▸ hspec t))
  let : Fintype A := hA.fintype
  have hsurj : Function.Surjective e := by
    apply Function.Bijective.surjective
    apply (Fintype.bijective_iff_injective_and_card e).mpr
    exact ⟨hinj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]⟩
  constructor
  · intro hj
    obtain ⟨s, hs⟩ := (rankedVal_pos_iff j).mp (hδ.trans_le hj)
    rw [rankedVal_eq_of_rankedIn hs] at hj
    exact hs.2 ▸ (hA.subset (hsub hj)).encard_lt_encard (hstrict hj)
  · intro hj
    have hj' : j < A.ncard := by
      rw [← hA.cast_ncard_eq] at hj
      exact_mod_cast hj
    obtain ⟨s, hs⟩ := hsurj ⟨j, hj'⟩
    have hr : rank s = j := congrArg Fin.val hs
    rw [rankedVal_eq_of_rankedIn (hr ▸ hspec s)]
    exact s.2

theorem rankedVal_mono {f g : ℝ≥0 → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hg₀ : ∀ s, 0 ≤ g s) (hfg : f ≤ g)
    (hf : (∑' s, ENNReal.ofReal (f s ^ m)) ≠ ⊤)
    (hg : (∑' s, ENNReal.ofReal (g s ^ m)) ≠ ⊤) (j : ℕ) :
    rankedVal f j ≤ rankedVal g j := by
  by_contra! h
  have ht := (le_rankedVal_iff hm hf ((rankedVal_nonneg hg₀ j).trans_lt h) j).mp le_rfl
  exact h.not_ge ((le_rankedVal_iff hm hg ((rankedVal_nonneg hg₀ j).trans_lt h) j).mpr
    (ht.trans_le (encard_le_encard fun s hs => (show rankedVal f j ≤ f s from hs).trans (hfg s))))

end GrowthFragmentationArea.N9

namespace GrowthFragmentationArea.N9

open MeasureTheory GrowthFragmentationMartingales GrowthFragmentationArea.N7

theorem windowJump_nonneg (f : Path) (W : Set ℝ≥0∞) (s : ℝ≥0) :
    0 ≤ windowJump f W s := by
  unfold windowJump
  split_ifs
  · exact negJump_nonneg _ _
  · exact le_rfl

theorem windowJump_le (f : Path) (W : Set ℝ≥0∞) (s : ℝ≥0) :
    windowJump f W s ≤ negJump f s := by
  unfold windowJump
  split_ifs
  · exact le_rfl
  · exact negJump_nonneg _ _

theorem tsum_windowJump_ne_top {f : Path} {m : ℝ} (hm : 0 < m)
    (hf : jumpPowerSum f m ⊤ ≠ ⊤) (W : Set ℝ≥0∞) :
    (∑' s, ENNReal.ofReal (windowJump f W s ^ m)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top hf ?_
  rw [← tsum_negJump_eq_jumpPowerSum f hm]
  exact ENNReal.tsum_le_tsum fun s => ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (windowJump_nonneg f W s) (windowJump_le f W s) hm.le)

theorem markedSum_eq_weightedMarks (f : Path) {m : ℝ} (hm : 0 < m) (Z : Marks)
    (W : Set ℝ≥0∞) :
    markedSum f m Z W =
      weightedMarks (fun j => ENNReal.ofReal (rankedVal (windowJump f W) j ^ m)) Z := by
  classical
  unfold markedSum weightedMarks rankedVal
  apply tsum_congr
  intro j
  by_cases h : ∃ t, IsRankedIn (windowJump f W) j t
  · simp only [dite_eq_left h]
  · simp only [dite_eq_right h, Real.zero_rpow hm.ne', ENNReal.ofReal_zero, zero_mul]

theorem markedSum_le_univ {f : Path} {m : ℝ} (hm : 0 < m)
    (hf : jumpPowerSum f m ⊤ ≠ ⊤) (Z : Marks) (W : Set ℝ≥0∞) :
    markedSum f m Z W ≤ markedSum f m Z univ := by
  rw [markedSum_eq_weightedMarks f hm Z W, markedSum_eq_weightedMarks f hm Z univ]
  unfold weightedMarks
  apply ENNReal.tsum_le_tsum
  intro j
  have he : windowJump f univ = negJump f := by funext s; simp [windowJump]
  rw [he]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (rankedVal_nonneg (windowJump_nonneg f W) j) ?_ hm.le)) _
  apply rankedVal_mono hm.le (negJump_nonneg f) (windowJump_le f W) (tsum_windowJump_ne_top hm hf W)
  rwa [tsum_negJump_eq_jumpPowerSum f hm]

theorem tendsto_markedSum_window {f : Path} {m : ℝ} (hm : 0 < m)
    (hf : jumpPowerSum f m ⊤ ≠ ⊤) {Z : Marks} (hZ : markedSum f m Z univ ≠ ⊤)
    {t : ℕ → ℝ≥0} {v : ℝ≥0} (ht : Tendsto t atTop (𝓝 v)) (htv : ∀ n, t n < v) :
    Tendsto (fun n => markedSum f m Z (Ioi (t n : ℝ≥0∞))) atTop
      (𝓝 (markedSum f m Z (Ici (v : ℝ≥0∞)))) := by
  let G (W : Set ℝ≥0∞) (j : ℕ) :=
    ENNReal.ofReal (rankedVal (windowJump f W) j ^ m) * ENNReal.ofReal (Z j)
  have he (W : Set ℝ≥0∞) : markedSum f m Z W = ∫⁻ j, G W j ∂Measure.count := by
    rw [lintegral_count, markedSum_eq_weightedMarks f hm]
    rfl
  simp_rw [he] at hZ ⊢
  apply tendsto_lintegral_of_dominated_convergence (G univ) (fun _ => measurable_of_countable _)
    (fun n => .of_forall fun j => ?_) hZ (.of_forall fun j => ?_)
  · have hrank := rankedVal_mono (f := windowJump f (Ioi (t n : ℝ≥0∞))) hm.le (windowJump_nonneg f univ) (by
        intro s
        simpa [windowJump] using windowJump_le f (Ioi (t n : ℝ≥0∞)) s)
        (tsum_windowJump_ne_top hm hf _) (tsum_windowJump_ne_top hm hf univ) j
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (rankedVal_nonneg (windowJump_nonneg f _) j) hrank hm.le)) _
  · apply ENNReal.Tendsto.mul_const _ (Or.inr ENNReal.ofReal_ne_top)
    exact ((ENNReal.continuous_ofReal.tendsto _).comp
      (((Real.continuous_rpow_const hm.le).tendsto _).comp
        (rankedVal_windowJump_tendsto hm hf ht htv j)))

end GrowthFragmentationArea.N9
