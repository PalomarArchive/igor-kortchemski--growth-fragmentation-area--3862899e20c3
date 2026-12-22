/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N6.MarkedLaw
public import GrowthFragmentationMartingales.Proofs.S42.EveRank

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N6

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 (negJumpTime_ne_top_iff negJumpTime_of_rank
  negJumpSize_of_rank exists_rank_of_jumpPowerSum_ne_top)
open GrowthFragmentationMartingales.N28

private abbrev Jump (e : Path) := {t : ℝ≥0 // 0 < negJump e t}

private noncomputable def rankJump {e : Path} (t : {j : ℕ // negJumpTime e j ≠ ⊤}) : Jump e :=
  ⟨(negJumpTime e t.1).toNNReal, by
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp t.2
    simpa [negJumpTime_of_rank hs] using hs.1⟩

private noncomputable def discountJump {e : Path} (t : {j : ℕ // eveJumpTime e j ≠ ⊤}) : Jump e :=
  ⟨(eveJumpTime e t.1).toNNReal, by
    obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp t.2
    simpa [eveJumpTime_of_rank hs] using (discountedJump_pos_iff e s).mp hs.1⟩

private theorem rankJump_bijective {e : Path} {q : ℝ} (hq : 0 < q)
    (hfin : jumpPowerSum e q ⊤ ≠ ⊤) : Function.Bijective (@rankJump e) := by
  constructor
  · intro j k h
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp j.2
    obtain ⟨t, ht⟩ := negJumpTime_ne_top_iff.mp k.2
    have he := congrArg Subtype.val h
    change (negJumpTime e j.1).toNNReal = (negJumpTime e k.1).toNNReal at he
    simp only [negJumpTime_of_rank hs, negJumpTime_of_rank ht, ENNReal.toNNReal_coe] at he
    subst t
    exact Subtype.ext (Nat.cast_inj.mp (hs.2.symm.trans ht.2))
  · intro s
    obtain ⟨j, hj⟩ := exists_rank_of_jumpPowerSum_ne_top hq.le hfin s.2
    exact ⟨⟨j, negJumpTime_ne_top_iff.mpr ⟨_, hj⟩⟩,
      Subtype.ext (by simp [rankJump, negJumpTime_of_rank hj])⟩

private theorem discountJump_bijective {e : Path} (he : IsCadlag e)
    (hdec : Tendsto (discountedJump e) atTop (𝓝 0)) :
    Function.Bijective (@discountJump e) := by
  constructor
  · intro j k h
    obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp j.2
    obtain ⟨t, ht⟩ := eveJumpTime_ne_top_iff.mp k.2
    have hh := congrArg Subtype.val h
    change (eveJumpTime e j.1).toNNReal = (eveJumpTime e k.1).toNNReal at hh
    simp only [eveJumpTime_of_rank hs, eveJumpTime_of_rank ht, ENNReal.toNNReal_coe] at hh
    subst t
    exact Subtype.ext (Nat.cast_inj.mp (hs.2.symm.trans ht.2))
  · intro s
    obtain ⟨j, hj⟩ := exists_eveRank_of_discountedJump_tendsto_zero he hdec s.2
    exact ⟨⟨j, eveJumpTime_ne_top_iff.mpr ⟨_, hj.1⟩⟩,
      Subtype.ext (by simp [discountJump, eveJumpTime_of_rank hj.1])⟩

private theorem rankJump_size {e : Path} (j : {j : ℕ // negJumpTime e j ≠ ⊤}) :
    negJumpSize e j = negJump e (rankJump j).1 := by
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp j.2
  simp [rankJump, negJumpTime_of_rank hs, negJumpSize_of_rank hs]

private theorem discountJump_size {e : Path} (j : {j : ℕ // eveJumpTime e j ≠ ⊤}) :
    eveDaughterSize e j = negJump e (discountJump j).1 := by
  obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp j.2
  simp [discountJump, eveJumpTime_of_rank hs, eveDaughterSize_of_rank hs]

private theorem weightedLaw_restrict {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : Ω → ℝ} (ha : Measurable a) {q : ℝ} (hq : 0 < q)
    {I : Set ℕ} (x : ℕ → ℝ) (hx : ∀ j ∉ I, x j = 0) :
    weightedLaw μ a q x = weightedLaw μ a q (fun j : I => x j) := by
  unfold weightedLaw
  let R (w : ℕ → Ω) : I → Ω := fun j => w j
  have hR : Measurable R := measurable_pi_iff.mpr fun j => measurable_pi_apply j.1
  have hS : Measurable (fun w : I → Ω => weightedSum q (fun j : I => x j) fun j => a (w j)) :=
    ENNReal.measurable_toReal.comp (Measurable.tsum fun j =>
      (ENNReal.measurable_ofReal.comp (ha.comp (measurable_pi_apply j))).const_mul _)
  have hmap : (Measure.infinitePi fun _ : ℕ => μ).map R =
      Measure.infinitePi fun _ : I => μ := Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective
  rw [← hmap, Measure.map_map hS hR]
  congr 1
  funext w
  unfold weightedSum
  congr 1
  rw [tsum_subtype I (fun j => ENNReal.ofReal (x j ^ q) * ENNReal.ofReal (a (w j)))]
  apply tsum_congr fun j => ?_
  by_cases hj : j ∈ I
  · simp [hj]
  · simp [hj, hx j hj, Real.zero_rpow hq.ne']

private theorem weightedLaw_equiv {Ω ι κ : Type*} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : Ω → ℝ} (ha : Measurable a) {q : ℝ}
    (f : ι ≃ κ) (x : κ → ℝ) :
    weightedLaw μ a q (x ∘ f) = weightedLaw μ a q x := by
  unfold weightedLaw
  let R (w : κ → Ω) : ι → Ω := fun j => w (f j)
  have hR : Measurable R := measurable_pi_iff.mpr fun j => measurable_pi_apply (f j)
  have hS : Measurable (fun w : ι → Ω => weightedSum q (x ∘ f) fun j => a (w j)) :=
    ENNReal.measurable_toReal.comp (Measurable.tsum fun j =>
      (ENNReal.measurable_ofReal.comp (ha.comp (measurable_pi_apply j))).const_mul _)
  have hmap : (Measure.infinitePi fun _ : κ => μ).map R =
      Measure.infinitePi fun _ : ι => μ := Measure.map_infinitePi_infinitePi_of_inj f.injective
  rw [← hmap, Measure.map_map hS hR]
  congr 1
  funext w
  exact congrArg ENNReal.toReal (f.tsum_eq (fun j => ENNReal.ofReal (x j ^ q) * ENNReal.ofReal (a (w j))))

/-- Enumerating the jumps by size or by discounted size leaves the law of the
weighted sum with independent identically distributed marks unchanged. -/
theorem weightedLaw_discount_eq_ranked {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a : Ω → ℝ} (ha : Measurable a) {q : ℝ} (hq : 0 < q)
    {e : Path} (he : IsCadlag e) (hdec : Tendsto (discountedJump e) atTop (𝓝 0))
    (hfin : jumpPowerSum e q ⊤ ≠ ⊤) :
    weightedLaw μ a q (eveDaughterSize e) = weightedLaw μ a q (negJumpSize e) := by
  have h0 (j : ℕ) (hj : j ∉ {j | eveJumpTime e j ≠ ⊤}) : eveDaughterSize e j = 0 :=
    eveDaughterSize_of_not_rank (fun h => hj (eveJumpTime_ne_top_iff.mpr h))
  have h1 (j : ℕ) (hj : j ∉ {j | negJumpTime e j ≠ ⊤}) : negJumpSize e j = 0 := by
    have hn : ¬ ∃ t, IsRankedNegJump e j t := fun h => hj (negJumpTime_ne_top_iff.mpr h)
    simp [negJumpSize, hn]
  have hl := weightedLaw_restrict (μ := μ) (I := {j | eveJumpTime e j ≠ ⊤}) ha hq _ h0
  have hr := weightedLaw_restrict (μ := μ) (I := {j | negJumpTime e j ≠ ⊤}) ha hq _ h1
  refine hl.trans ((?_ : _ = _).trans hr.symm)
  let f := Equiv.ofBijective _ (discountJump_bijective he hdec)
  let g := Equiv.ofBijective _ (rankJump_bijective hq hfin)
  have he₁ : (fun j : {j // eveJumpTime e j ≠ ⊤} => eveDaughterSize e j) =
      (fun s : Jump e => negJump e s.1) ∘ f := funext discountJump_size
  have he₂ : (fun j : {j // negJumpTime e j ≠ ⊤} => negJumpSize e j) =
      (fun s : Jump e => negJump e s.1) ∘ g := funext rankJump_size
  erw [he₁, he₂]
  exact (weightedLaw_equiv (μ := μ) ha f _).trans (weightedLaw_equiv (μ := μ) ha g _).symm

theorem tsum_discount_eq_ranked {q : ℝ} (hq : 0 < q)
    {e : Path} (he : IsCadlag e) (hdec : Tendsto (discountedJump e) atTop (𝓝 0))
    (hfin : jumpPowerSum e q ⊤ ≠ ⊤) :
    (∑' j, ENNReal.ofReal (eveDaughterSize e j ^ q)) =
      ∑' j, ENNReal.ofReal (negJumpSize e j ^ q) := by
  classical
  calc
    _ = ∑' j : {j // eveJumpTime e j ≠ ⊤}, ENNReal.ofReal (eveDaughterSize e j ^ q) := by
      erw [tsum_subtype {j | eveJumpTime e j ≠ ⊤} (fun j => ENNReal.ofReal (eveDaughterSize e j ^ q))]
      apply tsum_congr fun j => ?_
      by_cases hj : eveJumpTime e j ≠ ⊤
      · simp [hj]
      · have hn := fun h => hj (eveJumpTime_ne_top_iff.mpr h)
        simp [hj, eveDaughterSize_of_not_rank hn, Real.zero_rpow hq.ne']
    _ = ∑' t : Jump e, ENNReal.ofReal (negJump e t ^ q) := by
      simp_rw [discountJump_size]
      exact (Equiv.ofBijective _ (discountJump_bijective he hdec)).tsum_eq
        (fun t : Jump e => ENNReal.ofReal (negJump e t ^ q))
    _ = ∑' j : {j // negJumpTime e j ≠ ⊤}, ENNReal.ofReal (negJumpSize e j ^ q) := by
      simp_rw [rankJump_size]
      exact ((Equiv.ofBijective _ (rankJump_bijective hq hfin)).tsum_eq
        (fun t : Jump e => ENNReal.ofReal (negJump e t ^ q))).symm
    _ = _ := by
      erw [tsum_subtype {j | negJumpTime e j ≠ ⊤} (fun j => ENNReal.ofReal (negJumpSize e j ^ q))]
      apply tsum_congr fun j => ?_
      by_cases hj : negJumpTime e j ≠ ⊤
      · simp [hj]
      · have hn := fun h => hj (negJumpTime_ne_top_iff.mpr h)
        rw [show negJumpSize e j = 0 from N20.negJumpSize_eq_zero_of_unranked hn]
        simp [hj, Real.zero_rpow hq.ne']

end GrowthFragmentationArea.N6
