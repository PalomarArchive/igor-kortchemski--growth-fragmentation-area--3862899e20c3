/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N18.DaughterArea

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 (negJumpTime_ne_top_iff negJumpTime_of_rank
  negJumpSize_of_rank exists_rank_of_jumpPowerSum_ne_top DrivingArray drivingArray measurable_drivingArray)

namespace GrowthFragmentationArea.N18

private abbrev Ranks (e : Path) := {j : ℕ // negJumpTime e j ≠ ⊤}
private abbrev Jump (e : Path) := {s : ℝ≥0 // 0 < negJump e s}

private noncomputable def rankTime {e : Path} (j : Ranks e) : Jump e :=
  ⟨(negJumpTime e j.1).toNNReal, by
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp j.2
    simpa [negJumpTime_of_rank hs] using hs.1⟩

private theorem rankTime_bijective {e : Path} {q : ℝ} (hq : 0 < q)
    (hfin : jumpPowerSum e q ⊤ ≠ ⊤) : Function.Bijective (@rankTime e) := by
  constructor
  · intro j k hjk
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp j.2
    obtain ⟨t, ht⟩ := negJumpTime_ne_top_iff.mp k.2
    have hh := congrArg Subtype.val hjk
    change (negJumpTime e j.1).toNNReal = (negJumpTime e k.1).toNNReal at hh
    simp only [negJumpTime_of_rank hs, negJumpTime_of_rank ht, ENNReal.toNNReal_coe] at hh
    subst t
    exact Subtype.ext (Nat.cast_inj.mp (hs.2.symm.trans ht.2))
  · intro s
    obtain ⟨j, hj⟩ := exists_rank_of_jumpPowerSum_ne_top hq.le hfin s.2
    exact ⟨⟨j, negJumpTime_ne_top_iff.mpr ⟨_, hj⟩⟩,
      Subtype.ext (by simp [rankTime, negJumpTime_of_rank hj])⟩

private theorem rankTime_size {e : Path} (j : Ranks e) :
    negJumpSize e j.1 = negJump e (rankTime j).1 := by
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp j.2
  simp [rankTime, negJumpTime_of_rank hs, negJumpSize_of_rank hs]

private theorem rankTime_coe {e : Path} (j : Ranks e) :
    ((rankTime j).1 : ℝ≥0∞) = negJumpTime e j.1 := by
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp j.2
  simp [rankTime, negJumpTime_of_rank hs]

private noncomputable def postRankEquiv {f g : Path} (hg : IsCadlag g) (t : ℝ≥0) {q : ℝ}
    (hq : 0 < q) (he : jumpPowerSum (concatAt f t g) q ⊤ ≠ ⊤)
    (hfin : jumpPowerSum g q ⊤ ≠ ⊤) :
    {j : ℕ // negJumpTime (concatAt f t g) j ≠ ⊤ ∧ (t : ℝ≥0∞) < negJumpTime (concatAt f t g) j}
      ≃ Ranks g := by
  let e := concatAt f t g
  let R := {j : ℕ // negJumpTime e j ≠ ⊤ ∧ (t : ℝ≥0∞) < negJumpTime e j}
  let l (j : R) : Ranks e := ⟨j, j.2.1⟩
  let T (j : R) : Jump g := ⟨(rankTime (l j)).1 - t, by
    have hl : t < (rankTime (l j)).1 := by
      rw [← ENNReal.coe_lt_coe, rankTime_coe]
      exact j.2.2
    rw [← negJump_concatAt_after hg hl]
    exact (rankTime (l j)).2⟩
  have hT : Function.Bijective T := by
    constructor
    · intro i j hij
      have hh := congrArg Subtype.val hij
      change (rankTime (l i)).1 - t = (rankTime (l j)).1 - t at hh
      have hle (k : R) : t ≤ (rankTime (l k)).1 := by
        rw [← ENNReal.coe_le_coe, rankTime_coe]
        exact k.2.2.le
      have htime : rankTime (l i) = rankTime (l j) := by
        apply Subtype.ext
        simpa [add_tsub_cancel_of_le (hle i), add_tsub_cancel_of_le (hle j)] using
          congrArg (fun x : ℝ≥0 => t + x) hh
      exact Subtype.ext (congrArg (fun k : Ranks e => k.1) ((rankTime_bijective hq he).1 htime))
    · intro s
      have hs : 0 < s.1 := by
        by_contra! h
        have hzero := le_antisymm h zero_le
        simpa [hzero, GrowthFragmentationMartingales.N6.negJump_zero] using s.2
      have ht : t < t + s.1 := lt_add_of_pos_right _ hs
      have hJ : 0 < negJump e (t + s.1) := by
        rw [negJump_concatAt_after hg ht, add_tsub_cancel_left]
        exact s.2
      obtain ⟨j, hj⟩ := (rankTime_bijective hq he).2 ⟨_, hJ⟩
      have htime : (rankTime j).1 = t + s.1 := congrArg Subtype.val hj
      have ht' : (t : ℝ≥0∞) < negJumpTime e j.1 := by
        rw [← rankTime_coe j, htime, ENNReal.coe_lt_coe]
        exact ht
      refine ⟨⟨j, j.2, ht'⟩, Subtype.ext ?_⟩
      change (rankTime j).1 - t = s.1
      rw [htime, add_tsub_cancel_left]
  exact (Equiv.ofBijective T hT).trans (Equiv.ofBijective _ (rankTime_bijective hq hfin)).symm

private theorem postRankEquiv_size {f g : Path} (hg : IsCadlag g) (t : ℝ≥0) {q : ℝ}
    (hq : 0 < q) (he : jumpPowerSum (concatAt f t g) q ⊤ ≠ ⊤)
    (hfin : jumpPowerSum g q ⊤ ≠ ⊤)
    (j : {j : ℕ // negJumpTime (concatAt f t g) j ≠ ⊤ ∧
      (t : ℝ≥0∞) < negJumpTime (concatAt f t g) j}) :
    negJumpSize (concatAt f t g) j.1 = negJumpSize g (postRankEquiv hg t hq he hfin j).1 := by
  let i : Ranks (concatAt f t g) := ⟨j, j.2.1⟩
  have hlt : t < (rankTime i).1 := by
    rw [← ENNReal.coe_lt_coe, rankTime_coe]
    exact j.2.2
  rw [show negJumpSize (concatAt f t g) j.1 = negJump _ (rankTime i).1 from rankTime_size i,
    negJump_concatAt_after hg hlt, rankTime_size]
  congr 1
  let a := Equiv.ofBijective _ (rankTime_bijective hq hfin)
  have hJ : 0 < negJump g ((rankTime i).1 - t) := by
    rw [← negJump_concatAt_after hg hlt]
    exact (rankTime i).2
  let s : Jump g := ⟨(rankTime i).1 - t, hJ⟩
  change s.1 = (a (a.symm s)).1
  rw [a.apply_symm_apply]

private noncomputable def weightedE {ι : Type} (w : ι → ℝ≥0∞) (a : ι → ℝ≥0∞) :=
  ∑' j, w j * a j

private theorem measurable_weightedE {ι : Type} [Countable ι] (w : ι → ℝ≥0∞) :
    Measurable (weightedE w) := Measurable.tsum fun j => (measurable_pi_apply j).const_mul _

private theorem map_weightedE_subtype {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]
    (w : ℕ → ℝ≥0∞) (I : Set ℕ) (hw : ∀ j ∉ I, w j = 0) :
    (Measure.infinitePi fun _ : ℕ => ν).map (weightedE w) =
      (Measure.infinitePi fun _ : I => ν).map (weightedE (fun j : I => w j)) := by
  let R (a : ℕ → ℝ≥0∞) (j : I) := a j
  have hR : Measurable R := measurable_pi_iff.mpr fun j => measurable_pi_apply j.1
  rw [← Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν) Subtype.val_injective,
    Measure.map_map (measurable_weightedE _) hR]
  congr 1
  funext a
  change (∑' j, w j * a j) = ∑' j : I, w j.1 * a j.1
  rw [tsum_subtype I (fun j => w j * a j)]
  apply tsum_congr fun j => ?_
  by_cases hj : j ∈ I
  · simp [hj]
  · simp [hj, hw j hj]

private theorem map_weightedE_equiv {ι κ : Type} [Countable ι] {ν : Measure ℝ≥0∞}
    [IsProbabilityMeasure ν] (f : ι ≃ κ) (w : κ → ℝ≥0∞) :
    (Measure.infinitePi fun _ : ι => ν).map (weightedE (w ∘ f)) =
      (Measure.infinitePi fun _ : κ => ν).map (weightedE w) := by
  let R (a : κ → ℝ≥0∞) (j : ι) := a (f j)
  have hR : Measurable R := measurable_pi_iff.mpr fun j => measurable_pi_apply (f j)
  rw [← Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : κ => ν) f.injective,
    Measure.map_map (measurable_weightedE _) hR]
  congr 1
  funext a
  exact f.tsum_eq (fun j => w j * a j)

private theorem postWeightLaw {ν : Measure ℝ≥0∞} [IsProbabilityMeasure ν]
    {f g : Path} (hg : IsCadlag g) (t : ℝ≥0) {q : ℝ} (hq : 0 < q)
    (he : jumpPowerSum (concatAt f t g) q ⊤ ≠ ⊤) (hfin : jumpPowerSum g q ⊤ ≠ ⊤) :
    let e := concatAt f t g
    let W (j : ℕ) := if (t : ℝ≥0∞) < negJumpTime e j then
      ENNReal.ofReal (negJumpSize e j ^ q) else 0
    (Measure.infinitePi fun _ : ℕ => ν).map (weightedE W) =
      (Measure.infinitePi fun _ : ℕ => ν).map (weightedE (fun j => ENNReal.ofReal (negJumpSize g j ^ q))) := by
  classical
  intro e W
  let I := {j | negJumpTime e j ≠ ⊤ ∧ (t : ℝ≥0∞) < negJumpTime e j}
  let J := {j | negJumpTime g j ≠ ⊤}
  let b := postRankEquiv hg t hq he hfin
  have hw (j : ℕ) (hj : j ∉ I) : W j = 0 := by
    by_cases h : (t : ℝ≥0∞) < negJumpTime e j
    · have htop : negJumpTime e j = ⊤ := by by_contra hn; exact hj ⟨hn, h⟩
      have hz := N20.negJumpSize_eq_zero_of_unranked (f := e) (j := j) fun hj' =>
        (negJumpTime_ne_top_iff.mpr hj') htop
      simp [W, h, hz, Real.zero_rpow hq.ne']
    · simp [W, h]
  have hg0 (j : ℕ) (hj : j ∉ J) : ENNReal.ofReal (negJumpSize g j ^ q) = 0 := by
    have hz := N20.negJumpSize_eq_zero_of_unranked (f := g) (j := j) fun hj' =>
      hj (negJumpTime_ne_top_iff.mpr hj')
    simp [hz, Real.zero_rpow hq.ne']
  rw [map_weightedE_subtype _ I hw, map_weightedE_subtype _ J hg0]
  have hW : (fun j : I => W j) = (fun j : J => ENNReal.ofReal (negJumpSize g j.1 ^ q)) ∘ b := by
    funext j
    exact (ite_eq_left j.2.2).trans
      (congrArg (fun z : ℝ => ENNReal.ofReal (z ^ q)) (postRankEquiv_size hg t hq he hfin j))
  rw [hW, map_weightedE_equiv]

variable {c : Characteristics} {q p α : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private noncomputable def marks (hξ : IsCellDriving c ξ ζ μ) (α q : ℝ) (w : Ω) (j : ℕ) :=
  N19.arrayBirthLimit α q (fun v => drivingArray hξ w (v ++ [j]))

private theorem measurable_marks (hξ : IsCellDriving c ξ ζ μ) : Measurable (marks hξ α q) :=
  measurable_pi_iff.mpr fun j =>
    (N19.measurable_arrayBirthLimit α q).comp (measurable_pi_iff.mpr fun u =>
      (measurable_pi_apply (u ++ [j])).comp (measurable_drivingArray hξ))

private theorem map_marks (hξ : IsCellDriving c ξ ζ μ) :
    μ.map (marks hξ α q) = Measure.infinitePi fun _ : ℕ =>
      (μ.map (drivingArray hξ)).map (N19.arrayBirthLimit α q) := by
  let _ := (hξ.isDriver []).isProbabilityMeasure
  let R (w : Ω) (j : ℕ) (u : Ulam) := drivingArray hξ w (u ++ [j])
  let D := μ.map (drivingArray hξ)
  have hR : Measurable R := measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun u =>
    (measurable_pi_apply (u ++ [j])).comp (measurable_drivingArray hξ)
  have hR' : μ.map R = Measure.infinitePi fun _ : ℕ => D := by
    let _ : IsProbabilityMeasure (μ.map fun w => drivingArray hξ w []) :=
      (Measure.isProbabilityMeasure_map_iff
        ((measurable_pi_apply []).comp (measurable_drivingArray hξ)).aemeasurable).mpr inferInstance
    change μ.map (Prod.snd ∘ fun w => (drivingArray hξ w [], R w)) = _
    have hm : Measurable (fun w => (drivingArray hξ w [], R w)) :=
      ((measurable_pi_apply []).comp (measurable_drivingArray hξ)).prodMk hR
    rw [← Measure.map_map measurable_snd hm,
      GrowthFragmentationMartingales.N6.map_root_daughterArrays hξ, Measure.map_snd_prod,
      measure_univ, one_smul]
  let _ : IsProbabilityMeasure D :=
    (Measure.isProbabilityMeasure_map_iff (measurable_drivingArray hξ).aemeasurable).mpr inferInstance
  let F (d : ℕ → DrivingArray) (j : ℕ) := N19.arrayBirthLimit α q (d j)
  have hF : Measurable F := measurable_pi_iff.mpr fun j =>
    (N19.measurable_arrayBirthLimit α q).comp (measurable_pi_apply j)
  change μ.map (F ∘ R) = _
  rw [← Measure.map_map hF hR, hR', Measure.infinitePi_map_pi _ (fun _ => N19.measurable_arrayBirthLimit α q)]

theorem map_areaAfter_sysWithEve (h : IsStanding c q p) (hξ : IsCellDriving c ξ ζ μ)
    {f g : Path} {t : ℝ≥0} (hg : IsCadlag g) (he : IsCadlag (concatAt f t g))
    (hfin : jumpPowerSum (concatAt f t g) q ⊤ ≠ ⊤) (hgfin : jumpPowerSum g q ⊤ ≠ ⊤) :
    μ.map (fun w => areaAfter q t (sysWithEve α (concatAt f t g) (ξ w) (ζ w))) =
      μ.map (fun w => sysAreaE q (sysWithEve α g (ξ w) (ζ w))) := by
  classical
  let e := concatAt f t g
  let W (j : ℕ) := if (t : ℝ≥0∞) < negJumpTime e j then
      ENNReal.ofReal (negJumpSize e j ^ q) else 0
  let V (j : ℕ) := ENNReal.ofReal (negJumpSize g j ^ q)
  have hpost : (fun w => areaAfter q t (sysWithEve α e (ξ w) (ζ w))) =ᵐ[μ]
      weightedE W ∘ marks hξ α q := by
    filter_upwards [ae_daughterArea_eq_weighted (α := α) h hξ] with w hw
    unfold areaAfter weightedE
    have heve : (sysWithEve α e (ξ w) (ζ w) []).1 = e := toCPath_val_of_cadlag he
    rw [heve]
    simp_rw [hw e he]
    apply tsum_congr
    intro j
    by_cases hj : (t : ℝ≥0∞) < negJumpTime e j <;> simp [W, hj, marks]
  have hfull : (fun w => sysAreaE q (sysWithEve α g (ξ w) (ζ w))) =ᵐ[μ]
      weightedE V ∘ marks hξ α q := by
    filter_upwards [ae_sysWithEve_area_eq_sum (α := α) h hξ hg hgfin,
      ae_daughterArea_eq_weighted (α := α) h hξ] with w hw hw'
    rw [hw]
    simp_rw [hw' g hg]
    rfl
  let _ := (hξ.isDriver []).isProbabilityMeasure
  let ν := (μ.map (drivingArray hξ)).map (N19.arrayBirthLimit α q)
  let _ : IsProbabilityMeasure (μ.map (drivingArray hξ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_drivingArray hξ).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (N19.measurable_arrayBirthLimit α q).aemeasurable).mpr inferInstance
  rw [Measure.map_congr hpost, Measure.map_congr hfull,
    ← Measure.map_map (measurable_weightedE W) (measurable_marks hξ),
    ← Measure.map_map (measurable_weightedE V) (measurable_marks hξ), map_marks hξ]
  exact postWeightLaw (ν := ν) hg t h.pos hfin hgfin

end GrowthFragmentationArea.N18
