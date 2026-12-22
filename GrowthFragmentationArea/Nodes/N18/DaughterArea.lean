/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N18.SpliceJumps
public import GrowthFragmentationArea.Nodes.N18.AreaConditioning
public import GrowthFragmentationArea.Nodes.N6.EveLimit
public import GrowthFragmentationMartingales.Proofs.L32.PastRanks

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 (negJumpTime_ne_top_iff negJumpTime_of_rank
  negJumpSize_of_rank exists_rank_of_jumpPowerSum_ne_top)
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationArea.N18

noncomputable def daughterArea (q : ℝ) (j : ℕ) (X : CellSys) : ℝ≥0∞ :=
  sysAreaE q (fun u => X (u ++ [j]))

theorem measurable_daughterArea (q : ℝ) (j : ℕ) : Measurable (daughterArea q j) :=
  (measurable_sysAreaE q).comp (measurable_pi_iff.mpr fun u => measurable_pi_apply (u ++ [j]))

theorem measurable_eveJumpTime (j : ℕ) : Measurable (fun X : CellSys => negJumpTime (X []).1 j) := by
  let f (X : CellSys) : DLoc := ⟨(X []).1, (X []).2⟩
  have hf : Measurable f := N21.measurable_dloc_of_eval fun t =>
    (measurable_pi_apply t).comp (measurable_subtype_coe.comp (measurable_pi_apply []))
  exact (GrowthFragmentationMartingales.N6.measurable_rankedNegJump_dloc j).1.comp hf

noncomputable def areaAfter (q : ℝ) (t : ℝ≥0) (X : CellSys) : ℝ≥0∞ :=
  ∑' j, if (t : ℝ≥0∞) < negJumpTime (X []).1 j then daughterArea q j X else 0

theorem measurable_areaAfter (q : ℝ) (t : ℝ≥0) : Measurable (areaAfter q t) :=
  Measurable.tsum fun j => (measurable_daughterArea q j).ite
    (measurableSet_lt measurable_const (measurable_eveJumpTime j)) measurable_const

theorem areaAfter_antitone (q : ℝ) (X : CellSys) : Antitone (fun t => areaAfter q t X) := by
  intro s t hst
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases h : (t : ℝ≥0∞) < negJumpTime (X []).1 j
  · rw [ite_eq_left h, ite_eq_left ((ENNReal.coe_le_coe.mpr hst).trans_lt h)]
  · rw [ite_eq_right h]
    exact zero_le

theorem iSup_areaAfter (q : ℝ) (X : CellSys) (t : ℕ → ℝ≥0)
    (ht : ∀ s : ℝ≥0∞, 0 < s → ∃ n, (t n : ℝ≥0∞) < s) (hm : Antitone t) :
    (⨆ n, areaAfter q (t n) X) = ∑' j, daughterArea q j X := by
  classical
  refine le_antisymm (iSup_le fun n => ENNReal.tsum_le_tsum fun j => by split_ifs <;> simp) ?_
  have hpos (j : ℕ) : 0 < negJumpTime (X []).1 j := by
    by_cases hj : negJumpTime (X []).1 j = ⊤
    · simp [hj]
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hj
    rw [negJumpTime_of_rank hs, ENNReal.coe_pos]
    by_contra hn
    have hz : s = 0 := le_antisymm (le_of_not_gt hn) zero_le
    simpa [hz, GrowthFragmentationMartingales.N6.negJump_zero] using hs.1
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  choose n hn using fun j => ht _ (hpos j)
  let m := F.sup n
  refine le_iSup_of_le m ?_
  refine le_trans ?_ (ENNReal.sum_le_tsum F)
  apply Finset.sum_le_sum
  intro j hj
  rw [ite_eq_left ((ENNReal.coe_le_coe.mpr (hm (Finset.le_sup hj))).trans_lt (hn j))]

noncomputable def unitBirthSum (α q : ℝ) (n : ℕ) (D : GrowthFragmentationMartingales.N6.DrivingArray) :=
  N19.genBirthSum (ξ := fun (D : GrowthFragmentationMartingales.N6.DrivingArray) u => (D u).1.1)
    (ζ := fun D u => (D u).2) α 1 q n D

theorem ae_daughterArea_eq_weighted {c : Characteristics} {q p α : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsStanding c q p) (hξ : IsCellDriving c ξ ζ μ) :
    ∀ᵐ w ∂μ, ∀ e : Path, IsCadlag e → ∀ j,
      daughterArea q j (sysWithEve α e (ξ w) (ζ w)) =
        ENNReal.ofReal (negJumpSize e j ^ q) *
          N19.arrayBirthLimit α q (fun v => GrowthFragmentationMartingales.N6.drivingArray hξ w (v ++ [j])) := by
  have hb : ∀ᵐ w ∂μ, ∀ j : ℕ,
      let D := fun v => GrowthFragmentationMartingales.N6.drivingArray hξ w (v ++ [j])
      Tendsto (fun n => genSum α 1 (fun v => ξ w (v ++ [j])) (fun v => ζ w (v ++ [j])) q n)
        atTop (𝓝 (N19.arrayBirthLimit α q D)) := by
    refine ae_all_iff.mpr fun j => ?_
    let ht := GrowthFragmentationMartingales.N6.isCellDriving_subtree hξ [j]
    filter_upwards [N19.ae_arrayBirthLimit_eq_genLimit ht α q,
      N19.ae_tendsto_genSum_genLimit ht ⟨h.pos.le, h.kappa_lower⟩ h.isAdmissible.1 α one_pos]
      with w he hc
    dsimp only
    rw [show (fun v => GrowthFragmentationMartingales.N6.drivingArray hξ w (v ++ [j])) =
      GrowthFragmentationMartingales.N6.drivingArray ht w from rfl, he]
    exact hc.2
  filter_upwards [hb, N17.ae_sysWithEve_cadlag h hξ α] with w hw hc e he j
  let a := negJumpSize e j
  let Y := fun v => ξ w (v ++ [j])
  let L := fun v => ζ w (v ++ [j])
  let D := fun v => GrowthFragmentationMartingales.N6.drivingArray hξ w (v ++ [j])
  have heq : (fun v => sysWithEve α e (ξ w) (ζ w) (v ++ [j])) = cellSys α a Y L := by
    funext u
    exact congrArg toCPath (N6.cellWithEve_daughter α e (ξ w) (ζ w) j u)
  unfold daughterArea
  rw [heq]
  by_cases ha : 0 < a
  · rw [cellSys_eq_scaleSys α ha, sysAreaE_scaleSys α ha]
    congr 1
    have hgen (n : ℕ) : sysGenSum q (n + 1) (cellSys α 1 Y L) = genSum α 1 Y L q (n + 1) := by
      unfold sysGenSum genSum
      apply tsum_congr
      intro u
      have hc' : IsCadlag (cell α a Y L u.1) := by
        rw [← N6.cellWithEve_daughter α e (ξ w) (ζ w) j]
        exact hc e he _
      have hscale : cell α a Y L u.1 =
          fun t => a * cell α 1 Y L u.1 ((a ^ α).toNNReal * t) := by
        simpa only [mul_one] using N28.cell_scale (α := α) ha 1 Y L u.1
      have hc₁ : IsCadlag (cell α 1 Y L u.1) := by
        apply isCadlag_of_mul_comp (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos ha α)) ha.ne'
        rwa [← hscale]
      simp only [cellSys, toCPath_val_of_cadlag hc₁]
    unfold sysAreaE
    simp_rw [hgen, liminf_nat_add]
    exact (hw j).liminf_eq
  · have hz : a = 0 := le_antisymm (le_of_not_gt ha) (N6.negJumpSize_nonneg e j)
    have hzero (u : Ulam) : cell α 0 Y L u = 0 := by
      induction u with
      | nil => funext s; simp [cell, cellProcess]
      | cons j u ih =>
        rw [cell, ih]
        have hn : negJumpSize (0 : Path) j = 0 := by simp [negJumpSize, IsRankedNegJump, negJump]
        funext s
        simp [hn, cellProcess]
    have hgen (n : ℕ) : sysGenSum q n (cellSys α 0 Y L) = 0 := by
      simp [sysGenSum, cellSys, hzero, toCPath_val_of_cadlag (f := 0) IsCadlag.const]
    change sysAreaE q (cellSys α a Y L) = ENNReal.ofReal (a ^ q) * N19.arrayBirthLimit α q D
    rw [hz, Real.zero_rpow h.pos.ne', ENNReal.ofReal_zero, zero_mul]
    simp [sysAreaE, hgen]

theorem rankedWeightSum_ne_top {e : Path} {q : ℝ} (hq : 0 < q)
    (hfin : jumpPowerSum e q ⊤ ≠ ⊤) :
    (∑' j, ENNReal.ofReal (negJumpSize e j ^ q)) ≠ ⊤ := by
  classical
  let I := {j : ℕ | negJumpTime e j ≠ ⊤}
  let f (j : I) := (negJumpTime e j.1).toNNReal
  have hf : Function.Injective f := by
    intro i j hij
    obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp i.2
    obtain ⟨t, ht⟩ := negJumpTime_ne_top_iff.mp j.2
    dsimp [f] at hij
    rw [negJumpTime_of_rank hs, negJumpTime_of_rank ht, ENNReal.toNNReal_coe,
      ENNReal.toNNReal_coe] at hij
    subst t
    exact Subtype.ext (Nat.cast_inj.mp (hs.2.symm.trans ht.2))
  let W (s : ℝ≥0) := if 0 < s ∧ (s : ℝ≥0∞) ≤ ⊤ ∧ 0 < negJump e s
    then ENNReal.ofReal (negJump e s ^ q) else 0
  refine ne_top_of_le_ne_top hfin ?_
  calc
    _ = ∑' j : I, ENNReal.ofReal (negJumpSize e j.1 ^ q) := by
      rw [tsum_subtype I (fun j => ENNReal.ofReal (negJumpSize e j ^ q))]
      apply tsum_congr fun j => ?_
      by_cases hj : j ∈ I
      · simp [hj]
      · have hz := N20.negJumpSize_eq_zero_of_unranked (f := e) (j := j) fun hj' =>
          hj (negJumpTime_ne_top_iff.mpr hj')
        simp [hj, hz, Real.zero_rpow hq.ne']
    _ = ∑' j : I, W (f j) := by
      apply tsum_congr
      intro j
      obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp j.2
      have hpos : 0 < s := by
        by_contra! h
        have hzero := le_antisymm h zero_le
        simpa [hzero, GrowthFragmentationMartingales.N6.negJump_zero] using hs.1
      simp [W, f, negJumpTime_of_rank hs, negJumpSize_of_rank hs, hpos, hs.1]
    _ ≤ jumpPowerSum e q ⊤ := ENNReal.tsum_comp_le_tsum_of_injective hf W

theorem ae_sysWithEve_area_eq_sum {c : Characteristics} {q p α : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsStanding c q p) (hξ : IsCellDriving c ξ ζ μ) {e : Path} (he : IsCadlag e)
    (hfin : jumpPowerSum e q ⊤ ≠ ⊤) :
    ∀ᵐ w ∂μ, sysAreaE q (sysWithEve α e (ξ w) (ζ w)) =
      ∑' j, daughterArea q j (sysWithEve α e (ξ w) (ζ w)) := by
  let D (j : ℕ) (w : Ω) := GrowthFragmentationMartingales.N6.drivingArray
    (GrowthFragmentationMartingales.N6.isCellDriving_subtree hξ [j]) w
  let W (j : ℕ) := ENNReal.ofReal (negJumpSize e j ^ q)
  let F (j n : ℕ) (w : Ω) := unitBirthSum α q n (D j w)
  let G (j : ℕ) (w : Ω) := N19.arrayBirthLimit α q (D j w)
  have hD (j : ℕ) : Measurable (D j) := GrowthFragmentationMartingales.N6.measurable_drivingArray _
  have hF (j n : ℕ) : Measurable (F j n) :=
    (N19.measurable_genBirthSum_array α 1 q n).comp (hD j)
  have hG (j : ℕ) : Measurable (G j) := (N19.measurable_arrayBirthLimit α q).comp (hD j)
  have hconv : ∀ᵐ w ∂μ, ∀ j, Tendsto (fun n => F j n w) atTop (𝓝 (G j w)) := by
    refine ae_all_iff.mpr fun j => ?_
    let ht := GrowthFragmentationMartingales.N6.isCellDriving_subtree hξ [j]
    filter_upwards [N19.ae_arrayBirthLimit_eq_genLimit ht α q,
      N19.ae_tendsto_genSum_genLimit ht ⟨h.pos.le, h.kappa_lower⟩ h.isAdmissible.1 α one_pos,
      ae_all_iff.mpr (N19.ae_genSum_eq_genBirthSum ht α 1 q)] with w he hc hg
    change G j w = _ at he
    rw [he]
    exact hc.2.congr hg
  have hbound (j n : ℕ) : (∫⁻ w, F j n w ∂μ) ≤ 1 := by
    let ht := GrowthFragmentationMartingales.N6.isCellDriving_subtree hξ [j]
    change (∫⁻ w, N19.genBirthSum (ξ := fun w u => ξ w (u ++ [j]))
      (ζ := fun w u => ζ w (u ++ [j])) α 1 q n w ∂μ) ≤ 1
    rw [N19.lintegral_genBirthSum ht ⟨h.pos.le, h.kappa_lower⟩ h.isAdmissible.1 one_pos]
    simp
  have hmean (j : ℕ) : (∫⁻ w, G j w ∂μ) = 1 := by
    let ht := GrowthFragmentationMartingales.N6.isCellDriving_subtree hξ [j]
    rw [lintegral_congr_ae (N19.ae_arrayBirthLimit_eq_genLimit ht α q)]
    exact h.lintegral_genLimit ht
  have hζ : ∀ᵐ w ∂μ, ∀ u, ζ w u = ⊤ := ae_all_iff.mpr fun u =>
    DriverLLN.ae_lifetime_eq_top c _ _ μ (hξ.isDriver u) h.killing_eq
  filter_upwards [N6.ae_liminf_weighted_sum (rankedWeightSum_ne_top h.pos hfin) hF hG hconv hbound hmean,
    ae_daughterArea_eq_weighted (α := α) h hξ, N17.ae_sysWithEve_cadlag h hξ α, hζ]
    with w hw hd hc hl
  have heq (n : ℕ) :
      sysGenSum q (n + 1) (sysWithEve α e (ξ w) (ζ w)) = ∑' j, W j * F j n w :=
    N6.sysGenSum_succ_eq_subtrees h.pos e (ξ w) (ζ w)
      (fun u => (hξ.isDriver u).cadlag w) (fun u => (hξ.isDriver u).zero w)
      (fun u => by rw [hl]; exact ENNReal.zero_lt_top) (fun u _ => hc e he u) n
  unfold sysAreaE
  simp_rw [heq, hd e he]
  exact hw

end GrowthFragmentationArea.N18
