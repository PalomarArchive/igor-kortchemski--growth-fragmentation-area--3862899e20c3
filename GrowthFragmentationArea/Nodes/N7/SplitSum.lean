/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N7.MarkLaw
public import GrowthFragmentationMartingales.Proofs.L32.CutPrefix
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionRanks
public import GrowthFragmentationMartingales.Proofs.Area.Scaling
public import GrowthFragmentationMartingales.Proofs.S42.RestartedSideLaw

/-!
# Splitting a marked sum at a first passage time (Node N7)

Deterministic identities for the `expPath` of a càdlàg path: `motherPath 0 1 (f, ⊤) = expPath f`,
`cutPrefix` and `restartedMother` in terms of `min` and `+`, scaling of `negJumpSize` under
multiplication by a positive constant, and the pathwise splitting of the global marked sum into
the prefix and the restarted marked sums, using the rank bijections of the dependency.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N7

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6
open GrowthFragmentationMartingales.N26
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)
open BGW.Skorokhod (DLoc)

/-- For the homogeneous index `0` started from `1`, the mother path is the exponential of the
driver path. -/
theorem motherPath_zero_one_eq_expPath (f : DLoc) :
    motherPath 0 1 (f, ⊤) = expPath f.1 := by
  funext t
  simpa [motherPath, expPath] using C67.homogeneous_cellProcess f.2 zero_lt_one t

/-- The stopped mother at `t` freezes the exponential of the driver at `t`. -/
theorem stoppedMother_zero_one_val (f : DLoc) (t s : ℝ≥0) :
    (stoppedMother (α := 0) zero_lt_one t (f, ⊤)).1 s = Real.exp (f.1 (min s t)) := by
  rw [stoppedMother_val zero_lt_one t (f, ⊤) s]
  have hpos : 0 < motherPath 0 1 (f, ⊤) t := by
    rw [motherPath_zero_one_eq_expPath]
    exact Real.exp_pos _
  rw [ite_eq_left hpos, motherPath_zero_one_eq_expPath]
  rfl

/-- The cut prefix of the homogeneous mother is its stopped exponential. -/
theorem cutPrefix_zero_one_eq (f : DLoc) (t : ℝ≥0) :
    cutPrefix (α := 0) zero_lt_one t (f, ⊤) = (stoppedMother (α := 0) zero_lt_one t (f, ⊤)).1 := by
  rw [cutPrefix]
  have hpos : 0 < motherPath 0 1 (f, ⊤) t := by
    rw [motherPath_zero_one_eq_expPath]
    exact Real.exp_pos _
  exact ite_eq_left hpos

/-- The restarted mother at `t` is the exponential of the driver shifted by `t`. -/
theorem restartedMother_zero_one_apply (f : DLoc) (t s : ℝ≥0) :
    restartedMother 0 1 t (f, ⊤) s = Real.exp (f.1 (t + s)) := by
  have hclock : PlanarMapsGrowthFragmentations.clock 0 f.1 t = (t : ℝ≥0∞) := by
    simp [PlanarMapsGrowthFragmentations.clock]
  have hlife : (t : ℝ≥0∞) < PlanarMapsGrowthFragmentations.lifetime 0 f.1 := by
    rw [← hclock]
    exact PlanarMapsGrowthFragmentations.LampertiPath.clock_lt_lifetime f.2 t
  have hinv : PlanarMapsGrowthFragmentations.LampertiPath.inverseClock 0 f.1 t = t := by
    have h := PlanarMapsGrowthFragmentations.LampertiPath.inverseClock_clock (γ := 0) f.2 t
    rwa [hclock, ENNReal.toNNReal_coe] at h
  have ha : (clockCut (-0) (N5.clockScale 0 1 * t) f.1).toNNReal = t := by
    simp only [N5.clockScale, Real.rpow_zero, Real.toNNReal_one, one_mul, neg_zero]
    rw [clockCut, ite_eq_left hlife, ENNReal.toNNReal_coe, hinv]
  have hdriver : motherRestartDriver 0 1 t (f, ⊤) = (DLoc.shift t f, ⊤) := by
    unfold motherRestartDriver
    dsimp only
    rw [ha, ENNReal.top_sub_coe]
  unfold restartedMother
  rw [hdriver, motherPath_zero_one_eq_expPath f]
  change cellProcess 0 (expPath f.1 t) (DLoc.shift t f).1 ⊤ s = Real.exp (f.1 (t + s))
  rw [C67.homogeneous_cellProcess (DLoc.shift t f).2 (x := expPath f.1 t)
    (by rw [expPath]; exact Real.exp_pos _) s]
  simp only [expPath, DLoc.shift, Real.exp_sub]
  have hpos : Real.exp (f.1 t) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hpos]

/-- On a continuous passage `η t = x`, the restarted mother has jump sizes scaled by `exp x`
from those of the restart of the driver. -/
theorem negJumpSize_restartedMother_eq_mul {f : DLoc} {t : ℝ≥0} {x : ℝ} (ht : f.1 t = x)
    (j : ℕ) :
    negJumpSize (restartedMother 0 1 t (f, ⊤)) j =
      Real.exp x * negJumpSize (expPath (fun s : ℝ≥0 => f.1 (t + s) - x)) j := by
  have hshift : IsCadlag (fun s : ℝ≥0 => f.1 (t + s)) :=
    PlanarMapsGrowthFragmentations.isCadlag_comp_monotone f.2
      (continuous_const.add continuous_id) (fun a b h => add_le_add_right h t)
  have hrestart : IsCadlag (fun s : ℝ≥0 => f.1 (t + s) - x) :=
    hshift.sub continuous_const.isCadlag
  have hshift_eq : (DLoc.shift t f).1 = futurePath f.1 t := rfl
  have hpath : restartedMother 0 1 t (f, ⊤) =
      cellProcess 0 (Real.exp x) (futurePath f.1 t) ⊤ := by
    funext s
    rw [restartedMother_zero_one_apply]
    have hg := C67.homogeneous_cellProcess (DLoc.shift t f).2 (x := Real.exp x)
      (Real.exp_pos x) s
    change Real.exp (f.1 (t + s)) = cellProcess 0 (Real.exp x) (futurePath f.1 t) ⊤ s
    rw [hshift_eq] at hg
    rw [hg]
    simp only [futurePath, ht]
    rw [← Real.exp_add]
    congr 1
    ring
  have heq : cellProcess 0 1 (futurePath f.1 t) ⊤ =
      expPath (fun s : ℝ≥0 => f.1 (t + s) - x) := by
    funext s
    have hg := C67.homogeneous_cellProcess (DLoc.shift t f).2 (x := 1) zero_lt_one s
    change cellProcess 0 1 (futurePath f.1 t) ⊤ s = Real.exp (f.1 (t + s) - x)
    rw [hshift_eq] at hg
    rw [hg, one_mul]
    congr 1
    simp [futurePath, ht]
  rw [hpath]
  have h := N26.negJumpSize_cellProcess_eq_mul (α := 0) (x := Real.exp x)
    (y := futurePath f.1 t) (l := ⊤) (DLoc.shift t f).2 (Real.exp_pos x).le j
  rw [h, heq]


/-- Every finite rank of the stopped prefix is realized at a time `≤ t`. -/
theorem negJumpTime_cutPrefix_finite_le (f : DLoc) (t : ℝ≥0) {j : ℕ}
    (hj : negJumpTime (cutPrefix (α := 0) zero_lt_one t (f, ⊤)) j ≠ ⊤) :
    negJumpTime (cutPrefix (α := 0) zero_lt_one t (f, ⊤)) j ≤ (t : ℝ≥0∞) := by
  obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hj
  rw [negJumpTime_of_rank hs, ENNReal.coe_le_coe]
  have hstop' : (stoppedMother (α := 0) zero_lt_one t (f, ⊤)).1 =
      fun r : ℝ≥0 => expPath f.1 (min r t) := by
    funext r
    rw [stoppedMother_zero_one_val]
    rfl
  have hcad : IsCadlag (fun r : ℝ≥0 => expPath f.1 (min r t)) :=
    hstop'.symm ▸ (stoppedMother (α := 0) zero_lt_one t (f, ⊤)).2
  rw [cutPrefix_zero_one_eq, hstop'] at hs
  have h := hs.1
  rw [N6.negJump_stop hcad s] at h
  by_contra hst
  rw [ite_eq_right hst] at h
  exact (lt_irrefl (0 : ℝ) h).elim

/-- The pathwise splitting of the global marked sum at the cut `t` into the stopped prefix and
the restarted mother. -/
theorem tsum_ranked_eq_split (f : DLoc) (t : ℝ≥0) {q : ℝ} (hq : 0 < q)
    (hfin : jumpPowerSum (expPath f.1) q ⊤ ≠ ⊤) (Z : ℕ → ℝ) :
    (∑' k, ENNReal.ofReal (negJumpSize (expPath f.1) k ^ q) * ENNReal.ofReal (Z k)) =
      (∑' j, ENNReal.ofReal
          (negJumpSize (cutPrefix (α := 0) zero_lt_one t (f, ⊤)) j ^ q) *
        ENNReal.ofReal (Z (pastRank (α := 0) zero_lt_one t (f, ⊤) j))) +
      (∑' j, ENNReal.ofReal (negJumpSize (restartedMother 0 1 t (f, ⊤)) j ^ q) *
        ENNReal.ofReal (Z (futureRank 0 1 t (f, ⊤) j))) := by
  classical
  let d : KilledDriver := (f, ⊤)
  let g := cutPrefix (α := 0) zero_lt_one t d
  let r := restartedMother 0 1 t d
  change (∑' k, ENNReal.ofReal (negJumpSize (expPath f.1) k ^ q) * ENNReal.ofReal (Z k)) =
      (∑' j, ENNReal.ofReal (negJumpSize g j ^ q) *
        ENNReal.ofReal (Z (pastRank (α := 0) zero_lt_one t d j))) +
      (∑' j, ENNReal.ofReal (negJumpSize r j ^ q) *
        ENNReal.ofReal (Z (futureRank 0 1 t d j)))
  have hd : d = (f, ⊤) := rfl
  have hpath : motherPath 0 1 d = expPath f.1 := by
    rw [hd]
    exact motherPath_zero_one_eq_expPath f
  have hpos : 0 < motherPath 0 1 d t := by
    rw [hpath]
    exact Real.exp_pos _
  have hfin' : jumpPowerSum (motherPath 0 1 d) q ⊤ ≠ ⊤ := by
    rwa [hpath]
  let wf (k : ℕ) := ENNReal.ofReal (negJumpSize (motherPath 0 1 d) k ^ q) * ENNReal.ofReal (Z k)
  let wg (j : ℕ) := ENNReal.ofReal (negJumpSize g j ^ q) *
    ENNReal.ofReal (Z (pastRank (α := 0) zero_lt_one t d j))
  let wr (j : ℕ) := ENNReal.ofReal (negJumpSize r j ^ q) *
    ENNReal.ofReal (Z (futureRank 0 1 t d j))
  have hzero_f : ∀ k, negJumpTime (motherPath 0 1 d) k = ⊤ → wf k = 0 := by
    intro k hk
    have h0 : negJumpSize (motherPath 0 1 d) k = 0 :=
      N20.negJumpSize_eq_zero_of_unranked (fun h => (negJumpTime_ne_top_iff.mpr h) hk)
    simp [wf, h0, Real.zero_rpow hq.ne']
  have hzero_g : ∀ j, negJumpTime g j = ⊤ → wg j = 0 := by
    intro j hj
    have h0 : negJumpSize g j = 0 :=
      N20.negJumpSize_eq_zero_of_unranked (fun h => (negJumpTime_ne_top_iff.mpr h) hj)
    simp [wg, h0, Real.zero_rpow hq.ne']
  have hzero_r : ∀ j, negJumpTime r j = ⊤ → wr j = 0 := by
    intro j hj
    have h0 : negJumpSize r j = 0 :=
      N20.negJumpSize_eq_zero_of_unranked (fun h => (negJumpTime_ne_top_iff.mpr h) hj)
    simp [wr, h0, Real.zero_rpow hq.ne']
  -- Prefix part
  have hpre : (∑' j, wg j) =
      ∑' k : {k // negJumpTime (motherPath 0 1 d) k ≤ (t : ℝ≥0∞)}, wf k := by
    have hsupp : Function.support wg ⊆ {j | negJumpTime g j ≤ (t : ℝ≥0∞)} := by
      intro j hj
      by_contra hle
      exact hj (hzero_g j (not_ne_iff.mp (mt (negJumpTime_cutPrefix_finite_le f t) hle)))
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    obtain ⟨e, he⟩ := exists_equiv_cutPrefix (α := 0) (x := 1) (q := q) zero_lt_one hq.le t d hfin'
    rw [← e.tsum_eq (fun k : {k // negJumpTime (motherPath 0 1 d) k ≤ (t : ℝ≥0∞)} => wf k)]
    apply tsum_congr
    intro j
    have hj := he j
    have hrank : (e j : ℕ) = pastRank (α := 0) zero_lt_one t d j := by
      rw [hj.2.2]
      unfold cutPrefixRank
      simp [hpos]
    change wg j = wf (e j)
    simp only [wg, wf]
    rw [← hj.2.1, ← hrank]
  -- Future part
  have hpost : (∑' j, wr j) =
      ∑' k : {k // (t : ℝ≥0∞) < negJumpTime (motherPath 0 1 d) k ∧
        negJumpTime (motherPath 0 1 d) k ≠ ⊤}, wf k := by
    have hsupp : Function.support wr ⊆ {j | negJumpTime r j ≠ ⊤} := by
      intro j hj
      by_contra hjtop
      exact hj (hzero_r j (not_ne_iff.mp hjtop))
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    obtain ⟨e₀, he₀⟩ := exists_equiv_restartedMother_ranks (α := 0) (x := 1) (q := q)
      zero_lt_one hq.le d hpos hfin'
    let e₁ : {j : ℕ // negJumpTime r j ≠ ⊤} ≃
        {k : ℕ // ∃ s > t, IsRankedNegJump (motherPath 0 1 d) k s} :=
      (Equiv.subtypeEquivRight (fun j => negJumpTime_ne_top_iff)).trans e₀
    have hrange (k : ℕ) :
        (∃ s > t, IsRankedNegJump (motherPath 0 1 d) k s) ↔
          (t : ℝ≥0∞) < negJumpTime (motherPath 0 1 d) k ∧
            negJumpTime (motherPath 0 1 d) k ≠ ⊤ := by
      constructor
      · rintro ⟨s, hs, hk⟩
        rw [negJumpTime_of_rank hk, ENNReal.coe_lt_coe]
        exact ⟨hs, ENNReal.coe_ne_top⟩
      · rintro ⟨hlt, hne⟩
        obtain ⟨s, hs⟩ := negJumpTime_ne_top_iff.mp hne
        rw [negJumpTime_of_rank hs, ENNReal.coe_lt_coe] at hlt
        exact ⟨s, hlt, hs⟩
    let e₂ : {j : ℕ // negJumpTime r j ≠ ⊤} ≃
        {k : ℕ // (t : ℝ≥0∞) < negJumpTime (motherPath 0 1 d) k ∧
          negJumpTime (motherPath 0 1 d) k ≠ ⊤} :=
      e₁.trans (Equiv.subtypeEquivRight hrange)
    have he₂ (j : {j : ℕ // negJumpTime r j ≠ ⊤}) :
        negJumpTime (motherPath 0 1 d) (e₂ j) = (t : ℝ≥0∞) + negJumpTime r j ∧
        negJumpSize (motherPath 0 1 d) (e₂ j) = negJumpSize r j := by
      have h := he₀ ⟨j.1, negJumpTime_ne_top_iff.mp j.2⟩
      exact h
    rw [← e₂.tsum_eq (fun k : {k // (t : ℝ≥0∞) < negJumpTime (motherPath 0 1 d) k ∧
          negJumpTime (motherPath 0 1 d) k ≠ ⊤} => wf k)]
    apply tsum_congr
    intro j
    have hsel := (futureRank_selected_of_realized (α := 0) (x := 1) (q := q)
      zero_lt_one hq.le d hpos hfin' j.2).1
    have hsize := (futureRank_selected_of_realized (α := 0) (x := 1) (q := q)
      zero_lt_one hq.le d hpos hfin' j.2).2
    have htime_f : negJumpTime (motherPath 0 1 d) (futureRank 0 1 t d j.1) =
        (t : ℝ≥0∞) + negJumpTime r j.1 := futureRank_spec hsel
    have htime_e : negJumpTime (motherPath 0 1 d) (e₂ j) =
        (t : ℝ≥0∞) + negJumpTime r j.1 := (he₂ j).1
    have hfin_f : negJumpTime (motherPath 0 1 d) (futureRank 0 1 t d j.1) ≠ ⊤ := by
      rw [htime_f]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, j.2⟩
    have hrank : futureRank 0 1 t d j.1 = (e₂ j : ℕ) :=
      rank_eq_of_time_eq hfin_f (htime_f.trans htime_e.symm)
    change wr j.1 = wf (e₂ j)
    simp only [wr, wf]
    rw [← hrank, ← hsize]
  -- Split the global sum over all finite ranks into `≤ t` and `t < τ ∧ τ ≠ ⊤`
  have hglobal : (∑' k, wf k) =
      ∑' k : {k // negJumpTime (motherPath 0 1 d) k ≠ ⊤}, wf k := by
    have hsupp : Function.support wf ⊆ {k | negJumpTime (motherPath 0 1 d) k ≠ ⊤} := by
      intro k hk
      by_contra htop
      exact hk (hzero_f k (not_ne_iff.mp htop))
    exact (tsum_subtype_eq_of_support_subset hsupp).symm
  have hsplit : (∑' k : {k // negJumpTime (motherPath 0 1 d) k ≠ ⊤}, wf k) =
      (∑' k : {k // negJumpTime (motherPath 0 1 d) k ≤ (t : ℝ≥0∞)}, wf k) +
      (∑' k : {k // (t : ℝ≥0∞) < negJumpTime (motherPath 0 1 d) k ∧
        negJumpTime (motherPath 0 1 d) k ≠ ⊤}, wf k) := by
    have hpart : ∀ k : {k // negJumpTime (motherPath 0 1 d) k ≠ ⊤},
        wf k = (if negJumpTime (motherPath 0 1 d) k ≤ (t : ℝ≥0∞) then wf k else 0) +
          (if (t : ℝ≥0∞) < negJumpTime (motherPath 0 1 d) k ∧
            negJumpTime (motherPath 0 1 d) k ≠ ⊤ then wf k else 0) := by
      intro k
      rcases lt_or_ge (negJumpTime (motherPath 0 1 d) k) (t : ℝ≥0∞) with hlt | hge
      · have hnot : ¬ ((t : ℝ≥0∞) < negJumpTime (motherPath 0 1 d) k ∧
            negJumpTime (motherPath 0 1 d) k ≠ ⊤) := fun h => hlt.not_gt h.1
        simp [le_of_lt hlt, hnot]
      · rcases eq_or_lt_of_le hge with heq | hgt
        · simp [heq]
        · have hnotle : ¬ (negJumpTime (motherPath 0 1 d) k ≤ (t : ℝ≥0∞)) := not_le.mpr hgt
          simp [hnotle, hgt, k.2]
    calc
      (∑' k : {k // negJumpTime (motherPath 0 1 d) k ≠ ⊤}, wf k)
          = ∑' k : {k // negJumpTime (motherPath 0 1 d) k ≠ ⊤},
              ((if negJumpTime (motherPath 0 1 d) k ≤ (t : ℝ≥0∞) then wf k else 0) +
                (if (t : ℝ≥0∞) < negJumpTime (motherPath 0 1 d) k ∧
                  negJumpTime (motherPath 0 1 d) k ≠ ⊤ then wf k else 0)) := by
            exact tsum_congr fun k => hpart k
      _ = (∑' k : {k // negJumpTime (motherPath 0 1 d) k ≠ ⊤},
              if negJumpTime (motherPath 0 1 d) k ≤ (t : ℝ≥0∞) then wf k else 0) +
            (∑' k : {k // negJumpTime (motherPath 0 1 d) k ≠ ⊤},
              if (t : ℝ≥0∞) < negJumpTime (motherPath 0 1 d) k ∧
                negJumpTime (motherPath 0 1 d) k ≠ ⊤ then wf k else 0) :=
            ENNReal.tsum_add
      _ = _ := by
            congr 1
            · symm
              erw [tsum_subtype {k | negJumpTime (motherPath 0 1 d) k ≠ ⊤}
                    (fun k => if negJumpTime (motherPath 0 1 d) k ≤ (t : ℝ≥0∞) then wf k else 0),
                  tsum_subtype {k | negJumpTime (motherPath 0 1 d) k ≤ (t : ℝ≥0∞)} wf]
              apply tsum_congr
              intro k
              by_cases hle : negJumpTime (motherPath 0 1 d) k ≤ (t : ℝ≥0∞)
              · have hne : negJumpTime (motherPath 0 1 d) k ≠ ⊤ :=
                  ne_top_of_le_ne_top ENNReal.coe_ne_top hle
                simp [hle, hne]
              · by_cases htop : negJumpTime (motherPath 0 1 d) k = ⊤ <;> simp [hle, htop]
            · symm
              erw [tsum_subtype {k | negJumpTime (motherPath 0 1 d) k ≠ ⊤}
                    (fun k => if (t : ℝ≥0∞) < negJumpTime (motherPath 0 1 d) k ∧
                      negJumpTime (motherPath 0 1 d) k ≠ ⊤ then wf k else 0),
                  tsum_subtype {k | (t : ℝ≥0∞) < negJumpTime (motherPath 0 1 d) k ∧
                    negJumpTime (motherPath 0 1 d) k ≠ ⊤} wf]
              apply tsum_congr
              intro k
              by_cases hq : (t : ℝ≥0∞) < negJumpTime (motherPath 0 1 d) k ∧
                  negJumpTime (motherPath 0 1 d) k ≠ ⊤
              · simp [hq]
              · by_cases htop : negJumpTime (motherPath 0 1 d) k = ⊤
                · simp [htop]
                · by_cases hlt : (t : ℝ≥0∞) < negJumpTime (motherPath 0 1 d) k <;> simp [htop, hlt]
  rw [← hpath]
  change (∑' k, wf k) = (∑' j, wg j) + (∑' j, wr j)
  rw [hglobal, hsplit, ← hpre, ← hpost]

end GrowthFragmentationArea.N7
