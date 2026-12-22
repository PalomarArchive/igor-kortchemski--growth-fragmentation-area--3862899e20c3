/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N9.HeightGrid

/-! # Ranked sums along vanishing height grids -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N9

open GrowthFragmentationMartingales GrowthFragmentationArea.N7
open GrowthFragmentationMartingales.N17 (upperPassage measurable_upperPassage)
open BGW.Skorokhod (DLoc)

noncomputable def gridPath (x : ℝ) (f : DLoc) : DLoc :=
  let k := gridIndex x (pathSup f.1)
  if k = 0 then f else DLoc.shift (upperPassage (k * x) f.1).toNNReal f

theorem measurable_gridPath (x : ℝ) : Measurable (gridPath x) := by
  let k (f : DLoc) := gridIndex x (pathSup f.1)
  have hk : Measurable k := (measurable_gridIndex x).comp
    (measurable_pathSup (fun f : DLoc => f.2) DLoc.measurable_eval)
  exact (measurable_id.ite (measurableSet_eq_fun hk measurable_const)
    (measurable_restartDriver.comp (measurable_id.prodMk
      (measurable_upperPassage ((((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hk).mul_const x)) DLoc.measurable_eval
        (fun f : DLoc => f.2)).ennreal_toNNReal)))

theorem gridPath_driverPath {X : Type} [MeasurableSpace X] {cm : Characteristics}
    {ν : Measure X} {η : X → Path} {ζ : X → ℝ≥0∞}
    (hη : IsDriver cm η ζ ν) {x : ℝ} (hx : 0 < x) (w : X) :
    gridPath x (GrowthFragmentationMartingales.N4.driverPath hη w) = gridDriver hη x w := by
  let k := gridIndex x (pathSup (η w))
  change (if k = 0 then _ else _) = (if k = 0 then _ else _)
  by_cases hk : k = 0
  · rw [ite_eq_left hk, ite_eq_left hk]
  · have ha : 0 < (k : ℝ) * x := by positivity
    rw [ite_eq_right hk, ite_eq_right hk]
    change DLoc.shift (upperPassage (k * x) (η w)).toNNReal
      (GrowthFragmentationMartingales.N4.driverPath hη w) =
        DLoc.shift (passageAbove (η w) (k * x)).toNNReal
          (GrowthFragmentationMartingales.N4.driverPath hη w)
    rw [passageAbove_eq_upperPassage (hη.zero w) ha]

noncomputable def supremumRanks (f : Path) (j : ℕ) : ℝ :=
  Real.exp (-pathSup f) * rankedVal (windowJump (expPath f) (Ici (supTime f))) j

theorem supremumRanks_nonneg (f : Path) (j : ℕ) : 0 ≤ supremumRanks f j :=
  mul_nonneg (Real.exp_pos _).le (rankedVal_nonneg (windowJump_nonneg _ _) _)

theorem supremumRanks_isLm {f : Path} {q : ℝ} (hq : 0 < q)
    (hf : jumpPowerSum (expPath f) q ⊤ ≠ ⊤) :
    IsLm q (supremumRanks f) := by
  refine ⟨supremumRanks_nonneg f, ?_⟩
  have hw := tsum_windowJump_ne_top hq hf (Ici (supTime f))
  have hs := tsum_rankedVal_eq_tsum (windowJump_nonneg (expPath f) (Ici (supTime f))) hq hw
  have hn := ENNReal.summable_toReal (ne_of_eq_of_ne hs hw)
  have hs' : Summable (fun j => rankedVal (windowJump (expPath f) (Ici (supTime f))) j ^ q) := by
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg
      (rankedVal_nonneg (windowJump_nonneg _ _) _) _)] using hn
  simp only [supremumRanks, Real.mul_rpow (Real.exp_pos _).le
    (rankedVal_nonneg (windowJump_nonneg _ _) _)]
  exact hs'.mul_left _

theorem weightedSum_supremumRanks (f : Path) {q : ℝ} (hq : 0 < q) (Z : Marks) :
    weightedSum q (supremumRanks f) Z =
      (ENNReal.ofReal (Real.exp (-(q * pathSup f))) *
        markedSum (expPath f) q Z (Ici (supTime f))).toReal := by
  rw [weightedSum, markedSum_eq_weightedMarks _ hq, weightedMarks, ← ENNReal.tsum_mul_left]
  congr 1
  apply tsum_congr
  intro j
  rw [supremumRanks, Real.mul_rpow (Real.exp_pos _).le
    (rankedVal_nonneg (windowJump_nonneg _ _) _), ← Real.exp_mul,
    ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  congr 3
  ring

private theorem grid_levels_tendsto {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hxl : Tendsto x atTop (𝓝 0)) {S : ℝ} (hS : 0 < S) :
    Tendsto (fun n => (gridIndex (x n) S : ℝ) * x n) atTop (𝓝 S) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := S)).sub hxl) tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · have h := ((gridIndex_eq_iff (hx n) hS).mp rfl).2
    exact sub_le_iff_le_add.mpr h
  · exact ((gridIndex_eq_iff (hx n) hS).mp rfl).1.le

theorem gridPath_limits {f : DLoc} {q : ℝ} (hq : 0 < q)
    (hb : BddAbove (range f.1)) (hS : 0 < pathSup f.1)
    (hv : supTime f.1 ≠ ⊤) (hf : jumpPowerSum (expPath f.1) q ⊤ ≠ ⊤)
    {x : ℕ → ℝ} (hx : ∀ n, 0 < x n) (hxl : Tendsto x atTop (𝓝 0))
    (hhit : ∀ n k : ℕ, 0 < k →
      let a := (k : ℝ) * x n
      upperPassage a f.1 < ⊤ → f.1 (upperPassage a f.1).toNNReal = a) :
    (∀ j, Tendsto (fun n => negJumpSize (expPath (gridPath (x n) f).1) j) atTop
      (𝓝 (supremumRanks f.1 j))) ∧
    ∀ Z : Marks, markedSum (expPath f.1) q Z univ ≠ ⊤ →
      Tendsto (fun n => (driverMarked q (gridPath (x n) f, Z)).toReal) atTop
        (𝓝 (weightedSum q (supremumRanks f.1) Z)) := by
  let k (n : ℕ) := gridIndex (x n) (pathSup f.1)
  let a (n : ℕ) : ℝ := k n * x n
  let τ (n : ℕ) := upperPassage (a n) f.1
  have hlt (n : ℕ) : a n < pathSup f.1 := ((gridIndex_eq_iff (hx n) hS).mp rfl).1
  have ha := grid_levels_tendsto hx hxl hS
  have ht := tendsto_upperPassage_supTime hb hlt ha
  have htfin (n : ℕ) : τ n < ⊤ := (upperPassage_lt_top_iff_lt_sup hb _).mpr (hlt n)
  have hk : ∀ᶠ n in atTop, 0 < k n := by
    filter_upwards [ha.eventually (Ioi_mem_nhds hS)] with n hn
    by_contra! h
    have hz : k n = 0 := Nat.eq_zero_of_le_zero h
    change 0 < a n at hn
    simp [a, hz] at hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp hk
  let t (n : ℕ) := (τ (n + N)).toNNReal
  let v := (supTime f.1).toNNReal
  have hcoe (n : ℕ) : (t n : ℝ≥0∞) = τ (n + N) := ENNReal.coe_toNNReal (htfin _).ne
  have hvcoe : (v : ℝ≥0∞) = supTime f.1 := ENNReal.coe_toNNReal hv
  have htl : Tendsto t atTop (𝓝 v) :=
    (ENNReal.tendsto_toNNReal hv).comp (ht.comp (tendsto_add_atTop_nat N))
  have hh (n : ℕ) : f.1 (t n) = a (n + N) := hhit _ _ (hN _ (Nat.le_add_left _ _)) (htfin _)
  have htv (n : ℕ) : t n < v := by
    obtain ⟨m, hm⟩ := ((ha.comp (tendsto_add_atTop_nat N)).eventually
      (Ioi_mem_nhds (hlt (n + N)))).exists
    have hτ : τ (n + N) ≤ τ (m + N) :=
      GrowthFragmentationMartingales.N17.upperPassage_mono f.1 hm.le
    have hne : τ (n + N) ≠ τ (m + N) := by
      intro he
      have he' : t n = t m := congrArg ENNReal.toNNReal he
      exact hm.ne ((hh n).symm.trans ((congrArg f.1 he').trans (hh m)))
    apply ENNReal.coe_lt_coe.mp
    rw [hcoe, hvcoe]
    exact (hτ.lt_of_ne hne).trans_le (upperPassage_le_supTime hb (hlt (m + N)))
  have hpath (n : ℕ) : gridPath (x (n + N)) f = DLoc.shift (t n) f := by
    change (if k (n + N) = 0 then _ else _) = _
    rw [ite_eq_right (hN _ (Nat.le_add_left _ _)).ne']
  have hscale : Tendsto (fun n => Real.exp (-(a (n + N)))) atTop
      (𝓝 (Real.exp (-pathSup f.1))) := (ha.comp (tendsto_add_atTop_nat N)).neg.rexp
  constructor
  · intro j
    apply (tendsto_add_atTop_iff_nat N).mp
    have h := hscale.mul (rankedVal_windowJump_tendsto hq hf htl htv j)
    rw [supremumRanks, ← hvcoe]
    refine h.congr (fun n => ?_)
    rw [hpath, rankedVal_window_restart, hh, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  · intro Z hZ
    apply (tendsto_add_atTop_iff_nat N).mp
    have hscale' : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(a (n + N) * q)))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-(pathSup f.1 * q))))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (((ha.comp (tendsto_add_atTop_nat N)).mul_const q).neg.rexp)
    have hconv := tendsto_markedSum_window hq hf hZ htl htv
    have hfin : markedSum (expPath f.1) q Z (Ici (v : ℝ≥0∞)) ≠ ⊤ :=
      ne_top_of_le_ne_top hZ (markedSum_le_univ hq hf Z _)
    have hmul := ENNReal.Tendsto.mul hscale' (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      hconv (Or.inr ENNReal.ofReal_ne_top)
    have hreal := (ENNReal.continuousAt_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).tendsto.comp hmul
    rw [weightedSum_supremumRanks f.1 hq, ← hvcoe, mul_comm q]
    refine hreal.congr (fun n => ?_)
    change (ENNReal.ofReal (Real.exp (-(a (n + N) * q))) *
      markedSum (expPath f.1) q Z (Ioi (t n : ℝ≥0∞))).toReal = _
    rw [hpath, markedSum_window_restart f (t n) hq, hh, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_mul]

end GrowthFragmentationArea.N9
