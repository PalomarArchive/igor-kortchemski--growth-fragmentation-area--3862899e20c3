/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N9.GridLimit
public import GrowthFragmentationArea.Nodes.N11Series
public import Mathlib.MeasureTheory.Integral.Indicator

/-! # The conditional tail at a small supremum -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N9

open GrowthFragmentationMartingales GrowthFragmentationArea.N7
open GrowthFragmentationMartingales.N17 (upperPassage)
open BGW.Skorokhod (DLoc)

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {c cm cp : Characteristics} {q p α : ℝ} {μ : Measure Ω} {ν : Measure X} {νp : Measure Y}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
  {η : X → Path} {ηp : Y → Path} {ζm : X → ℝ≥0∞} {ζp : Y → ℝ≥0∞}
  {Z : X → Marks}

theorem ae_gridPath_limits (h : IsStanding c q p) (hcm : cm.IsShiftOf c q)
    (hη : IsDriver cm η ζm ν) {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hxl : Tendsto x atTop (𝓝 0)) :
    let D := GrowthFragmentationMartingales.N4.driverPath hη
    ∀ᵐ w ∂ν,
      (∀ j, Tendsto (fun n => negJumpSize (expPath (gridPath (x n) (D w)).1) j) atTop
        (𝓝 (supremumRanks (η w) j))) ∧
      ∀ Z : Marks, markedSum (expPath (η w)) q Z univ ≠ ⊤ →
        Tendsto (fun n => (driverMarked q (gridPath (x n) (D w), Z)).toReal) atTop
          (𝓝 (weightedSum q (supremumRanks (η w)) Z)) := by
  intro D
  have hh (n k : ℕ) : ∀ᵐ w ∂ν, 0 < k →
      let a := (k : ℝ) * x n
      upperPassage a (η w) < ⊤ → η w (upperPassage a (η w)).toNNReal = a := by
    by_cases hk : 0 < k
    · have ha : 0 < (k : ℝ) * x n := mul_pos (Nat.cast_pos.mpr hk) (hx n)
      exact (h.ae_eq_at_passageAbove_lower hcm hη ha).mono fun w hw _ => by
        simpa only [passageAbove_eq_upperPassage (hη.zero w) ha] using hw
    · exact .of_forall fun _ h => (hk h).elim
  have hhit := ae_all_iff.mpr (fun n => ae_all_iff.mpr (hh n))
  filter_upwards [ae_lower_path h hcm hη, ae_pathSup_pos h hcm hη, hhit] with w hw hs hc
  exact gridPath_limits (f := D w) h.pos hw.1 hs hw.2.1 hw.2.2 hx hxl (hc · ·)

noncomputable def heightMesh (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem heightMesh_pos (n : ℕ) : 0 < heightMesh n := by unfold heightMesh; positivity

private theorem tendsto_mesh : Tendsto heightMesh atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)

noncomputable def measurableSupremumRanks (f : DLoc) (j : ℕ) : ℝ :=
  (liminf (fun n => ENNReal.ofReal (negJumpSize (expPath (gridPath (heightMesh n) f).1) j)) atTop).toReal

theorem measurable_measurableSupremumRanks : Measurable measurableSupremumRanks := by
  apply measurable_pi_iff.mpr
  intro j
  have hh (n : ℕ) : Measurable (fun f : DLoc =>
      ENNReal.ofReal (negJumpSize (expPath (gridPath (heightMesh n) f).1) j)) :=
    ((measurable_expPath_negJumpSize j).comp (measurable_gridPath (heightMesh n))).ennreal_ofReal
  exact (Measurable.liminf hh).ennreal_toReal

theorem ae_measurableSupremumRanks_eq (h : IsStanding c q p) (hm : cm.IsShiftOf c q)
    (hη : IsDriver cm η ζm ν) :
    ∀ᵐ w ∂ν, measurableSupremumRanks (GrowthFragmentationMartingales.N4.driverPath hη w) =
      supremumRanks (η w) := by
  filter_upwards [ae_gridPath_limits h hm hη heightMesh_pos tendsto_mesh] with w hw
  funext j
  unfold measurableSupremumRanks
  have hh : Tendsto (fun n => ENNReal.ofReal
      (negJumpSize (expPath (gridPath (heightMesh n)
        (GrowthFragmentationMartingales.N4.driverPath hη w)).1) j)) atTop
      (𝓝 (ENNReal.ofReal (supremumRanks (η w) j))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (hw.1 j)
  rw [hh.liminf_eq, ENNReal.toReal_ofReal (supremumRanks_nonneg _ _)]

private theorem measurable_weightedSum_joint (q : ℝ) :
    Measurable (fun u : Marks × Marks => weightedSum q u.1 u.2) :=
  (measurable_weightedMarks (fun j => (((measurable_pi_apply j).comp measurable_fst).pow_const q)
    |> Measurable.ennreal_ofReal) measurable_snd).ennreal_toReal

theorem ae_markedSum_univ_ne_top (h : IsStanding c q p) (hm : cm.IsShiftOf c q)
    (hξ : IsCellDriving c ξ ζ μ)
    (hZ : IsAreaMarked cm μ (fun w => area α 1 q (ξ w) (ζ w)) η ζm Z ν) :
    ∀ᵐ w ∂ν, markedSum (expPath (η w)) q (Z w) univ ≠ ⊤ := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let A (w : Ω) := area α 1 q (ξ w) (ζ w)
  let D := GrowthFragmentationMartingales.N4.driverPath hZ.isDriver
  have hA : Measurable A := measurable_area hξ
  let ρ := μ.map A
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr ‹_›
  have hD := GrowthFragmentationMartingales.N4.measurable_driverPath hZ.isDriver
  have hs : ∀ᵐ f ∂ν.map D, (∑' j, driverWeights q f j) ≠ ⊤ := by
    apply (ae_map_iff (f := D) hD.aemeasurable
      (p := fun f => (∑' j, driverWeights q f j) ≠ ⊤) ?_).mpr
    · filter_upwards [ae_lower_path h hm hZ.isDriver] with w hw
      exact sum_negJumpSize_rpow_ne_top_of_jumpPowerSum h.pos hw.2.2
    · exact (measurableSet_eq_fun
        (Measurable.tsum (fun j => measurable_driverWeights q j)) measurable_const).compl
  have hint : (∫⁻ z, ENNReal.ofReal z ∂ρ) ≠ ⊤ := by
    rw [lintegral_map ENNReal.measurable_ofReal hA]
    have he : (∫⁻ w, ENNReal.ofReal (A w) ∂μ) = ∫⁻ w, genLimit α 1 (ξ w) (ζ w) q ∂μ :=
      lintegral_congr_ae ((h.ae_genLimit_lt_top hξ).mono fun _ hw => ENNReal.ofReal_toReal hw.ne)
    rw [he, h.lintegral_genLimit hξ]
    exact ENNReal.one_ne_top
  have hfinite := ae_weightedMarks_ne_top hint (measurable_driverWeights q) hs
  rw [← map_driver_marks hZ hA] at hfinite
  have hm' : ∀ᵐ w ∂ν, driverMarked q (D w, Z w) ≠ ⊤ :=
    ae_of_ae_map (hD.prodMk hZ.measurable_marks).aemeasurable hfinite
  filter_upwards [hm'] with w hw
  rwa [driverMarked_eq_markedSum q h.pos (D w) (Z w)] at hw

private theorem iid_weightedSum_ae_ne (h : IsStanding c q p) (hξ : IsCellDriving c ξ ζ μ)
    (x : Marks) (hL : IsLm q x) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ z ∂iidMarks (μ.map (fun w => area α 1 q (ξ w) (ζ w))), weightedSum q x z ≠ r := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let A (w : Ω) := area α 1 q (ξ w) (ζ w)
  let Q := iidMarks (μ.map A)
  change ∀ᵐ z ∂Q, weightedSum q x z ≠ r
  by_cases hx : x = 0
  · exact .of_forall fun z => by
      simp [weightedSum, hx, Real.zero_rpow h.pos.ne', hr.ne]
  have hA : Measurable A := measurable_area hξ
  have hmk : Measurable (fun z : Marks => (x, z)) := measurable_const.prodMk measurable_id
  have hW : Measurable (weightedSum q x) := by
    have hc := (measurable_weightedSum_joint q).comp hmk
    exact hc
  have hlaw : Q.map (weightedSum q x) = weightedLaw μ A q x := by
    let B (w : ℕ → Ω) (j : ℕ) := A (w j)
    have hB : Measurable B := measurable_pi_iff.mpr fun j => hA.comp (measurable_pi_apply j)
    have hPi : (Measure.infinitePi fun _ : ℕ => μ).map B = Q :=
      Measure.infinitePi_map_pi (fun _ : ℕ => μ) (f := fun _ (w : Ω) => A w) (fun _ => hA)
    rw [← hPi, Measure.map_map hW hB]
    rfl
  have hden : weightedLaw μ A q x = volume.withDensity
      (fun r => ENNReal.ofReal (weightedDensity α q μ ξ ζ x r)) :=
    (lemma3_5_proof c q p α h Ω μ ξ ζ hξ x hL hx).1
  have hz : (Q.map (weightedSum q x)) {r} = 0 := by
    rw [hlaw, hden,
      withDensity_apply _ (measurableSet_singleton _)]
    simp
  rw [Measure.map_apply hW (measurableSet_singleton _)] at hz
  rw [ae_iff]
  have he : {z | ¬ weightedSum q x z ≠ r} = weightedSum q x ⁻¹' {r} := by
    ext z
    simp
  rwa [he]

-- The proof disintegrates the weighted sum over the path and then applies Lemma 3.5.
private theorem weightedSum_supremum_no_atom (h : IsStanding c q p) (hm : cm.IsShiftOf c q)
    (hξ : IsCellDriving c ξ ζ μ)
    (hZ : IsAreaMarked cm μ (fun w => area α 1 q (ξ w) (ζ w)) η ζm Z ν)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ w ∂ν, weightedSum q (supremumRanks (η w)) (Z w) ≠ r := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let A (w : Ω) := area α 1 q (ξ w) (ζ w)
  let D := GrowthFragmentationMartingales.N4.driverPath hZ.isDriver
  have hA : Measurable A := measurable_area hξ
  have hD := GrowthFragmentationMartingales.N4.measurable_driverPath hZ.isDriver
  let ρ := μ.map A
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr ‹_›
  let Q := iidMarks ρ
  let : IsProbabilityMeasure Q := by unfold Q iidMarks; infer_instance
  let u := measurableSupremumRanks
  have hu := measurable_measurableSupremumRanks
  have hfin : ∀ᵐ f ∂ν.map D, (∑' j, ENNReal.ofReal (u f j ^ q)) ≠ ⊤ := by
    apply (ae_map_iff (f := D) hD.aemeasurable
      (p := fun f => (∑' j, ENNReal.ofReal (u f j ^ q)) ≠ ⊤) ?_).mpr
    · filter_upwards [ae_lower_path h hm hZ.isDriver, ae_measurableSupremumRanks_eq h hm hZ.isDriver]
        with w hw he
      rw [show u (D w) = supremumRanks (η w) from he]
      exact (supremumRanks_isLm h.pos hw.2.2).2.tsum_ofReal_ne_top
    · exact (measurableSet_eq_fun
        (Measurable.tsum fun j => (((measurable_pi_apply j).comp hu).pow_const q).ennreal_ofReal)
          measurable_const).compl
  let F (v : DLoc × Marks) := weightedSum q (u v.1) v.2
  have hpair : Measurable (fun v : DLoc × Marks => (u v.1, v.2)) :=
    (hu.comp measurable_fst).prodMk measurable_snd
  have hF : Measurable F := by
    have hc := (measurable_weightedSum_joint q).comp hpair
    exact hc
  have he : ∀ᵐ v ∂(ν.map D).prod Q, F v ≠ r := by
    have hset : MeasurableSet {v | F v ≠ r} := (measurableSet_eq_fun hF measurable_const).compl
    apply (Measure.ae_prod_iff_ae_ae (p := fun v => F v ≠ r) hset).mpr
    filter_upwards [hfin] with f hf
    let x := u f
    have hx0 (j : ℕ) : 0 ≤ x j := ENNReal.toReal_nonneg
    have hL : IsLm q x := by
      refine ⟨hx0, ?_⟩
      simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (hx0 _) _)] using
        ENNReal.summable_toReal (f := fun j => ENNReal.ofReal (x j ^ q)) hf
    exact iid_weightedSum_ae_ne h hξ x hL hr
  have hlaw : ν.map (fun w => (D w, Z w)) = (ν.map D).prod Q := map_driver_marks hZ hA
  rw [← hlaw] at he
  have he' : ∀ᵐ w ∂ν, F (D w, Z w) ≠ r :=
    ae_of_ae_map (hD.prodMk hZ.measurable_marks).aemeasurable he
  filter_upwards [he',
    ae_measurableSupremumRanks_eq h hm hZ.isDriver] with w hw he'
  change weightedSum q (u (D w)) (Z w) ≠ r at hw
  rwa [show u (D w) = supremumRanks (η w) from he'] at hw

private theorem grid_tail_measureReal {A : Ω → ℝ} (h : IsStanding c q p)
    (hcm : cm.IsShiftOf c q) (hcp : cp.IsShiftOf c p) (hA : Measurable A)
    (hm : IsAreaMarked cm μ A η ζm Z ν) [IsProbabilityMeasure μ]
    (hp : IsDriver cp ηp ζp νp) {x : ℝ} (hx : 0 < x) (r : ℝ) :
    let D := GrowthFragmentationMartingales.N4.driverPath hm.isDriver
    (ν {w | r < (driverMarked q (gridPath x (D w), Z w)).toReal}).toReal =
      (ν {w | r < (markedSum (expPath (η w)) q (Z w) univ).toReal ∧ pathSup (η w) ≤ x}).toReal /
        (ν {w | pathSup (η w) ≤ x}).toReal := by
  intro D
  let T : Set (DLoc × Marks) := {v | r < (driverMarked q v).toReal}
  have hT : MeasurableSet T :=
    measurableSet_lt measurable_const (measurable_driverMarked q).ennreal_toReal
  have he := measure_gridDriver_conditional h hcm hcp hm hp hA hx hT
  have hs : 0 < (ν {w | pathSup (η w) ≤ x}).toReal := by
    have hlt : Real.exp (-(x * (p - q))) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hx (sub_pos.mpr h.lt)))
    rw [measure_le_pathSup h hcm hm.isDriver hx,
      ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hlt.le) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact sub_pos.mpr hlt
  have hh := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul] at hh
  apply (eq_div_iff hs.ne').mpr
  change (ν {w | r < (driverMarked q (gridPath x (D w), Z w)).toReal}).toReal * _ = _
  simp_rw [show ∀ w, gridPath x (D w) = gridDriver hm.isDriver x w from
    gridPath_driverPath hm.isDriver hx]
  have hsum (w : X) :
      driverMarked q (D w, Z w) = markedSum (expPath (η w)) q (Z w) univ :=
    driverMarked_eq_markedSum q h.pos _ _
  change (ν {w | (gridDriver hm.isDriver x w, Z w) ∈ T}).toReal * _ = _
  rw [hh]
  simp only [T, ← hsum, D]
  rfl

private theorem tendsto_measure_tail_of_ae {V : Type*} [MeasurableSpace V]
    {m : Measure V} [IsFiniteMeasure m] {R : ℕ → V → ℝ} {Q : V → ℝ} {r : ℝ}
    (hR : ∀ n, Measurable (R n)) (hQ : Measurable Q)
    (hlim : ∀ᵐ w ∂m, Tendsto (fun n => R n w) atTop (𝓝 (Q w)))
    (hne : ∀ᵐ w ∂m, Q w ≠ r) :
    Tendsto (fun n => (m {w | r < R n w}).toReal) atTop (𝓝 (m {w | r < Q w}).toReal) := by
  let B : Set V := {w | r < Q w}
  let A (n : ℕ) : Set V := {w | r < R n w}
  have hh : Tendsto (fun n => m (A n)) atTop (𝓝 (m B)) := by
    have hB : MeasurableSet B := measurableSet_lt measurable_const hQ
    have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_lt measurable_const (hR n)
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hB hA
    filter_upwards [hlim, hne] with w hw hn
    rcases lt_or_gt_of_ne hn with hlow | hhigh
    · filter_upwards [hw.eventually (Iio_mem_nhds hlow)] with n hn'
      exact iff_of_false (not_lt_of_ge hn'.le) (not_lt_of_ge hlow.le)
    · filter_upwards [hw.eventually (Ioi_mem_nhds hhigh)] with n hn'
      exact iff_of_true hn' hhigh
  exact (ENNReal.continuousAt_toReal (measure_ne_top m B)).tendsto.comp hh

-- The proof combines the grid laws with almost-sure and measure convergence.
theorem conditionalTail_limit (h : IsStanding c q p) (hcm : cm.IsShiftOf c q)
    (hcp : cp.IsShiftOf c p) (hξ : IsCellDriving c ξ ζ μ)
    (hm : IsAreaMarked cm μ (fun w => area α 1 q (ξ w) (ζ w)) η ζm Z ν)
    (hp : IsDriver cp ηp ζp νp) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ =>
      (ν {w | r < (markedSum (expPath (η w)) q (Z w) univ).toReal ∧ pathSup (η w) ≤ x}).toReal /
        (ν {w | pathSup (η w) ≤ x}).toReal) (𝓝[>] 0)
      (𝓝 (ν {w | r < weightedSum q (supremumRanks (η w)) (Z w)}).toReal) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let : IsProbabilityMeasure ν := hm.isDriver.isProbabilityMeasure
  let D := GrowthFragmentationMartingales.N4.driverPath hm.isDriver
  let T : Set (DLoc × Marks) := {v | r < (driverMarked q v).toReal}
  let U (x : ℝ) : Set X := {w | (gridPath x (D w), Z w) ∈ T}
  let V : Set X := {w | r < weightedSum q (measurableSupremumRanks (D w)) (Z w)}
  have hD := GrowthFragmentationMartingales.N4.measurable_driverPath hm.isDriver
  have heV : ν V = ν {w | r < weightedSum q (supremumRanks (η w)) (Z w)} := by
    apply measure_congr
    filter_upwards [ae_measurableSupremumRanks_eq h hcm hm.isDriver] with w hw
    apply propext
    change (r < weightedSum q (measurableSupremumRanks (D w)) (Z w)) ↔ _
    rw [show measurableSupremumRanks (D w) = supremumRanks (η w) from hw]
  have heU (x : ℝ) (hx : 0 < x) :
      (ν (U x)).toReal =
      (ν {w | r < (markedSum (expPath (η w)) q (Z w) univ).toReal ∧ pathSup (η w) ≤ x}).toReal /
        (ν {w | pathSup (η w) ≤ x}).toReal :=
    grid_tail_measureReal h hcm hcp (measurable_area hξ) hm hp hx r
  rw [← heV]
  suffices hh : Tendsto (fun x => (ν (U x)).toReal) (𝓝[>] (0 : ℝ)) (𝓝 (ν V).toReal) by
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
    exact heU x hx
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro x hx'
  have hp' : ∀ᶠ n in atTop, 0 < x n := hx'.eventually self_mem_nhdsWithin
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp'
  apply (tendsto_add_atTop_iff_nat N).mp
  have hx (n : ℕ) : 0 < x (n + N) := hN _ (Nat.le_add_left _ _)
  have hxl := (hx'.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)
  let R (n : ℕ) (w : X) := (driverMarked q (gridPath (x (n + N)) (D w), Z w)).toReal
  let Q (w : X) := weightedSum q (measurableSupremumRanks (D w)) (Z w)
  have hR (n : ℕ) : Measurable (R n) := ((measurable_driverMarked q).comp
    (((measurable_gridPath (x (n + N))).comp hD).prodMk hm.measurable_marks)).ennreal_toReal
  have hQ : Measurable Q := by
    have hc := (measurable_weightedSum_joint q).comp
      ((measurable_measurableSupremumRanks.comp hD).prodMk hm.measurable_marks)
    exact hc
  have hlim : ∀ᵐ w ∂ν, Tendsto (fun n => R n w) atTop (𝓝 (Q w)) := by
    filter_upwards [ae_gridPath_limits h hcm hm.isDriver hx hxl,
      ae_markedSum_univ_ne_top h hcm hξ hm,
      ae_measurableSupremumRanks_eq h hcm hm.isDriver] with w hw hf he
    have hqw : Q w = weightedSum q (supremumRanks (η w)) (Z w) := congrArg
      (fun a => weightedSum q a (Z w)) he
    rw [hqw]
    exact hw.2 (Z w) hf
  have hne : ∀ᵐ w ∂ν, Q w ≠ r := by
    filter_upwards [weightedSum_supremum_no_atom h hcm hξ hm hr,
      ae_measurableSupremumRanks_eq h hcm hm.isDriver] with w hw he
    change weightedSum q (measurableSupremumRanks (D w)) (Z w) ≠ r
    rwa [he]
  exact tendsto_measure_tail_of_ae hR hQ hlim hne

end GrowthFragmentationArea.N9
