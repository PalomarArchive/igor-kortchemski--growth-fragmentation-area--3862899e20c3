/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N7Passage
public import GrowthFragmentationArea.Nodes.N8.StoppedPowers
public import GrowthFragmentationMartingales.Proofs.L23.WeightedMoments

/-! Independent marks transfer moment estimates from the stopped jump weights. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationArea.N8

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 (negJump_stop negJumpTime_ne_top_iff negJumpTime_of_rank negJump_zero negJumpSize_of_rank rank_eq_of_time_eq)
open GrowthFragmentationMartingales.N28 (markSumBefore measurable_markSumBefore)
open GrowthFragmentationMartingales.N17 (upperPassage windowDriver windowDriver_coe measurable_windowDriver)

theorem measurable_stopped_marks {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c : Characteristics} {f : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hf : IsDriver c f ζ ν) {Z : Ω → ℕ → ℝ} (hZ : Measurable Z)
    {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hcut : ∀ᵐ w ∂ν, passageAbove (f w) x < ⊤ ∧ f w (passageAbove (f w) x).toNNReal = x) :
    AEMeasurable (fun w => markedSum (expPath (f w)) q (Z w) (Iio (passageAbove (f w) x))) ν := by
  let L := N7.stoppedDriver ∘ N7.driverCut hf x
  have hL := N7.measurable_stoppedDriver.comp (N7.measurable_driverCut hf hx)
  refine ((N7.measurable_driverMarked q).comp (hL.prodMk hZ)).aemeasurable.congr ?_
  filter_upwards [hcut] with w hw
  exact (N7.driverMarked_eq_markedSum q hq (L w) (Z w)).trans
    (N7.markedSum_before_eq_stopped hf hx hw.1 hw.2 _).symm

theorem measurable_terminal_marks {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c : Characteristics} {f : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hf : IsDriver c f ζ ν) {Z : Ω → ℕ → ℝ} (hZ : Measurable Z)
    {q : ℝ} (hq : 0 < q) :
    Measurable (fun w => markedSum (expPath (f w)) q (Z w) univ) := by
  let D := GrowthFragmentationMartingales.N4.driverPath hf
  have he : (fun w => markedSum (expPath (f w)) q (Z w) univ) =
      fun w => N7.driverMarked q (D w, Z w) :=
    funext fun w => (N7.driverMarked_eq_markedSum q hq (D w) (Z w)).symm
  rw [he]
  exact (N7.measurable_driverMarked q).comp
    ((GrowthFragmentationMartingales.N4.measurable_driverPath hf).prodMk hZ)

private theorem rankedSum_le_jumpPowerSum (f : DLoc) {q : ℝ} (hq : 0 < q) :
    (∑' j, N7.driverWeights q f j) ≤ jumpPowerSum (expPath f.1) q ⊤ := by
  classical
  let X := expPath f.1
  let A : Set ℕ := {j | ∃ t, IsRankedNegJump X j t}
  let g (j : A) := j.2.choose
  have hg (j : A) : IsRankedNegJump X j.1 (g j) := j.2.choose_spec
  have hi : Function.Injective g := by
    intro i j h
    apply Subtype.ext
    apply rank_eq_of_time_eq (f := X) (negJumpTime_ne_top_iff.mpr i.2)
    rw [negJumpTime_of_rank (hg i), negJumpTime_of_rank (hg j), h]
  let b (s : ℝ≥0) : ℝ≥0∞ :=
    if 0 < s ∧ (s : ℝ≥0∞) ≤ ⊤ ∧ 0 < negJump X s then ENNReal.ofReal (negJump X s ^ q)
    else 0
  have hb (j : A) : N7.driverWeights q f j = b (g j) := by
    have hp : 0 < negJump X (g j) := (hg j).1
    have hs : 0 < g j := by
      by_contra! h
      rw [le_antisymm h zero_le, negJump_zero] at hp
      exact (lt_irrefl _ hp)
    simp [b, hs, hp, N7.driverWeights, negJumpSize_of_rank (hg j), X]
  calc
    _ = ∑' j : A, N7.driverWeights q f j := by
      rw [tsum_subtype A (N7.driverWeights q f)]
      apply tsum_congr
      intro j
      by_cases hj : j ∈ A
      · simp [hj]
      · simp [hj, N7.driverWeights, X, N20.negJumpSize_eq_zero_of_unranked hj,
          Real.zero_rpow hq.ne']
    _ = ∑' j : A, b (g j) := tsum_congr hb
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hi b

/-- Each stopped exponential jump is bounded by the exponential of the
passage level times the corresponding negative mark. -/
theorem sum_stopped_weights_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c : Characteristics} {f : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hf : IsDriver c f ζ ν) {q x : ℝ} (hq : 0 < q) (hx : 0 < x) {w : Ω}
    (hfin : passageAbove (f w) x < ⊤) :
    (∑' j, N7.driverWeights q (N7.stoppedDriver (N7.driverCut hf x w)) j) ≤
      ENNReal.ofReal (Real.exp (q * x)) *
        markSumBefore q (f w) (upperPassage x (f w)) := by
  classical
  let T := upperPassage x (f w)
  let t := T.toNNReal
  let L := N7.stoppedDriver (N7.driverCut hf x w)
  have heT : passageAbove (f w) x = T := passageAbove_eq_upperPassage (hf.zero w) hx
  have ht : (t : ℝ≥0∞) = T := ENNReal.coe_toNNReal (heT ▸ hfin.ne)
  have hstop : expPath L.1 = fun s => expPath (f w) (min s t) := by
    simp only [L, N7.stoppedDriver, N7.driverCut, heT]
    rfl
  have hcad : IsCadlag (fun s => expPath (f w) (min s t)) :=
    hstop ▸ L.2.continuous_comp Real.continuous_exp
  refine (rankedSum_le_jumpPowerSum L hq).trans ?_
  have hsum : jumpPowerSum (expPath L.1) q ⊤ = jumpPowerSum (expPath (f w)) q t := by
    rw [hstop]
    unfold jumpPowerSum
    apply tsum_congr
    intro s
    rw [negJump_stop hcad]
    by_cases hs : s ≤ t <;> simp [hs]
  rw [hsum]
  have hX : cellProcess 0 1 (f w) ⊤ = expPath (f w) := by
    funext s
    simpa [expPath] using C67.homogeneous_cellProcess (hf.cadlag w) zero_lt_one s
  rw [← hX, N5.jumpPowerSum_eq_driver (hf.cadlag w) zero_lt_one, Real.one_rpow,
    ENNReal.ofReal_one, one_mul, markSumBefore, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro s
  have hevent := C67.homogeneous_eventTime 1 (f w) s.1
  rw [hevent, ht]
  simp only [ENNReal.coe_lt_top, true_and]
  rcases lt_trichotomy (s.1 : ℝ≥0∞) T with hs | hs | hs
  · rw [ite_eq_left hs, ite_eq_left hs.le]
    gcongr
    exact N28.leftLim_le_of_le_upperPassage (hf.cadlag w) s.2.1 hs.le
  · simp [hs, N28.negativeMarkPower_upperPassage_eq_zero (hf.cadlag w) s.2.1 hs q]
  · simp [hs.not_ge]

/-- An independent sequence of marks multiplies the stopped weight moment
by at most the common moment of a mark. -/
theorem lintegral_stopped_marks_le {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A)
    {ν : Measure S} {c : Characteristics} {f : S → Path} {ζ : S → ℝ≥0∞}
    {Z : S → ℕ → ℝ} (h : IsAreaMarked c μ A f ζ Z ν)
    {q p x : ℝ} (hq : 0 < q) (hp : 1 ≤ p) (hx : 0 < x)
    (hcut : ∀ᵐ w ∂ν, passageAbove (f w) x < ⊤ ∧ f w (passageAbove (f w) x).toNNReal = x) :
    (∫⁻ w, markedSum (expPath (f w)) q (Z w) (Iio (passageAbove (f w) x)) ^ p ∂ν) ≤
      (∫⁻ w, ENNReal.ofReal (A w) ^ p ∂μ) * (ENNReal.ofReal (Real.exp (q * x))) ^ p *
        (∫⁻ w, markSumBefore q (f w) (upperPassage x (f w)) ^ p ∂ν) := by
  let hf := h.isDriver
  let _ := hf.isProbabilityMeasure
  let J (d : DLoc) := N7.stoppedDriver (d, (upperPassage x d.1).toNNReal)
  have hJ : Measurable J := N7.measurable_stoppedDriver.comp
    (measurable_id.prodMk ((N17.measurable_upperPassage measurable_const DLoc.measurable_eval
      (fun d => d.2)).ennreal_toNNReal))
  let D := GrowthFragmentationMartingales.N4.driverPath hf
  let L := J ∘ D
  have he (w : S) : L w = N7.stoppedDriver (N7.driverCut hf x w) := by
    simp only [L, J, D, Function.comp_apply, N7.driverCut,
      passageAbove_eq_upperPassage (hf.zero w) hx]
    rfl
  let a (j : ℕ) (w : S) := N7.driverWeights q (L w) j
  let b (j : ℕ) (w : S) := ENNReal.ofReal (Z w j)
  let M := ∫⁻ w, ENNReal.ofReal (A w) ^ p ∂μ
  have ha (j : ℕ) : Measurable (a j) :=
    (N7.measurable_driverWeights q j).comp
      (hJ.comp (GrowthFragmentationMartingales.N4.measurable_driverPath hf))
  have hb (j : ℕ) : Measurable (b j) :=
    ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).comp h.measurable_marks)
  have hM (j : ℕ) : (∫⁻ w, b j w ^ p ∂ν) = M := by
    let F (z : ℝ) := ENNReal.ofReal z ^ p
    have hF : Measurable F := ENNReal.measurable_ofReal.pow_const _
    change (∫⁻ w, F (((fun z : ℕ → ℝ => z j) ∘ Z) w) ∂ν) = _
    rw [← lintegral_map hF ((measurable_pi_apply j).comp h.measurable_marks),
      ← Measure.map_map (measurable_pi_apply j) h.measurable_marks,
      N7.isAreaMarked_map_marks_eq h hA]
    unfold N7.nodeMarkLaw
    rw [Measure.infinitePi_map_eval, lintegral_map hF hA]
  have hInd : IndepFun L Z ν := by
    have heD : (fun w => windowDriver (f w)) = D :=
      funext fun w => windowDriver_coe (D w)
    have hD := h.indepFun.symm.comp (measurable_windowDriver.comp measurable_fst) measurable_id
    have hi : IndepFun D Z ν := by simpa only [Function.comp_def, id_eq, heD] using hD
    exact hi.comp hJ measurable_id
  have hweighted : (∫⁻ w, (∑' j, a j w * b j w) ^ p ∂ν) ≤
      M * (∫⁻ w, (∑' j, a j w) ^ p ∂ν) := by
    rcases hp.eq_or_lt with heqp | hpgt
    · have hM₁ (j : ℕ) : (∫⁻ w, b j w ∂ν) = M := by simpa only [← heqp, ENNReal.rpow_one] using hM j
      simp only [← heqp, ENNReal.rpow_one]
      rw [lintegral_tsum (f := fun j w => a j w * b j w)
        (fun j => ((ha j).mul (hb j)).aemeasurable),
        lintegral_tsum (fun j => (ha j).aemeasurable), ← ENNReal.tsum_mul_left]
      apply le_of_eq
      apply tsum_congr
      intro j
      change (∫⁻ w, (a j * b j) w ∂ν) = _
      rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (ha j) (hb j)
        (hInd.comp (N7.measurable_driverWeights q j)
          (ENNReal.measurable_ofReal.comp (measurable_pi_apply j))), hM₁, mul_comm]
    · apply N19.lintegral_rpow_weighted_sum_le hpgt ha hb (fun j => (hM j).le)
      intro j
      exact hInd.comp (((Measurable.tsum (N7.measurable_driverWeights q)).pow_const _).mul
        (N7.measurable_driverWeights q j))
        (ENNReal.measurable_ofReal.comp (measurable_pi_apply j))
  calc
    _ = ∫⁻ w, (∑' j, a j w * b j w) ^ p ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hcut] with w hw
      congr 1
      rw [N7.markedSum_before_eq_stopped hf hx hw.1 hw.2,
        ← N7.driverMarked_eq_markedSum q hq, ← he]
      rfl
    _ ≤ M * (∫⁻ w, (∑' j, a j w) ^ p ∂ν) := hweighted
    _ ≤ _ := by
      rw [mul_assoc]
      refine mul_le_mul' le_rfl ?_
      have hme : Measurable (fun w => markSumBefore q (f w) (upperPassage x (f w))) :=
        (measurable_markSumBefore q).comp
        ((N17.measurable_upperPassage measurable_const hf.measurable hf.cadlag).prodMk
          (GrowthFragmentationMartingales.N4.measurable_driverPath hf))
      rw [← lintegral_const_mul _ (hme.pow_const p)]
      apply lintegral_mono_ae
      filter_upwards [hcut] with w hw
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hp)]
      have hs := sum_stopped_weights_le hf hq hx hw.1
      rw [← he w] at hs
      exact ENNReal.rpow_le_rpow hs (zero_le_one.trans hp)

end GrowthFragmentationArea.N8
