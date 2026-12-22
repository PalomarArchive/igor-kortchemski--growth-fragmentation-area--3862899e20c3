/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N6.DriverDecay
public import GrowthFragmentationArea.Nodes.N6.MarkedLaw
public import GrowthFragmentationMartingales.Proofs.Jumps.Compensation

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump jumpMeasure lintegral_jumpMeasure measurable_jumpMeasure)

namespace GrowthFragmentationArea.N6

open GrowthFragmentationMartingales N5

theorem exists_negative_shift_exponent {c cm : Characteristics} {q p : ℝ}
    (h : IsStanding c q p) (hshift : cm.IsShiftOf c q) :
    ∃ r : ℝ, 0 < r ∧ cm.Psi r < 0 := by
  obtain ⟨s, hs, hk⟩ := N26.exists_subcritical_power h.isAdmissible.2 h.lt
  have hrs : 0 < s - q := sub_pos.mpr ((le_max_right 0 q).trans_lt hs.1)
  exact ⟨s - q, hrs, by rwa [hshift _ hrs.le, sub_add_cancel]⟩

private theorem negativeMoment_tilt_le {c cm : Characteristics} {q p : ℝ}
    (h : IsStanding c q p) (hlevy : cm.levy = tiltedLevy c q) :
    N2Shift.negativeMoment cm q ≠ ⊤ := by
  let k := N2Shift.negativeMoment c q
  have hk : k ≠ ⊤ := N2Shift.negativeMoment_ne_top_of_kappa_ne_top
    (by rw [h.kappa_lower]; exact EReal.zero_ne_top)
  let W (z : ℝ) := ENNReal.ofReal (Real.exp (q * z))
  let J (z : ℝ) := Real.log (1 - Real.exp z)
  have hW : Measurable W := by fun_prop
  have hJ : Measurable J := by fun_prop
  rw [← lintegral_negativeMarkPower, hlevy, tiltedLevy,
    lintegral_withDensity_eq_lintegral_mul _ hW (measurable_negativeMarkPower q),
    lintegral_add_measure,
    lintegral_map (hW.mul (measurable_negativeMarkPower q)) hJ]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hk, hk⟩) (add_le_add ?_ ?_)
  · dsimp only [k]
    rw [← lintegral_negativeMarkPower]
    apply lintegral_mono
    intro z
    by_cases hz : z < 0
    · have hle : W z ≤ 1 := by
        apply ENNReal.ofReal_le_one.mpr
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos h.pos.le hz.le)
      exact (mul_le_mul' hle le_rfl).trans_eq (one_mul _)
    · simp [negativeMarkPower, hz]
  · change (∫⁻ z in Iio (0 : ℝ), W (J z) * negativeMarkPower q (J z) ∂c.levy) ≤ k
    unfold k N2Shift.negativeMoment
    refine setLIntegral_mono' measurableSet_Iio fun z hz => ?_
    have hz' : 0 < 1 - Real.exp z := sub_pos.mpr (Real.exp_lt_one_iff.mpr hz)
    have hJexp : Real.exp (J z) = 1 - Real.exp z := Real.exp_log hz'
    have hWJ : W (J z) = ENNReal.ofReal ((1 - Real.exp z) ^ q) := by
      dsimp [W, J]
      rw [Real.rpow_def_of_pos hz', mul_comm]
    have hle : negativeMarkPower q (J z) ≤ 1 := by
      unfold negativeMarkPower
      split_ifs
      · apply ENNReal.ofReal_le_one.mpr
        rw [hJexp, sub_sub_cancel]
        exact Real.rpow_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hz.le) h.pos.le
      · exact zero_le_one
    rw [hWJ]
    exact (mul_le_mul' le_rfl hle).trans_eq (mul_one _)

private theorem ae_driverJumpPowerSum_finite_of_decay {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (h : IsDriver c ξ ζ μ) {q b : ℝ} (hq : 0 < q) (hb : 0 < b)
    (hneg : N2Shift.negativeMoment c q ≠ ⊤)
    (hdec : ∀ᵐ w ∂μ, ∃ C : ℝ, ∀ t : ℝ≥0, ξ w t ≤ C - b * t) :
    ∀ᵐ w ∂μ, driverJumpPowerSum q (ξ w) (ζ w) ⊤ ≠ ⊤ := by
  let := h.isProbabilityMeasure
  let E (t : ℝ≥0) := ENNReal.ofReal (Real.exp (t * (-(q * b))))
  let H (z : ℝ≥0 × ℝ × ℝ) := E z.1 * negativeMarkPower q z.2.2
  have hE : Measurable E := by fun_prop
  have hH : Measurable H := (hE.comp measurable_fst).mul
    ((measurable_negativeMarkPower q).comp measurable_snd.snd)
  let D (w : Ω) : ℝ≥0∞ := ∫⁻ z, H z ∂jumpMeasure (N4.driverPath h w)
  have hD : Measurable D :=
    (Measure.measurable_lintegral hH).comp (measurable_jumpMeasure.comp (N4.measurable_driverPath h))
  have hEq (w : Ω) : D w = ∑' s : jumpTimes (ξ w),
      E s.1 * negativeMarkPower q (signedJump (ξ w) s.1) :=
    lintegral_jumpMeasure _ hH
  have hint : ∫⁻ w, D w ∂μ ≠ ⊤ := by
    simp_rw [hEq]
    rw [← show (∫⁻ w, ∑' s : jumpTimes (ξ w),
      H (s.1, Function.leftLim (ξ w) s.1, signedJump (ξ w) s.1) ∂μ) = _ from rfl,
      N4.compensation h hH]
    have hinner (s : ℝ≥0) (w : Ω) :
        (∫⁻ z, H (s, ξ w s, z) ∂c.levy) = E s * N2Shift.negativeMoment c q := by
      change (∫⁻ z, E s * negativeMarkPower q z ∂c.levy) = _
      rw [lintegral_const_mul _ (measurable_negativeMarkPower q), lintegral_negativeMarkPower]
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
    rw [lintegral_mul_const _ hE, lintegral_lebNN_exp (neg_neg_of_pos (mul_pos hq hb))]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hneg
  filter_upwards [hdec, ae_lt_top hD hint] with w hw hd
  obtain ⟨C, hC⟩ := hw
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.exp (q * C))) hd.ne) ?_
  rw [hEq, ← ENNReal.tsum_mul_left]
  unfold driverJumpPowerSum
  apply ENNReal.tsum_le_tsum
  intro s
  split_ifs
  · have hsl : 0 < s.1 := s.2.1
    have hl : Function.leftLim (ξ w) s.1 ≤ C - b * (s.1 : ℝ) := by
      have : NeBot (𝓝[<] s.1) := nhdsLT_neBot_of_exists_lt ⟨0, hsl⟩
      have hcont : Continuous (fun t : ℝ≥0 => C - b * (t : ℝ)) := by fun_prop
      exact le_of_tendsto_of_tendsto ((h.cadlag w).tendsto_nhdsLT_leftLim s.1)
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Eventually.of_forall hC)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) le_rfl
    calc
      _ ≤ q * (C - b * (s.1 : ℝ)) := mul_le_mul_of_nonneg_left hl hq.le
      _ = _ := by ring
  · exact zero_le

/-- At the lower shift the sum of all ranked daughter weights of the Eve
path is finite almost surely, even when it does not have a finite mean. -/
theorem ae_eve_jumpPowers_ne_top {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c cm : Characteristics} {q p α : ℝ} {η : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (h : IsStanding c q p) (hs : cm.IsShiftOf c q) (hη : IsDriver cm η ζ μ) :
    ∀ᵐ w ∂μ, jumpPowerSum (cellProcess α 1 (η w) (ζ w)) q ⊤ ≠ ⊤ ∧
      (∑' j, ENNReal.ofReal (negJumpSize (cellProcess α 1 (η w) (ζ w)) j ^ q)) ≠ ⊤ := by
  obtain ⟨d, hkill, _, hlevy, hshift⟩ := exists_shift_tilted c q h.pos h.kappa_lower
    ⟨1, zero_lt_one, fun _ hu => N1.kappa_ne_top_of_le h hu.1⟩
  have he (r : ℝ) (hr : 0 ≤ r) : d.Psi r = cm.Psi r := (hshift r hr).trans (hs r hr).symm
  have hk : cm.killing = 0 := N13.killing_eq_zero_of_shift h.kappa_lower hs
  have hd : IsDriver d η ζ μ := { hη with
    laplace := fun s t hst r hr hf => by
      rw [he r hr, hkill, ← hk]
      exact hη.laplace s t hst r hr ((he r hr) ▸ hf)
    lifetime_gt := fun t => by rw [hkill, ← hk]; exact hη.lifetime_gt t }
  obtain ⟨r, hr, hψ⟩ := exists_negative_shift_exponent h hshift
  obtain ⟨b, hb, hdec⟩ := ae_driver_linear_decay hd hkill hr hψ
  have hsum := ae_driverJumpPowerSum_finite_of_decay hd h.pos hb (negativeMoment_tilt_le h hlevy)
    (hdec.mono fun _ hw => hw.2)
  filter_upwards [hsum] with w hw
  have heq := N5.jumpPowerSum_top_eq_driver (hη.cadlag w) (α := α) (x := 1) zero_lt_one (q := q)
    (ζ := ζ w)
  simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at heq
  have hfin : jumpPowerSum (cellProcess α 1 (η w) (ζ w)) q ⊤ ≠ ⊤ := heq.symm ▸ hw
  have hsum := N19.sum_ranked_weights (q := q) (hη.cadlag w) h.pos.le hfin
  simp only [N19.sizeWeight, zero_lt_one, ite_true, Real.one_rpow, ENNReal.ofReal_one, one_mul] at hsum
  have hh (j : ℕ) : (if 0 < negJumpSize (cellProcess α 1 (η w) (ζ w)) j then
      ENNReal.ofReal (negJumpSize (cellProcess α 1 (η w) (ζ w)) j ^ q) else 0) =
        ENNReal.ofReal (negJumpSize (cellProcess α 1 (η w) (ζ w)) j ^ q) :=
    daughterWeight_eq_ranked h.pos α j (⟨η w, hη.cadlag w⟩, ζ w)
  simp_rw [hh] at hsum
  exact ⟨hfin, hsum.symm ▸ hw⟩

end GrowthFragmentationArea.N6
