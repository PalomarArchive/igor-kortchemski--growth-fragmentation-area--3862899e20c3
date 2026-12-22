/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N4Passage
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Passage-time moments deduced from a positive exponential moment. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N8

open GrowthFragmentationMartingales

/-- A nonnegative random time with a positive exponential moment has all polynomial moments. -/
theorem exists_rpow_le_exp (θ p : ℝ) (hθ : 0 < θ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0∞, t ≠ ⊤ →
      t ^ p ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (θ * t.toReal)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let f : ℝ → ℝ := fun t => t ^ p * Real.exp (-θ * t)
  have hfcont : Continuous f :=
    (continuous_id.rpow_const (fun _ => Or.inr hp0.le)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hlim : Tendsto f atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p θ hθ
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds zero_lt_one))
  let B' := max B 0
  obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image (f := fun t => ‖f t‖)
    (hfcont.norm.continuousOn (s := Icc 0 B'))
  have hD0 : 0 ≤ D := by
    have hmem : (0 : ℝ) ∈ Icc 0 B' := ⟨le_rfl, le_max_right _ _⟩
    exact (norm_nonneg (f 0)).trans (hD ⟨0, hmem, rfl⟩)
  refine ⟨max D 1, (hD0.trans (le_max_left _ _)), fun t ht => ?_⟩
  have ht0 : 0 ≤ t.toReal := ENNReal.toReal_nonneg
  have hf_le : f t.toReal ≤ max D 1 := by
    by_cases hsmall : t.toReal ≤ B'
    · have hnorm := hD ⟨t.toReal, ⟨ht0, hsmall⟩, rfl⟩
      have hfn : 0 ≤ f t.toReal :=
        mul_nonneg (Real.rpow_nonneg ht0 _) (Real.exp_pos _).le
      dsimp only at hnorm
      rw [Real.norm_of_nonneg hfn] at hnorm
      exact hnorm.trans (le_max_left _ _)
    · have hlarge : B ≤ t.toReal := (le_max_left _ _).trans (le_of_not_ge hsmall)
      exact (hB t.toReal hlarge).le.trans (le_max_right _ _)
  have hreal : t.toReal ^ p ≤ max D 1 * Real.exp (θ * t.toReal) := by
    calc
      t.toReal ^ p = f t.toReal * Real.exp (θ * t.toReal) := by
        dsimp only [f]
        rw [mul_assoc, ← Real.exp_add]
        simp
      _ ≤ max D 1 * Real.exp (θ * t.toReal) :=
        mul_le_mul_of_nonneg_right hf_le (Real.exp_pos _).le
  calc
    t ^ p = ENNReal.ofReal (t.toReal ^ p) := by
      rw [← ENNReal.ofReal_toReal ht, ENNReal.ofReal_rpow_of_nonneg ht0 hp0.le]
      simp [ENNReal.toReal_ofReal ht0]
    _ ≤ ENNReal.ofReal (max D 1 * Real.exp (θ * t.toReal)) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := by rw [ENNReal.ofReal_mul (hD0.trans (le_max_left _ _))]

/-- The sharper bound which vanishes at time zero. -/
theorem exists_rpow_le_exp_sub_one (θ p : ℝ) (hθ : 0 < θ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0∞, t ≠ ⊤ →
      t ^ p ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (Real.exp (θ * t.toReal)) - 1) := by
  obtain ⟨C, hC, hbound⟩ := exists_rpow_le_exp θ p hθ hp
  let q := 1 - Real.exp (-θ)
  have hq : 0 < q := by
    dsimp [q]
    have : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)
    linarith
  refine ⟨max θ⁻¹ (C / q), le_max_of_le_left (inv_nonneg.mpr hθ.le), fun t ht => ?_⟩
  have ht0 : 0 ≤ t.toReal := ENNReal.toReal_nonneg
  have hE : 1 ≤ Real.exp (θ * t.toReal) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hθ.le ht0)
  have hreal : t.toReal ^ p ≤ max θ⁻¹ (C / q) * (Real.exp (θ * t.toReal) - 1) := by
    by_cases hsmall : t.toReal ≤ 1
    · have hp_le : t.toReal ^ p ≤ t.toReal := Real.rpow_le_self_of_le_one ht0 hsmall hp
      have hlinear : θ * t.toReal ≤ Real.exp (θ * t.toReal) - 1 := by
        have := Real.add_one_le_exp (θ * t.toReal)
        linarith
      calc
        t.toReal ^ p ≤ t.toReal := hp_le
        _ = θ⁻¹ * (θ * t.toReal) := by field_simp [hθ.ne']
        _ ≤ θ⁻¹ * (Real.exp (θ * t.toReal) - 1) :=
          mul_le_mul_of_nonneg_left hlinear (inv_nonneg.mpr hθ.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hE)
    · have ht1 : 1 ≤ t.toReal := le_of_not_ge hsmall
      have hExp : Real.exp (θ * t.toReal) ≤ q⁻¹ * (Real.exp (θ * t.toReal) - 1) := by
        rw [inv_mul_eq_div, le_div_iff₀ hq]
        have hshift : 1 ≤ Real.exp (-θ) * Real.exp (θ * t.toReal) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp_iff.mpr (by nlinarith)
        dsimp [q]
        nlinarith
      calc
        t.toReal ^ p ≤ C * Real.exp (θ * t.toReal) := by
          have h := hbound t ht
          rw [← ENNReal.ofReal_toReal ht, ENNReal.ofReal_rpow_of_nonneg ht0
            (zero_lt_one.trans_le hp).le, ← ENNReal.ofReal_mul hC,
            ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.exp_pos _).le)] at h
          simpa [ENNReal.toReal_ofReal ht0] using h
        _ ≤ C * (q⁻¹ * (Real.exp (θ * t.toReal) - 1)) :=
          mul_le_mul_of_nonneg_left hExp hC
        _ = (C / q) * (Real.exp (θ * t.toReal) - 1) := by field_simp [hq.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hE)
  calc
    t ^ p = ENNReal.ofReal (t.toReal ^ p) := by
      rw [← ENNReal.ofReal_toReal ht, ENNReal.ofReal_rpow_of_nonneg ht0
        (zero_lt_one.trans_le hp).le]
      simp [ENNReal.toReal_ofReal ht0]
    _ ≤ ENNReal.ofReal (max θ⁻¹ (C / q) * (Real.exp (θ * t.toReal) - 1)) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [ENNReal.ofReal_mul (le_max_of_le_left (inv_nonneg.mpr hθ.le)),
        ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]

/-- Polynomial moments of upper-passage times are eventually bounded by a linear function
of the level. -/
theorem IsStanding.exists_passageAbove_rpow_bound {c cp : Characteristics} {ωm ωp : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {η : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (h : IsStanding c ωm ωp) (hcp : cp.IsShiftOf c ωp) (hη : IsDriver cp η ζ ν)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ, ∀ᶠ x in 𝓝[>] 0,
      ∫⁻ w, passageAbove (η w) x ^ p ∂ν ≤ ENNReal.ofReal (K * x) := by
  let _ := hη.isProbabilityMeasure
  obtain ⟨θ, hθ, ϱ, hmgf⟩ := h.exists_lintegral_exp_passageAbove hcp hη
  obtain ⟨C, hC, hCbound⟩ := exists_rpow_le_exp_sub_one θ p hθ hp
  refine ⟨2 * C * |ϱ|, ?_⟩
  have hsmall : (0 : ℝ) < (|ϱ| + 1)⁻¹ := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds hsmall)] with x hx hxsmall
  have habs : |x * ϱ| ≤ 1 := by
    rw [abs_mul, abs_of_pos hx]
    have hx' : x < (|ϱ| + 1)⁻¹ := hxsmall
    calc
      x * |ϱ| ≤ x * (|ϱ| + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hx.le
      _ ≤ 1 := by
        have hden : 0 < |ϱ| + 1 := by positivity
        have hh : x * (|ϱ| + 1) < (|ϱ| + 1)⁻¹ * (|ϱ| + 1) :=
          mul_lt_mul_of_pos_right hx' hden
        rw [inv_mul_cancel₀ hden.ne'] at hh
        exact hh.le
  have hfin : ∀ᵐ w ∂ν, passageAbove (η w) x ≠ ⊤ :=
    (h.ae_eq_at_passageAbove_upper hcp hη hx).mono fun _ hw => hw.1.ne
  have hT : Measurable (fun w => passageAbove (η w) x) := by
    simp_rw [passageAbove_eq_upperPassage (hη.zero _) hx]
    exact N17.measurable_upperPassage measurable_const hη.measurable hη.cadlag
  have hE : Measurable (fun w => ENNReal.ofReal
      (Real.exp (θ * (passageAbove (η w) x).toReal))) :=
    (hT.ennreal_toReal.const_mul θ).exp.ennreal_ofReal
  have hstep : (∫⁻ w, passageAbove (η w) x ^ p ∂ν) ≤
      ENNReal.ofReal C * ((∫⁻ w, ENNReal.ofReal
        (Real.exp (θ * (passageAbove (η w) x).toReal)) ∂ν) - 1) := by
    calc
      _ ≤ ∫⁻ w, ENNReal.ofReal C * (ENNReal.ofReal
          (Real.exp (θ * (passageAbove (η w) x).toReal)) - 1) ∂ν :=
        lintegral_mono_ae (hfin.mono fun w hw => hCbound _ hw)
      _ = ENNReal.ofReal C * ∫⁻ w, (ENNReal.ofReal
          (Real.exp (θ * (passageAbove (η w) x).toReal)) - 1) ∂ν := by
        exact lintegral_const_mul _ (f := fun w => ENNReal.ofReal
          (Real.exp (θ * (passageAbove (η w) x).toReal)) - 1) (hE.sub measurable_const)
      _ = _ := by
        congr 1
        rw [lintegral_sub (f := fun w => ENNReal.ofReal
          (Real.exp (θ * (passageAbove (η w) x).toReal))) (g := fun _ => 1)
          measurable_const (by simp) (ae_of_all _ fun w => by
            show (1 : ℝ≥0∞) ≤ ENNReal.ofReal
              (Real.exp (θ * (passageAbove (η w) x).toReal))
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
              (mul_nonneg hθ.le ENNReal.toReal_nonneg)))]
        simp
  rw [hmgf x hx] at hstep
  have hreal : Real.exp (x * ϱ) - 1 ≤ 2 * |ϱ| * x := by
    have he := Real.abs_exp_sub_one_le habs
    have hz := le_abs_self (Real.exp (x * ϱ) - 1)
    rw [abs_mul, abs_of_pos hx] at he
    linarith
  calc
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (x * ϱ)) - 1) := hstep
    _ = ENNReal.ofReal (C * (Real.exp (x * ϱ) - 1)) := by
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (C * (2 * |ϱ| * x)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hreal hC)
    _ = _ := by congr 1; ring

end GrowthFragmentationArea.N8
