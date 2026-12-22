/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Defs
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal FourierTransform RealInnerProductSpace Complex

namespace GrowthFragmentationArea.N11

private lemma integrable_norm_pow_mul_charFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b))
    (n : ℕ) : Integrable (fun θ : ℝ => ‖θ‖ ^ n * ‖charFun ν θ‖) := by
  obtain ⟨C, hC⟩ := hdecay (n + 2)
  have hC0 : 0 ≤ C := by
    have h := (norm_nonneg (charFun ν 0)).trans (hC 0)
    simpa using h
  have hint : Integrable (fun θ : ℝ => C * (1 + ‖θ‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm (μ := volume) (by simp)).const_mul C
  refine hint.mono' (by fun_prop) (Eventually.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    ‖θ‖ ^ n * ‖charFun ν θ‖ ≤ ‖θ‖ ^ n * (C * (1 + |θ|) ^ (-(n + 2 : ℝ))) := by
      gcongr
      exact hC θ
    _ ≤ C * (1 + ‖θ‖) ^ (-(2 : ℝ)) := by
      rw [Real.norm_eq_abs]
      have hpow : |θ| ^ n ≤ (1 + |θ|) ^ n := by
        gcongr
        linarith [abs_nonneg θ]
      calc
        |θ| ^ n * (C * (1 + |θ|) ^ (-(n + 2 : ℝ))) =
            C * (|θ| ^ n * (1 + |θ|) ^ (-(n + 2 : ℝ))) := by ring
        _ ≤ C * ((1 + |θ|) ^ n * (1 + |θ|) ^ (-(n + 2 : ℝ))) := by
          gcongr
        _ = C * (1 + |θ|) ^ (-(2 : ℝ)) := by
          rw [← Real.rpow_natCast (1 + |θ|) n, ← Real.rpow_add (by positivity)]
          congr 2
          ring


private lemma integrable_charFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) :
    Integrable (charFun ν) := by
  rw [← integrable_norm_iff (by fun_prop)]
  simpa using integrable_norm_pow_mul_charFun hdecay 0

private lemma norm_cexp_neg_mul_I (θ x : ℝ) : ‖Complex.exp (-((θ : ℂ) * x * Complex.I))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- The inverse-Fourier density, before it is identified with `distDensity`. -/
private noncomputable def fourierDensity (ν : Measure ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (∫ θ : ℝ, charFun ν θ * Complex.exp (-(θ * x * Complex.I))).re

private noncomputable def scaledCharFun (ν : Measure ℝ) (x : ℝ) : ℂ :=
  charFun ν (2 * Real.pi * x)

private lemma integrable_scaledCharFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) :
    Integrable (scaledCharFun ν) := by
  exact (integrable_charFun hdecay).comp_mul_left' (by positivity)

private lemma integrable_norm_pow_mul_scaledCharFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b))
    (n : ℕ) : Integrable (fun x : ℝ => ‖x‖ ^ n * ‖scaledCharFun ν x‖) := by
  have h := (integrable_norm_pow_mul_charFun hdecay n).comp_mul_left' (R := 2 * Real.pi)
    (by positivity)
  have h' := h.const_mul ((2 * Real.pi)⁻¹ ^ n)
  refine h'.congr (Eventually.of_forall fun x => ?_)
  simp only [scaledCharFun, norm_mul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← mul_assoc, ← mul_pow]
  have hx : (2 * Real.pi)⁻¹ * (2 * Real.pi * |x|) = |x| := by
    field_simp
  rw [hx]

private lemma continuous_scaledCharFun (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Continuous (scaledCharFun ν) :=
  continuous_charFun.comp (by fun_prop)

private lemma integral_charFun_mul_cexp_real {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (_hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) (x : ℝ) :
    ((∫ θ : ℝ, charFun ν θ * Complex.exp (-(θ * x * Complex.I))).re : ℂ) =
      ∫ θ : ℝ, charFun ν θ * Complex.exp (-(θ * x * Complex.I)) := by
  rw [← Complex.conj_eq_iff_re, ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  congr 1
  funext θ
  rw [charFun_neg, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma fourier_scaledCharFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) :
    𝓕 (scaledCharFun ν) = fun x => (fourierDensity ν x : ℂ) := by
  funext x
  rw [Real.fourier_real_eq_integral_exp_smul]
  have e1 : ∀ ξ : ℝ, Complex.exp (((-2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I) •
      scaledCharFun ν ξ =
      (fun θ : ℝ => charFun ν θ * Complex.exp (-(θ * x * Complex.I))) (2 * Real.pi * ξ) := by
    intro ξ
    simp only [smul_eq_mul, scaledCharFun]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  simp_rw [e1]
  have h3 := Measure.integral_comp_mul_left
    (fun θ : ℝ => charFun ν θ * Complex.exp (-(θ * x * Complex.I))) (2 * Real.pi)
  rw [h3, ← integral_charFun_mul_cexp_real hdecay x, fourierDensity,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), Complex.real_smul]
  push_cast
  ring


private lemma contDiff_fourierDensity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) :
    ContDiff ℝ (⊤ : ℕ∞) (fourierDensity ν) := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (𝓕 (scaledCharFun ν)) :=
    Real.contDiff_fourier fun n _ => integrable_norm_pow_mul_scaledCharFun hdecay n
  rw [fourier_scaledCharFun hdecay] at h
  rw [show fourierDensity ν = Complex.reCLM ∘ (fun x => (fourierDensity ν x : ℂ)) by
    ext x
    simp]
  exact Complex.reCLM.contDiff.comp h

private lemma continuous_fourierDensity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) :
    Continuous (fourierDensity ν) :=
  (contDiff_fourierDensity hdecay).continuous

private lemma iteratedDeriv_re {F : ℝ → ℂ} {n : ℕ} (hF : ContDiff ℝ n F) :
    iteratedDeriv n (fun x => (F x).re) = fun x => (iteratedDeriv n F x).re := by
  rw [show (fun x => (F x).re) = Complex.reCLM ∘ F by rfl]
  funext x
  have h := Complex.reCLM.iteratedFDeriv_comp_left (f := F) (x := x) hF.contDiffAt
    (i := n) le_rfl
  have h' := congrArg
    (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ) ℝ => L fun _ => 1) h
  simpa only [iteratedDeriv, Function.comp_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Complex.reCLM_apply] using h'


private lemma integrable_pow_smul_scaledCharFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b))
    (n : ℕ) : Integrable (fun x : ℝ => x ^ n • scaledCharFun ν x) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ n • scaledCharFun ν x) :=
    ((continuous_id.pow n).smul (continuous_scaledCharFun ν)).aestronglyMeasurable
  rw [← integrable_norm_iff hmeas]
  simpa only [norm_smul, norm_pow] using integrable_norm_pow_mul_scaledCharFun hdecay n

private lemma iteratedDeriv_fourierDensity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b))
    (n : ℕ) : iteratedDeriv n (fourierDensity ν) = fun x =>
      (𝓕 (fun y : ℝ => (-2 * Real.pi * Complex.I * y) ^ n • scaledCharFun ν y) x).re := by
  have hcont : ContDiff ℝ (⊤ : ℕ∞) (𝓕 (scaledCharFun ν)) :=
    Real.contDiff_fourier fun k _ => integrable_norm_pow_mul_scaledCharFun hdecay k
  have hder : iteratedDeriv n (𝓕 (scaledCharFun ν)) =
      𝓕 (fun y : ℝ => (-2 * Real.pi * Complex.I * y) ^ n • scaledCharFun ν y) :=
    Real.iteratedDeriv_fourier (N := (⊤ : ℕ∞))
      (fun k _ => integrable_pow_smul_scaledCharFun hdecay k) (by exact le_top)
  have hre := iteratedDeriv_re (F := 𝓕 (scaledCharFun ν)) (n := n) (hcont.of_le (by simp))
  rw [hder, fourier_scaledCharFun hdecay] at hre
  simpa only [Complex.ofReal_re] using hre

private lemma tendsto_iteratedDeriv_fourierDensity_atTop {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b))
    (n : ℕ) : Tendsto (iteratedDeriv n (fourierDensity ν)) atTop (𝓝 0) := by
  let g : ℝ → ℂ := fun y => (-2 * Real.pi * Complex.I * y) ^ n • scaledCharFun ν y
  have h := (Complex.continuous_re.tendsto 0).comp (Real.zero_at_infty_fourier g)
  have h' := h.mono_left atTop_le_cocompact
  change Tendsto (fun x => (𝓕 g x).re) atTop (𝓝 0) at h'
  rw [iteratedDeriv_fourierDensity hdecay n]
  simpa only [g] using h'


private lemma integral_cexp_mul_gaussian {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    ∫ x : ℝ, Complex.exp (-((θ : ℂ) * x * Complex.I)) * ((Real.exp (-b * x ^ 2) : ℝ) : ℂ) =
      ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) * ((Real.exp (-θ ^ 2 / (4 * b)) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (b : ℂ)) (by simpa using hb) (-(θ : ℂ))
  have e1 : ∀ x : ℝ, Complex.exp (-((θ : ℂ) * x * Complex.I)) *
      ((Real.exp (-b * x ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * -(θ : ℂ) * x) * Complex.exp (-(b : ℂ) * x ^ 2) := by
    intro x
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  simp_rw [e1, h]
  congr 1
  · rw [show (Real.pi : ℂ) / (b : ℂ) = ((Real.pi / b : ℝ) : ℂ) by push_cast; ring,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  · rw [Complex.ofReal_exp]
    push_cast
    ring_nf

private lemma integral_gaussian_eq_integral_charFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∫ y : ℝ, (1 / Real.sqrt (4 * Real.pi * ε)) *
        Real.exp (-((x - y) ^ 2) / (4 * ε)) ∂ν) =
      (1 / (2 * Real.pi)) * (∫ t : ℝ, charFun ν t *
        (Real.exp (-ε * t ^ 2) : ℂ) * Complex.exp (-(t * x * Complex.I))).re := by
  let F : ℝ → ℝ → ℂ := fun t y =>
    ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * Complex.exp ((t * y : ℝ) * Complex.I) *
      Complex.exp (-(t * x * Complex.I))
  have hFint : Integrable (Function.uncurry F) (volume.prod ν) := by
    have hprod : Integrable (fun z : ℝ × ℝ => Real.exp (-ε * z.1 ^ 2) * 1) (volume.prod ν) :=
      (integrable_exp_neg_mul_sq hε).mul_prod (integrable_const 1)
    refine hprod.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (by fun_prop : Continuous (Function.uncurry F)).aestronglyMeasurable
    · simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), mul_one]
      rw [show ((z.1 * z.2 : ℝ) : ℂ) * Complex.I =
        -(((-z.1 : ℝ) : ℂ) * z.2 * Complex.I) by push_cast; ring,
        norm_cexp_neg_mul_I, norm_cexp_neg_mul_I, mul_one]
      simp
  have hνint (t : ℝ) : ∫ y, F t y ∂ν =
      ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * charFun ν t * Complex.exp (-(t * x * Complex.I)) := by
    have hchar : charFun ν t = ∫ y, Complex.exp ((t * y : ℝ) * Complex.I) ∂ν := by
      rw [charFun_apply_real]
      congr 1
      funext y
      congr 1
      push_cast
      ring
    rw [hchar]
    calc
      ∫ y, F t y ∂ν = ∫ y, (((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) *
          Complex.exp (-(t * x * Complex.I))) * Complex.exp ((t * y : ℝ) * Complex.I) ∂ν := by
        congr 1
        funext y
        simp only [F]
        ring
      _ = (((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) * Complex.exp (-(t * x * Complex.I))) *
          ∫ y, Complex.exp ((t * y : ℝ) * Complex.I) ∂ν := integral_const_mul _ _
      _ = _ := by ring
  let G : ℝ → ℝ := fun y =>
    (1 / Real.sqrt (4 * Real.pi * ε)) * Real.exp (-((x - y) ^ 2) / (4 * ε))
  let L : ℝ := ∫ y, G y ∂ν
  have hsqrt : 2 * Real.pi * (1 / Real.sqrt (4 * Real.pi * ε)) = Real.sqrt (Real.pi / ε) := by
    rw [show 4 * Real.pi * ε = (2 * ε) ^ 2 * (Real.pi / ε) by field_simp; ring,
      Real.sqrt_mul (sq_nonneg (2 * ε)), Real.sqrt_sq (by positivity)]
    have hr : (Real.sqrt (Real.pi / ε)) ^ 2 * ε = Real.pi := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    field_simp
    nlinarith
  have htint (y : ℝ) : ∫ t, F t y = ((2 * Real.pi * G y : ℝ) : ℂ) := by
    calc
      ∫ t, F t y = ∫ t : ℝ, Complex.exp (-(((x - y : ℝ) : ℂ) * t * Complex.I)) *
          ((Real.exp (-ε * t ^ 2) : ℝ) : ℂ) := by
        apply integral_congr_ae
        refine Eventually.of_forall fun t => ?_
        simp only [F, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      _ = ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) *
          ((Real.exp (-(x - y) ^ 2 / (4 * ε)) : ℝ) : ℂ) :=
        integral_cexp_mul_gaussian hε (x - y)
      _ = _ := by
        have hsqrt' := congrArg (fun r : ℝ => (r : ℂ)) hsqrt
        push_cast at hsqrt'
        simp only [G]
        push_cast
        rw [← mul_assoc, ← hsqrt']
  have hcomplex : (∫ t : ℝ, charFun ν t * (Real.exp (-ε * t ^ 2) : ℂ) *
      Complex.exp (-(t * x * Complex.I))) = (2 * Real.pi : ℂ) * (L : ℂ) := by
    calc
      (∫ t : ℝ, charFun ν t * (Real.exp (-ε * t ^ 2) : ℂ) *
          Complex.exp (-(t * x * Complex.I))) = ∫ t, ∫ y, F t y ∂ν := by
        apply integral_congr_ae
        refine Eventually.of_forall fun t => ?_
        dsimp only
        rw [hνint]
        ring
      _ = ∫ y, (∫ t, F t y) ∂ν := integral_integral_swap hFint
      _ = ∫ y, ((2 * Real.pi * G y : ℝ) : ℂ) ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall htint
      _ = _ := by
        simp_rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [integral_const_mul, integral_complex_ofReal]
  have hreal := congrArg Complex.re hcomplex
  norm_num only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
    sub_zero] at hreal
  have h2re : (2 : ℂ).re = 2 := by norm_num
  rw [h2re] at hreal
  change L = _
  rw [hreal]
  field_simp

private lemma tendsto_integral_gaussian_fourierDensity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) (x : ℝ) :
    Tendsto (fun ε : ℝ => ∫ y : ℝ, (1 / Real.sqrt (4 * Real.pi * ε)) *
      Real.exp (-((x - y) ^ 2) / (4 * ε)) ∂ν) (𝓝[>] 0) (𝓝 (fourierDensity ν x)) := by
  let F : ℝ → ℝ → ℂ := fun ε t =>
    charFun ν t * (Real.exp (-ε * t ^ 2) : ℂ) * Complex.exp (-(t * x * Complex.I))
  have htendsto : Tendsto (fun ε => ∫ t, F ε t) (𝓝[>] 0)
      (𝓝 (∫ t, charFun ν t * Complex.exp (-(t * x * Complex.I)))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖charFun ν t‖)
    · refine Eventually.of_forall fun ε => Continuous.aestronglyMeasurable ?_
      exact (continuous_charFun.mul (by fun_prop)).mul (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun t => ?_
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), norm_cexp_neg_mul_I, mul_one]
      have hε' : 0 < ε := hε
      have hexp : Real.exp (-ε * t ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      calc
        ‖charFun ν t‖ * Real.exp (-ε * t ^ 2) ≤ ‖charFun ν t‖ * 1 := by gcongr
        _ = ‖charFun ν t‖ := mul_one _
    · exact (integrable_charFun hdecay).norm
    · refine Eventually.of_forall fun t => ?_
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have hc : Continuous fun ε : ℝ => F ε t := by fun_prop
      simpa [F] using hc.tendsto 0
  have hmain : Tendsto (fun ε => (1 / (2 * Real.pi)) * (∫ t, F ε t).re) (𝓝[>] 0)
      (𝓝 (fourierDensity ν x)) := by
    have hre : Tendsto (fun ε => (∫ t, F ε t).re) (𝓝[>] 0)
        (𝓝 (∫ t, charFun ν t * Complex.exp (-(t * x * Complex.I))).re) :=
      (Complex.continuous_re.tendsto _).comp htendsto
    simpa only [fourierDensity] using hre.const_mul (1 / (2 * Real.pi))
  apply hmain.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_gaussian_eq_integral_charFun hε x).symm

private lemma fourierDensity_nonneg {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) (x : ℝ) :
    0 ≤ fourierDensity ν x := by
  apply ge_of_tendsto (tendsto_integral_gaussian_fourierDensity hdecay x)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact integral_nonneg fun y => mul_nonneg (by positivity) (Real.exp_pos _).le


private lemma abs_fourierDensity_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    |fourierDensity ν x| ≤ (1 / (2 * Real.pi)) * ∫ θ : ℝ, ‖charFun ν θ‖ := by
  rw [fourierDensity, abs_mul, abs_of_pos (by positivity)]
  gcongr
  calc
    |(∫ θ : ℝ, charFun ν θ * Complex.exp (-(θ * x * Complex.I))).re| ≤
        ‖∫ θ : ℝ, charFun ν θ * Complex.exp (-(θ * x * Complex.I))‖ := Complex.abs_re_le_norm _
    _ ≤ ∫ θ : ℝ, ‖charFun ν θ * Complex.exp (-(θ * x * Complex.I))‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ θ : ℝ, ‖charFun ν θ‖ := by
      congr 1
      funext θ
      rw [norm_mul, norm_cexp_neg_mul_I, mul_one]

private lemma integral_fourierDensity_mul_gaussian_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b))
    {b : ℝ} (hb : 0 < b) : ∫ x, fourierDensity ν x * Real.exp (-b * x ^ 2) ≤ 1 := by
  set g : ℝ → ℝ := fun x => Real.exp (-b * x ^ 2) with hg
  have hgi : Integrable g := integrable_exp_neg_mul_sq hb
  have hcf := integrable_charFun hdecay
  set A : ℝ → ℝ → ℂ := fun θ x =>
    charFun ν θ * Complex.exp (-((θ : ℂ) * x * Complex.I)) * (g x : ℂ) with hA
  have hAint : Integrable (Function.uncurry A) (volume.prod volume) := by
    have hprod : Integrable (fun z : ℝ × ℝ => ‖charFun ν z.1‖ * g z.2)
        (volume.prod volume) := hcf.norm.mul_prod hgi
    refine hprod.mono' ?_ (Eventually.of_forall fun z => ?_)
    · apply Continuous.aestronglyMeasurable
      have := continuous_charFun (μ := ν)
      simp only [hA, hg]
      fun_prop
    · simp only [Function.uncurry, hA, norm_mul]
      rw [norm_cexp_neg_mul_I z.1 z.2, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
  have key : ∫ x, fourierDensity ν x * g x = (1 / (2 * Real.pi)) * (∫ θ, ∫ x, A θ x).re := by
    rw [integral_integral_swap hAint]
    have e1 : ∀ x, fourierDensity ν x * g x = (1 / (2 * Real.pi)) * (∫ θ, A θ x).re := by
      intro x
      rw [fourierDensity, hA]
      simp only
      rw [integral_mul_const, mul_assoc, mul_comm _ (g x), Complex.re_mul_ofReal]
      ring
    simp_rw [e1]
    rw [integral_const_mul]
    congr 1
    exact integral_re (hAint.integral_prod_right)
  rw [key]
  have e2 : ∀ θ, ∫ x, A θ x = charFun ν θ * (((Real.sqrt (Real.pi / b) : ℝ) : ℂ) *
      ((Real.exp (-θ ^ 2 / (4 * b)) : ℝ) : ℂ)) := by
    intro θ
    rw [← integral_cexp_mul_gaussian hb θ, ← integral_const_mul]
    congr 1
    funext x
    simp only [hA, hg]
    ring
  simp_rw [e2]
  have hgauss : ∫ θ : ℝ, Real.sqrt (Real.pi / b) * Real.exp (-θ ^ 2 / (4 * b)) =
      2 * Real.pi := by
    rw [integral_const_mul]
    have : ∀ θ : ℝ, Real.exp (-θ ^ 2 / (4 * b)) = Real.exp (-(1 / (4 * b)) * θ ^ 2) := by
      intro θ
      congr 1
      field_simp
    simp_rw [this]
    rw [integral_gaussian, ← Real.sqrt_mul (by positivity)]
    rw [show Real.pi / b * (Real.pi / (1 / (4 * b))) = (2 * Real.pi) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity)]
  calc
    (1 / (2 * Real.pi)) * (∫ θ, charFun ν θ * (((Real.sqrt (Real.pi / b) : ℝ) : ℂ) *
        ((Real.exp (-θ ^ 2 / (4 * b)) : ℝ) : ℂ))).re ≤ (1 / (2 * Real.pi)) *
        ∫ θ : ℝ, Real.sqrt (Real.pi / b) * Real.exp (-θ ^ 2 / (4 * b)) := by
      gcongr
      refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      apply integral_mono_of_nonneg (Eventually.of_forall fun θ => norm_nonneg _)
      · exact (integrable_exp_neg_mul_sq (b := 1 / (4 * b)) (by positivity)).const_mul _
          |>.congr (Eventually.of_forall fun θ => by simp only; congr 2; field_simp)
      · refine Eventually.of_forall fun θ => ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
        have hnorm := norm_charFun_le_one (μ := ν) θ
        calc
          ‖charFun ν θ‖ * (Real.sqrt (Real.pi / b) * Real.exp (-θ ^ 2 / (4 * b))) ≤
              1 * (Real.sqrt (Real.pi / b) * Real.exp (-θ ^ 2 / (4 * b))) := by gcongr
          _ = _ := one_mul _
    _ = 1 := by rw [hgauss]; field_simp


private lemma integrable_fourierDensity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) :
    Integrable (fourierDensity ν) := by
  have hnn := fourierDensity_nonneg hdecay
  have hcont := continuous_fourierDensity hdecay
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
  set f : ℕ → ℝ → ENNReal := fun j x =>
    ENNReal.ofReal (fourierDensity ν x * Real.exp (-(1 / ((j : ℝ) + 1)) * x ^ 2)) with hf
  have hmeas : ∀ j, AEMeasurable (f j) := fun j => by
    apply Measurable.aemeasurable
    apply ENNReal.measurable_ofReal.comp
    exact (hcont.mul (by fun_prop)).measurable
  have hmono : ∀ᵐ x, Monotone fun j => f j x := by
    refine Eventually.of_forall fun x j k hjk => ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (hnn x)
    apply Real.exp_le_exp.2
    have : 1 / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk
      linarith
    nlinarith [sq_nonneg x]
  have hlim : ∀ᵐ x, Tendsto (fun j => f j x) atTop
      (𝓝 (ENNReal.ofReal (fourierDensity ν x))) := by
    refine Eventually.of_forall fun x => ?_
    apply (ENNReal.continuous_ofReal.tendsto _).comp
    have h1 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun j : ℕ => Real.exp (-(1 / ((j : ℝ) + 1)) * x ^ 2)) atTop
        (𝓝 (Real.exp (-0 * x ^ 2))) :=
      ((Real.continuous_exp.tendsto _).comp ((h1.neg).mul_const _))
    rw [neg_zero, zero_mul, Real.exp_zero] at h2
    have := h2.const_mul (fourierDensity ν x)
    rwa [mul_one] at this
  have hT := lintegral_tendsto_of_tendsto_of_monotone hmeas hmono hlim
  have hle : ∀ j, ∫⁻ x, f j x ≤ 1 := by
    intro j
    have hint : Integrable
        (fun x => fourierDensity ν x * Real.exp (-(1 / ((j : ℝ) + 1)) * x ^ 2)) := by
      exact (integrable_exp_neg_mul_sq (b := 1 / ((j : ℝ) + 1)) (by positivity)).bdd_mul
        hcont.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact abs_fourierDensity_le ν x)
    rw [hf, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => mul_nonneg (hnn x) (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_one.2 (integral_fourierDensity_mul_gaussian_le hdecay (by positivity))
  exact lt_of_le_of_lt (le_of_tendsto' hT hle) ENNReal.one_lt_top


private lemma charFun_withDensity_fourierDensity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) (t : ℝ) :
    charFun (volume.withDensity fun x => ENNReal.ofReal (fourierDensity ν x)) t = charFun ν t := by
  have hnn := fourierDensity_nonneg hdecay
  have hfc : Continuous (scaledCharFun ν) := continuous_scaledCharFun ν
  have hfi : Integrable (scaledCharFun ν) := integrable_scaledCharFun hdecay
  have hFf : 𝓕 (scaledCharFun ν) = fun x => (fourierDensity ν x : ℂ) :=
    fourier_scaledCharFun hdecay
  have hFi : Integrable (𝓕 (scaledCharFun ν)) := by
    rw [hFf]
    exact (integrable_fourierDensity hdecay).ofReal
  have hinv := hfc.fourierInv_fourier_eq hfi hFi
  rw [hFf] at hinv
  have h2 := congrFun hinv (t / (2 * Real.pi))
  rw [Real.fourierInv_eq'] at h2
  have h3 : (∫ v : ℝ, Complex.exp ((t * v : ℝ) * Complex.I) • (fourierDensity ν v : ℂ)) =
      charFun ν t := by
    rw [show charFun ν t = scaledCharFun ν (t / (2 * Real.pi)) by
      simp only [scaledCharFun]
      congr 1
      field_simp]
    rw [← h2]
    congr 1
    funext v
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    field_simp
  rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
    (f := fun x => ENNReal.ofReal (fourierDensity ν x))
    (ENNReal.measurable_ofReal.comp (continuous_fourierDensity hdecay).measurable)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  rw [← h3]
  congr 1
  funext v
  rw [ENNReal.toReal_ofReal (hnn v), Complex.real_smul, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

private lemma eq_withDensity_fourierDensity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) :
    ν = volume.withDensity fun x => ENNReal.ofReal (fourierDensity ν x) := by
  have : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (fourierDensity ν x)) :=
    isFiniteMeasure_withDensity_ofReal (integrable_fourierDensity hdecay).hasFiniteIntegral
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_withDensity_fourierDensity hdecay]


private lemma fourierDensity_eq_zero_of_nonpos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0)
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b))
    {x : ℝ} (hx : x ≤ 0) : fourierDensity ν x = 0 := by
  have hm : (volume.withDensity fun x => ENNReal.ofReal (fourierDensity ν x)) (Iio 0) = 0 := by
    rw [← eq_withDensity_fourierDensity hdecay]
    exact hν
  rw [withDensity_apply _ measurableSet_Iio] at hm
  have hm := (lintegral_eq_zero_iff' (μ := volume.restrict (Iio 0))
    (ENNReal.measurable_ofReal.comp (continuous_fourierDensity hdecay).measurable).aemeasurable).mp hm
  have hm' : (fun x => ENNReal.ofReal (fourierDensity ν x)) =ᵐ[volume.restrict (Iic 0)] 0 := by
    rw [← restrict_Iio_eq_restrict_Iic]
    exact hm
  have heq := Measure.eqOn_of_ae_eq hm' (ENNReal.continuous_ofReal.comp
    (continuous_fourierDensity hdecay)).continuousOn continuous_const.continuousOn (by simp)
  have hx0 := heq hx
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx0
  exact le_antisymm hx0 (fourierDensity_nonneg hdecay x)

private lemma measureReal_Iic_eq_integral {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) (s : ℝ) :
    (ν (Iic s)).toReal = ∫ x in Iic s, fourierDensity ν x := by
  conv_lhs => rw [eq_withDensity_fourierDensity hdecay]
  rw [withDensity_apply _ measurableSet_Iic]
  exact (integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Iic s))
    (Eventually.of_forall fun x => fourierDensity_nonneg hdecay x)
    (continuous_fourierDensity hdecay).aestronglyMeasurable).symm

private lemma hasDerivAt_integral_Iic_fourierDensity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) (a s : ℝ) :
    HasDerivAt (fun u => ∫ x in Iic u, fourierDensity ν x) (fourierDensity ν s) s := by
  have hint := integrable_fourierDensity hdecay
  have hcont := continuous_fourierDensity hdecay
  have hdecomp (u : ℝ) : (∫ x in Iic u, fourierDensity ν x) =
      (∫ x in Iic a, fourierDensity ν x) + ∫ x in a..u, fourierDensity ν x := by
    have h := intervalIntegral.integral_Iic_sub_Iic (f := fourierDensity ν) (a := a) (b := u)
      hint.integrableOn hint.integrableOn
    rw [← h]
    ring
  rw [show (fun u => ∫ x in Iic u, fourierDensity ν x) = fun u =>
    (∫ x in Iic a, fourierDensity ν x) + ∫ x in a..u, fourierDensity ν x by
      funext u
      exact hdecomp u]
  exact (intervalIntegral.integral_hasDerivAt_right (a := a) (b := s)
    (hcont.intervalIntegrable _ _)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_add
      (∫ x in Iic a, fourierDensity ν x)

private lemma distDensity_eq_fourierDensity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) :
    distDensity ν = fourierDensity ν := by
  funext s
  rw [distDensity]
  rw [show (fun u => (ν (Iic u)).toReal) = fun u => ∫ x in Iic u, fourierDensity ν x by
    funext u
    exact measureReal_Iic_eq_integral hdecay u]
  exact (hasDerivAt_integral_Iic_fourierDensity hdecay 0 s).deriv

private lemma iteratedDeriv_fourierDensity_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0)
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b))
    (n : ℕ) : iteratedDeriv n (fourierDensity ν) 0 = 0 := by
  have hneg : Iio (0 : ℝ) ⊆ {x | iteratedDeriv n (fourierDensity ν) x = 0} := by
    intro x hx
    have hevent : fourierDensity ν =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact fourierDensity_eq_zero_of_nonpos hν hdecay hy.le
    have hderiv := hevent.iteratedDeriv_eq n
    simpa only [Set.mem_ofPred_eq, Pi.zero_apply, iteratedDeriv_const_zero] using hderiv
  have hcont : Continuous (iteratedDeriv n (fourierDensity ν)) :=
    (contDiff_fourierDensity hdecay).continuous_iteratedDeriv n (by simp)
  have hclosed : IsClosed {x | iteratedDeriv n (fourierDensity ν) x = 0} :=
    isClosed_eq hcont continuous_const
  exact closure_minimal hneg hclosed (by simp)


/-- The smooth-density conclusion, packaged with `distDensity`. -/
theorem smoothDensity_of_charFun_decay_aux {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0)
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) :
    ν = volume.withDensity (fun r => ENNReal.ofReal (distDensity ν r)) ∧
      (∀ r ≤ 0, distDensity ν r = 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) (distDensity ν) ∧
      ∀ n : ℕ, iteratedDeriv n (distDensity ν) 0 = 0 ∧
        Tendsto (iteratedDeriv n (distDensity ν)) atTop (𝓝 0) := by
  rw [distDensity_eq_fourierDensity hdecay]
  exact ⟨eq_withDensity_fourierDensity hdecay,
    fun _ hr => fourierDensity_eq_zero_of_nonpos hν hdecay hr,
    contDiff_fourierDensity hdecay,
    fun n => ⟨iteratedDeriv_fourierDensity_zero hν hdecay n,
      tendsto_iteratedDeriv_fourierDensity_atTop hdecay n⟩⟩


/-- A uniform inverse-Fourier estimate for the difference of two distribution densities. -/
theorem distDensity_sub_le_integral {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hμ : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun μ θ‖ ≤ C * (1 + |θ|) ^ (-b))
    (hν : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b))
    (r : ℝ) :
    |distDensity μ r - distDensity ν r| ≤
      (1 / (2 * Real.pi)) * ∫ θ : ℝ, ‖charFun μ θ - charFun ν θ‖ := by
  let F : Measure ℝ → ℝ → ℂ := fun ρ θ =>
    charFun ρ θ * Complex.exp (-(θ * r * Complex.I))
  have hF (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
      (hρ : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ρ θ‖ ≤ C * (1 + |θ|) ^ (-b)) :
      Integrable (F ρ) := by
    refine (integrable_charFun (ν := ρ) hρ).norm.mono (μ := volume) (by fun_prop)
      (Eventually.of_forall fun θ => ?_)
    simp only [F, norm_mul, norm_cexp_neg_mul_I, mul_one, norm_norm]
    exact le_rfl
  rw [distDensity_eq_fourierDensity hμ, distDensity_eq_fourierDensity hν]
  have heq : fourierDensity μ r - fourierDensity ν r =
      (1 / (2 * Real.pi)) * (∫ θ : ℝ, (F μ θ - F ν θ)).re := by
    rw [integral_sub (hF μ hμ) (hF ν hν)]
    simp only [fourierDensity, F, Complex.sub_re, mul_sub]
  rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  calc
    (1 / (2 * Real.pi)) * |(∫ θ : ℝ, (F μ θ - F ν θ)).re| ≤
        (1 / (2 * Real.pi)) * ‖∫ θ : ℝ, (F μ θ - F ν θ)‖ := by
      gcongr
      exact Complex.abs_re_le_norm _
    _ ≤ (1 / (2 * Real.pi)) * ∫ θ : ℝ, ‖F μ θ - F ν θ‖ := by
      gcongr
      exact norm_integral_le_integral_norm _
    _ = (1 / (2 * Real.pi)) * ∫ θ : ℝ, ‖charFun μ θ - charFun ν θ‖ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with θ
      simp only [F, ← sub_mul, norm_mul, norm_cexp_neg_mul_I, mul_one]

end GrowthFragmentationArea.N11
