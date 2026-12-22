/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.C67.ReflectionDriver
public import GrowthFragmentationMartingales.Proofs.C67.ReflectionRemainder
public import GrowthFragmentationMartingales.Proofs.T33.SwitchClock
public import GrowthFragmentationMartingales.Proofs.S42.SpectralPassage
public import GrowthFragmentationMartingales.Proofs.P22.JumpMoments
public import GrowthFragmentationMartingales.Proofs.L32.RankFiniteness
public import GrowthFragmentationMartingales.Proofs.L32.JumpTransport
public import GrowthFragmentationMartingales.Proofs.Driver.WeakMoments
public import GrowthFragmentationMartingales.Proofs.Driver.Approximation

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

/-- The Lévy measure of `c` restricted to `[y, ∞)`, with the drift adjusted so
that the removed negative jumps below `y` form an independent compound Poisson
process. -/
noncomputable def truncatedCharacteristics (c : Characteristics) (y : ℝ) : Characteristics where
  sigmaSq := c.sigmaSq
  drift := c.drift + ∫ x in Iio y, (1 - Real.exp x) ∂c.levy
  levy := c.levy.restrict (Ici y)
  killing := c.killing
  levy_zero := by
    apply le_antisymm _ bot_le
    calc
      _ ≤ c.levy {0} := Measure.restrict_le_self _
      _ = 0 := c.levy_zero
  lintegral_min_sq_lt_top := by
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt c.lintegral_min_sq_lt_top
  exists_exp_moment := by
    obtain ⟨r, hr, h⟩ := c.exists_exp_moment
    exact ⟨r, hr, (lintegral_mono' (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
      le_rfl).trans_lt h⟩

/-- The Lévy measure of the truncated driver is supported in `[y, ∞)`. -/
theorem truncatedCharacteristics_levy {c : Characteristics} {y : ℝ} :
    (truncatedCharacteristics c y).levy = c.levy.restrict (Ici y) := rfl

/-- The truncated driver has no positive jumps. -/
theorem truncatedCharacteristics_levy_Ioi {c : Characteristics} {y : ℝ}
    (_hy : y < 0) (hpos : c.levy (Ioi 0) = 0) :
    (truncatedCharacteristics c y).levy (Ioi 0) = 0 := by
  rw [truncatedCharacteristics_levy, Measure.restrict_apply measurableSet_Ioi]
  have hsub : Ioi (0 : ℝ) ∩ Ici y ⊆ Ioi 0 := inter_subset_left
  exact measure_mono_null hsub (by rw [hpos])

/-- The Lévy measure below a negative level is finite. -/
theorem levy_Iio_lt_top (c : Characteristics) {y : ℝ} (hy : y < 0) :
    c.levy (Iio y) < ⊤ := by
  have hmin : 0 < min (1 : ℝ) (y ^ 2) := lt_min zero_lt_one (sq_pos_of_ne_zero hy.ne)
  have hmono : ∀ x ∈ Iio y, min (1 : ℝ) (y ^ 2) ≤ min (1 : ℝ) (x ^ 2) := by
    intro x hx
    have hxy : x < y := hx
    have hx0 : x < 0 := hxy.trans hy
    have hprod : 0 < (x - y) * (x + y) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr hxy) (by linarith)
    have hx2 : y ^ 2 ≤ x ^ 2 := by nlinarith
    exact min_le_min le_rfl hx2
  have hle : c.levy (Iio y) * ENNReal.ofReal (min (1 : ℝ) (y ^ 2)) ≤
      ∫⁻ x, ENNReal.ofReal (min (1 : ℝ) (x ^ 2)) ∂c.levy := by
    calc
      c.levy (Iio y) * ENNReal.ofReal (min (1 : ℝ) (y ^ 2)) =
          ∫⁻ _ in Iio y, ENNReal.ofReal (min (1 : ℝ) (y ^ 2)) ∂c.levy := by
        rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ x in Iio y, ENNReal.ofReal (min (1 : ℝ) (x ^ 2)) ∂c.levy := by
        refine setLIntegral_mono' measurableSet_Iio fun x hx => ?_
        exact ENNReal.ofReal_le_ofReal (hmono x hx)
      _ ≤ ∫⁻ x, ENNReal.ofReal (min (1 : ℝ) (x ^ 2)) ∂c.levy := by
        simpa only [Measure.restrict_univ] using
          lintegral_mono_set (μ := c.levy)
            (f := fun x : ℝ => ENNReal.ofReal (min (1 : ℝ) (x ^ 2))) (subset_univ (Iio y))
  have hlt : c.levy (Iio y) * ENNReal.ofReal (min (1 : ℝ) (y ^ 2)) < ⊤ :=
    hle.trans_lt c.lintegral_min_sq_lt_top
  have hc : ENNReal.ofReal (min (1 : ℝ) (y ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hmin).ne'
  rcases ENNReal.mul_lt_top_iff.mp hlt with h | h | h
  · exact h.1
  · simp [h]
  · exact (hc h).elim


/-- The probability measure obtained by normalising the jumps below `y`. -/
noncomputable def levyBelowProb (c : Characteristics) (y : ℝ) (hy : y < 0)
    (hnz : c.levy (Iio y) ≠ 0) : ProbabilityMeasure ℝ :=
  ⟨(ENNReal.ofReal ((c.levy (Iio y)).toReal))⁻¹ • c.levy.restrict (Iio y),
    isProbabilityMeasure_iff.mpr (by
      have hrpos : 0 < (c.levy (Iio y)).toReal :=
        ENNReal.toReal_pos hnz (levy_Iio_lt_top c hy).ne
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      have h1 : c.levy (Iio y) = ENNReal.ofReal ((c.levy (Iio y)).toReal) :=
        (ENNReal.ofReal_toReal (levy_Iio_lt_top c hy).ne).symm
      have hmul := congrArg (fun x : ℝ≥0∞ =>
        (ENNReal.ofReal ((c.levy (Iio y)).toReal))⁻¹ * x) h1
      simpa only [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hrpos).ne'
        ENNReal.ofReal_ne_top] using hmul)⟩

/-- Integrating a bounded function against the normalised jumps multiplies by the inverse rate. -/
theorem integral_levyBelowProb {c : Characteristics} {y : ℝ} (hy : y < 0)
    (hnz : c.levy (Iio y) ≠ 0) (f : ℝ → ℝ) :
    (∫ x, f x ∂(levyBelowProb c y hy hnz : Measure ℝ)) =
      ((c.levy (Iio y)).toReal)⁻¹ * ∫ x, f x ∂(c.levy.restrict (Iio y)) := by
  have hrpos : 0 < (c.levy (Iio y)).toReal := ENNReal.toReal_pos hnz (levy_Iio_lt_top c hy).ne
  have hcoe : (levyBelowProb c y hy hnz : Measure ℝ) =
      (ENNReal.ofReal ((c.levy (Iio y)).toReal))⁻¹ • c.levy.restrict (Iio y) := rfl
  rw [hcoe, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hrpos.le]
  simp only [smul_eq_mul]

/-- Decomposing the Laplace exponent at a negative level `y` (probability form). -/
theorem psi_eq_truncated_add_prob {c : Characteristics} {y : ℝ} (hy : y < 0)
    (hnz : c.levy (Iio y) ≠ 0) {q : ℝ} (hq : 0 ≤ q) :
    c.Psi q = (truncatedCharacteristics c y).Psi q +
      ((((c.levy (Iio y)).toReal) * ∫ x, (Real.exp (q * x) - 1) ∂
        (levyBelowProb c y hy hnz : Measure ℝ) : ℝ) : EReal) := by
  let J := c.levy.restrict (Iio y)
  have : IsFiniteMeasure J := ⟨by rw [Measure.restrict_apply_univ]; exact levy_Iio_lt_top c hy⟩
  let f : ℝ → ℝ := fun x => Real.exp (q * x) - 1
  have hf : Integrable f J := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ := c.levy) (s := Iio y) measurableSet_Iio] with x hx
    have hx0 : x < 0 := hx.trans hy
    have he : Real.exp (q * x) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hq hx0.le)
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr he)]
    linarith [Real.exp_pos (q * x)]
  have hneg : ∀ᵐ x ∂J, x < 0 := by
    filter_upwards [ae_restrict_mem (μ := c.levy) (s := Iio y) measurableSet_Iio] with x hx
    exact hx.trans hy
  have hΛ : c.levy = (truncatedCharacteristics c y).levy + J := by
    rw [truncatedCharacteristics_levy]
    have hcompl : (Iio y)ᶜ = Ici y := compl_Iio
    rw [← hcompl]
    exact (Measure.restrict_compl_add_restrict (μ := c.levy) measurableSet_Iio).symm
  have hmain := C67.psi_eq_remainder_add_negative (c := c) (b := truncatedCharacteristics c y)
    J hneg hΛ rfl rfl rfl hq
  have hrew : (∫ x in Iio y, f x ∂c.levy) = ∫ x, f x ∂J := rfl
  rw [hmain, hrew, integral_levyBelowProb hy hnz f]
  have hrpos : 0 < (c.levy (Iio y)).toReal :=
    ENNReal.toReal_pos hnz (levy_Iio_lt_top c hy).ne
  congr 1
  rw [← mul_assoc, mul_inv_cancel₀ hrpos.ne', one_mul]


namespace N3

open N1 N6 N13 N28 BGW.Probability.RealWalk
open PlanarMapsGrowthFragmentations.Xi (signedJump)

/-- The cutoff of the finite-jump approximation. -/
private def approxCutoff (n : ℕ) : Set ℝ :=
  {y | ((n : ℝ) + 1)⁻¹ < min 1 (y ^ 2)}

private theorem measurableSet_approxCutoff (n : ℕ) : MeasurableSet (approxCutoff n) :=
  measurableSet_lt measurable_const (by fun_prop)

private noncomputable def approxTruncation (c : Characteristics) (n : ℕ) : FiniteMeasure ℝ :=
  ⟨c.levy.restrict (approxCutoff n), ⟨by
    rw [Measure.restrict_apply_univ]
    exact (integrable_min_sq c).measure_gt_lt_top (by positivity)⟩⟩

private noncomputable def approxJumps (c : Characteristics) (t : ℝ≥0) (n : ℕ) :
    FiniteMeasure ℝ :=
  ⟨t • (approxTruncation c n : Measure ℝ), inferInstance⟩

private noncomputable abbrev approxGaussian (c : Characteristics) (t : ℝ≥0) (n : ℕ) : Measure ℝ :=
  gaussianReal (t * (c.drift + ∫ y, compensation y ∂(approxTruncation c n : Measure ℝ))) (t * c.sigmaSq)

/-- Finite-jump Gaussian and compound Poisson approximations. -/
private noncomputable def approxMeasure (c : Characteristics) (t : ℝ≥0) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨approxGaussian c t n ∗ (BGW.Probability.compoundPoisson (approxJumps c t n) : Measure ℝ), by
    unfold approxGaussian
    infer_instance⟩

private noncomputable def approxExponent (c : Characteristics) (z : ℂ) (n : ℕ) : ℂ :=
  c.sigmaSq * z ^ 2 / 2 + c.drift * z + ∫ y in approxCutoff n, jumpTerm z y ∂c.levy

private theorem norm_jumpTerm_small' {z : ℂ} {y M : ℝ} (hM : 1 ≤ M)
    (hz : ‖z‖ ≤ M) (hy : M * |y| ≤ 1) :
    ‖jumpTerm z y‖ ≤ (M ^ 2 + M) * min 1 (y ^ 2) := by
  have hy₁ : |y| ≤ 1 := le_trans
    (by simpa using mul_le_mul_of_nonneg_right hM (abs_nonneg y)) hy
  have hh : ‖z * (y : ℂ)‖ ≤ M * |y| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have he := Complex.norm_exp_sub_one_sub_id_le (hh.trans hy)
  have hr := Real.norm_exp_sub_one_sub_id_le (by simpa using hy₁)
  have hcomp : compensation y = 1 - Real.exp y :=
    indicator_of_mem (show y ∈ Iic (1 : ℝ) from (le_abs_self y).trans hy₁) _
  have hid : jumpTerm z y =
      (Complex.exp (z * y) - 1 - z * y) - z * (Real.exp y - 1 - y : ℝ) := by
    simp only [jumpTerm, hcomp, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hid, min_eq_right (by
    rw [← sq_abs y]
    simpa using pow_le_pow_left₀ (abs_nonneg y) hy₁ 2)]
  calc
    _ ≤ ‖Complex.exp (z * y) - 1 - z * y‖ + ‖z * (Real.exp y - 1 - y : ℝ)‖ :=
      norm_sub_le _ _
    _ ≤ (M * |y|) ^ 2 + M * ‖Real.exp y - 1 - y‖ := by
      apply add_le_add (he.trans (pow_le_pow_left₀ (norm_nonneg _) hh 2))
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ ≤ (M ^ 2 + M) * y ^ 2 := by
      rw [mul_pow, sq_abs]
      simp only [Real.norm_eq_abs, sq_abs] at hr
      rw [Real.norm_eq_abs]
      calc
        _ ≤ M ^ 2 * y ^ 2 + M * y ^ 2 :=
          add_le_add_right (mul_le_mul_of_nonneg_left hr (zero_le_one.trans hM)) _
        _ = _ := by ring

/-- On a driver with jumps bounded below, the jump integrand is dominated by
`min 1 (y ^ 2)`. -/
private theorem exists_jumpTerm_bound {c : Characteristics} {y0 : ℝ}
    (hy0 : y0 ≤ 0) (hbelow : c.levy (Iio y0) = 0) (hpos : c.levy (Ioi 0) = 0) (z : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ y ∂c.levy, ‖jumpTerm z y‖ ≤ C * min 1 (y ^ 2) := by
  let M : ℝ := ‖z‖ + 1
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg z]
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hzM : ‖z‖ ≤ M := by dsimp [M]; linarith
  let d : ℝ := min 1 ((2 * M)⁻¹ ^ 2)
  have hd : 0 < d := lt_min zero_lt_one (sq_pos_of_ne_zero (by positivity))
  let B : ℝ := Real.exp (‖z‖ * |y0|) + 1 + M * (1 + Real.exp 1)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨max (M ^ 2 + M) (B / d), by positivity, ?_⟩
  have hae1 : ∀ᵐ y ∂c.levy, y0 ≤ y := by
    rw [ae_iff]
    convert hbelow using 3
    ext a
    simp only [Set.mem_ofPred_eq, not_le, Set.mem_Iio]
  have hae2 : ∀ᵐ y ∂c.levy, y ≤ 0 := by
    rw [ae_iff]
    convert hpos using 3
    ext a
    simp only [Set.mem_ofPred_eq, not_le, Set.mem_Ioi]
  filter_upwards [hae1, hae2] with y hy1 hy2
  by_cases hsmall : M * |y| ≤ 1
  · exact (norm_jumpTerm_small' hM1 hzM hsmall).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have h1 : 1 < M * |y| := lt_of_not_ge hsmall
    have hMpos : 0 < M := by positivity
    have hypos : 0 < |y| := by nlinarith [abs_nonneg y]
    have hyabs : (2 * M)⁻¹ < |y| := by
      rw [inv_eq_one_div]
      have ha : 1 / (2 * M) < 1 / M := by
        apply one_div_lt_one_div_of_lt (by positivity)
        nlinarith
      have hb : 1 / M < |y| := by
        rw [div_lt_iff₀ hMpos]
        linarith [mul_comm M |y|]
      exact ha.trans hb
    have hmin : d ≤ min 1 (y ^ 2) := by
      dsimp [d]
      have hsq : ((2 * M)⁻¹) ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) hyabs.le 2
      exact min_le_min le_rfl hsq
    have hB : ‖jumpTerm z y‖ ≤ B := by
      unfold jumpTerm
      calc
        _ ≤ ‖Complex.exp (z * y)‖ + ‖(1 : ℂ)‖ + ‖z * (compensation y : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ Real.exp (‖z‖ * |y|) + 1 + M * (1 + Real.exp 1) := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have he : ‖Complex.exp (z * y)‖ ≤ Real.exp (‖z‖ * |y|) := by
            rw [Complex.norm_exp]
            refine Real.exp_le_exp.mpr ?_
            have hre : (z * (y : ℂ)).re ≤ ‖z * (y : ℂ)‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hre
            linarith
          have hc := mul_le_mul hzM (abs_compensation_le y) (abs_nonneg _) hM0
          linarith
        _ ≤ B := by
          have hle : ‖z‖ * |y| ≤ ‖z‖ * |y0| := by
            have : |y| ≤ |y0| := by
              rw [abs_of_nonpos hy2, abs_of_nonpos hy0]
              linarith
            exact mul_le_mul_of_nonneg_left this (norm_nonneg z)
          dsimp [B]
          linarith [Real.exp_le_exp.mpr hle]
    calc
      _ ≤ B := hB
      _ = (B / d) * d := by field_simp [hd.ne']
      _ ≤ max (M ^ 2 + M) (B / d) * min 1 (y ^ 2) :=
        mul_le_mul (le_max_right _ _) hmin hd.le
          (le_trans (by positivity : (0 : ℝ) ≤ M ^ 2 + M) (le_max_left _ _))


private theorem integrable_jumpTerm_of_bound {c : Characteristics} {y0 : ℝ}
    (hy0 : y0 ≤ 0) (hbelow : c.levy (Iio y0) = 0) (hpos : c.levy (Ioi 0) = 0) (z : ℂ) :
    Integrable (jumpTerm z) c.levy := by
  obtain ⟨C, hC0, hC⟩ := exists_jumpTerm_bound hy0 hbelow hpos z
  refine ((integrable_min_sq c).const_mul C).mono' (measurable_jumpTerm z).aestronglyMeasurable ?_
  filter_upwards [hC] with y hy
  simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC0 (le_min zero_le_one (sq_nonneg y)))] using hy

private theorem integrable_compensation_trunc {c : Characteristics} (n : ℕ) :
    Integrable compensation (approxTruncation c n : Measure ℝ) :=
  (integrable_const (1 + Real.exp 1)).mono' measurable_compensation.aestronglyMeasurable
    (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using abs_compensation_le y)

private theorem ae_approxTrunc_le_zero {c : Characteristics}
    (hpos : c.levy (Ioi 0) = 0) (n : ℕ) :
    ∀ᵐ x ∂(approxTruncation c n : Measure ℝ), x ≤ 0 := by
  change ∀ᵐ x ∂(c.levy.restrict (approxCutoff n)), x ≤ 0
  rw [ae_restrict_iff' (measurableSet_approxCutoff n)]
  have h : ∀ᵐ x ∂c.levy, x ≤ 0 := by
    rw [ae_iff]
    convert hpos using 3
    ext a
    simp
  filter_upwards [h] with x hx _
  exact hx

private theorem ae_approxTrunc_ge {c : Characteristics} {y0 : ℝ}
    (hbelow : c.levy (Iio y0) = 0) (n : ℕ) :
    ∀ᵐ x ∂(approxTruncation c n : Measure ℝ), y0 ≤ x := by
  change ∀ᵐ x ∂(c.levy.restrict (approxCutoff n)), y0 ≤ x
  rw [ae_restrict_iff' (measurableSet_approxCutoff n)]
  have h : ∀ᵐ x ∂c.levy, y0 ≤ x := by
    rw [ae_iff]
    convert hbelow using 3
    ext a
    simp
  filter_upwards [h] with x hx _
  exact hx

private theorem integrable_exp_approxTrunc {c : Characteristics} {y0 : ℝ}
    (hbelow : c.levy (Iio y0) = 0) (hpos : c.levy (Ioi 0) = 0) (n : ℕ) (q : ℝ) :
    Integrable (fun x : ℝ => Real.exp (q * x)) (approxTruncation c n : Measure ℝ) := by
  let B : ℝ := max 1 (Real.exp (q * y0))
  have hB : 0 ≤ B := by dsimp [B]; exact le_trans zero_le_one (le_max_left _ _)
  refine (integrable_const B).mono' (by fun_prop) ?_
  filter_upwards [ae_approxTrunc_ge (c := c) hbelow n, ae_approxTrunc_le_zero (c := c) hpos n]
    with x hx1 hx2
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hq : 0 ≤ q
  · have : q * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq hx2
    exact (Real.exp_le_one_iff.mpr this).trans (le_max_left _ _)
  · have hq' : q ≤ 0 := le_of_not_ge hq
    have : q * x ≤ q * y0 := mul_le_mul_of_nonpos_left hx1 hq'
    exact (Real.exp_le_exp.mpr this).trans (le_max_right _ _)

private theorem integrable_exp_approxJumps {c : Characteristics} {y0 : ℝ}
    (hbelow : c.levy (Iio y0) = 0) (hpos : c.levy (Ioi 0) = 0) (t : ℝ≥0) (n : ℕ) (q : ℝ) :
    Integrable (fun x : ℝ => Real.exp (q * x)) (approxJumps c t n : Measure ℝ) := by
  change Integrable _ (t • (approxTruncation c n : Measure ℝ))
  rw [← Measure.coe_nnreal_smul]
  exact (integrable_exp_approxTrunc hbelow hpos n q).smul_measure ENNReal.coe_ne_top

private theorem integrable_exp_approxMeasure {c : Characteristics} {y0 : ℝ}
    (hbelow : c.levy (Iio y0) = 0) (hpos : c.levy (Ioi 0) = 0) (t : ℝ≥0) (n : ℕ) (q : ℝ) :
    Integrable (fun x : ℝ => Real.exp (q * x)) (approxMeasure c t n : Measure ℝ) :=
  integrable_exp_conv _ _ q (integrable_exp_mul_gaussianReal q)
    (integrable_exp_compoundPoisson _ _ (integrable_exp_approxJumps hbelow hpos t n q))

private theorem integral_exp_sub_one' {c : Characteristics} {y0 : ℝ}
    (hy0 : y0 ≤ 0) (hbelow : c.levy (Iio y0) = 0) (hpos : c.levy (Ioi 0) = 0)
    {z : ℂ} (n : ℕ) :
    (∫ y, (Complex.exp (z * y) - 1) ∂(approxTruncation c n : Measure ℝ)) =
      (∫ y, jumpTerm z y ∂(approxTruncation c n : Measure ℝ)) -
        z * (∫ y, compensation y ∂(approxTruncation c n : Measure ℝ) : ℝ) := by
  have hc := integrable_compensation_trunc (c := c) n
  have hj := (integrable_jumpTerm_of_bound hy0 hbelow hpos z).restrict (s := approxCutoff n)
  rw [← integral_complex_ofReal, ← integral_const_mul]
  calc
    _ = ∫ y, (jumpTerm z y - z * (compensation y : ℂ)) ∂(approxTruncation c n : Measure ℝ) := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by unfold jumpTerm; ring
    _ = _ := integral_sub hj (hc.ofReal.const_mul z)

private theorem complexMGF_approxMeasure {c : Characteristics} {y0 : ℝ}
    (hy0 : y0 ≤ 0) (hbelow : c.levy (Iio y0) = 0) (hpos : c.levy (Ioi 0) = 0)
    (t : ℝ≥0) (n : ℕ) (z : ℂ) :
    complexMGF id (approxMeasure c t n : Measure ℝ) z =
      Complex.exp ((t : ℝ) * approxExponent c z n) := by
  change complexMGF id (approxGaussian c t n ∗
    (BGW.Probability.compoundPoisson (approxJumps c t n) : Measure ℝ)) z = _
  rw [complexMGF_conv, complexMGF_compoundPoisson _ _
    (integrable_exp_approxJumps hbelow hpos t n z.re)]
  unfold approxGaussian
  rw [complexMGF_id_gaussianReal, ← Complex.exp_add]
  congr 1
  have hJ : (approxJumps c t n : Measure ℝ) = t • (approxTruncation c n : Measure ℝ) := rfl
  rw [hJ, ← Measure.coe_nnreal_smul, integral_smul_measure, ENNReal.coe_toReal,
    integral_exp_sub_one' hy0 hbelow hpos n]
  unfold approxExponent
  change _ = (t : ℝ) * (c.sigmaSq * z ^ 2 / 2 + c.drift * z +
    ∫ y, jumpTerm z y ∂(approxTruncation c n : Measure ℝ))
  simp only [Complex.real_smul, NNReal.coe_mul]
  push_cast
  ring

private theorem tendsto_approxExponent {c : Characteristics} {y0 : ℝ}
    (hy0 : y0 ≤ 0) (hbelow : c.levy (Iio y0) = 0) (hpos : c.levy (Ioi 0) = 0) (z : ℂ) :
    Tendsto (approxExponent c z) atTop (𝓝 (exponent c z)) := by
  have hj := integrable_jumpTerm_of_bound hy0 hbelow hpos z
  have hi : Tendsto (fun n => ∫ y in approxCutoff n, jumpTerm z y ∂c.levy) atTop
      (𝓝 (∫ y, jumpTerm z y ∂c.levy)) := by
    simp_rw [← integral_indicator (measurableSet_approxCutoff _)]
    refine tendsto_integral_of_dominated_convergence (fun y => ‖jumpTerm z y‖)
      (fun n => (hj.indicator (measurableSet_approxCutoff n)).aestronglyMeasurable) hj.norm ?_ ?_
    · intro n
      exact ae_of_all _ fun y => norm_indicator_le_norm_self _ _
    · refine ae_of_all _ fun y => ?_
      by_cases hy : y = 0
      · subst y
        have h0 : jumpTerm z 0 = 0 := by simp [jumpTerm, compensation]
        have hall (n : ℕ) : (approxCutoff n).indicator (jumpTerm z) 0 = 0 := by
          by_cases h : (0 : ℝ) ∈ approxCutoff n
          · rw [indicator_of_mem h, h0]
          · exact indicator_of_notMem h _
        simp only [hall, h0]
        exact tendsto_const_nhds
      · have hpos' : 0 < min 1 (y ^ 2) := lt_min zero_lt_one (sq_pos_of_ne_zero hy)
        have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
              tendsto_natCast_atTop_atTop)
        exact tendsto_const_nhds.congr' <| (hinv.eventually (eventually_lt_nhds hpos')).mono
          fun n hn => (indicator_of_mem (show y ∈ approxCutoff n from hn) _).symm
  exact tendsto_const_nhds.add hi


/-- The real part of the complex exponent of the truncated driver at a real argument. -/
theorem exponent_truncated_real (c : Characteristics) {y : ℝ} (hy : y < 0)
    (hpos : c.levy (Ioi 0) = 0) (hk : c.killing = 0) (q : ℝ) :
    N1.exponent (truncatedCharacteristics c y) (q : ℂ) =
      (((truncatedCharacteristics c y).Psi q).toReal : ℂ) := by
  let cy := truncatedCharacteristics c y
  have hposy : cy.levy (Ioi 0) = 0 := truncatedCharacteristics_levy_Ioi hy hpos
  have hbelowy : cy.levy (Iio y) = 0 := by
    rw [truncatedCharacteristics_levy, Measure.restrict_apply measurableSet_Iio]
    have h := show Iio y ∩ Ici y = ∅ from by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ici, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hlt hge => (not_le_of_gt hlt) hge
    rw [h, measure_empty]
  have hIoi1 : cy.levy (Ioi (1 : ℝ)) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hposy
    exact lt_trans zero_lt_one hx
  have hzero : cy.levy.restrict (Ioi (1 : ℝ)) = 0 := Measure.restrict_eq_zero.mpr hIoi1
  have hj : Integrable (jumpTerm (q : ℂ)) cy.levy :=
    integrable_jumpTerm_of_bound hy.le hbelowy hposy (q : ℂ)
  have hB0 : (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (q * x) - 1) ∂cy.levy) = 0 := by
    rw [hzero, lintegral_zero_measure]
  have hIoi : (∫ x in Ioi (1 : ℝ), jumpTerm (q : ℂ) x ∂cy.levy) = 0 := by
    rw [hzero, integral_zero_measure]
  let A := ∫ x in Iic (1 : ℝ), (Real.exp (q * x) - 1 + q * (1 - Real.exp x)) ∂cy.levy
  have hleft : (∫ x in Iic (1 : ℝ), jumpTerm (q : ℂ) x ∂cy.levy) = (A : ℂ) := by
    dsimp only [A]
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Iic
    intro x hx
    simp [jumpTerm, compensation, indicator_of_mem hx, Complex.ofReal_exp]
  have hsplit := integral_add_compl (measurableSet_Iic (a := (1 : ℝ))) hj
  rw [compl_Iic, hleft, hIoi] at hsplit
  have hPsi2 : cy.Psi q = ((cy.sigmaSq * q ^ 2 / 2 + cy.drift * q + A : ℝ) : EReal) := by
    unfold Characteristics.Psi
    rw [show cy.killing = 0 from hk, hB0]
    simp only [NNReal.coe_zero, neg_zero, zero_add, ENNReal.toEReal_zero, add_zero]
    congr 1
  have hPsi : ((cy.Psi q).toReal : ℝ) = cy.sigmaSq * q ^ 2 / 2 + cy.drift * q + A := by
    rw [hPsi2]
    exact EReal.toReal_coe _
  unfold N1.exponent
  rw [← hsplit, hPsi]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring


private theorem jumpTerm_bound_uniform {c : Characteristics} {y0 : ℝ}
    (hy0 : y0 ≤ 0) (hbelow : c.levy (Iio y0) = 0) (hpos : c.levy (Ioi 0) = 0)
    {M : ℝ} (hM1 : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ M → ∀ᵐ y ∂c.levy,
      ‖jumpTerm z y‖ ≤ C * min 1 (y ^ 2) := by
  let d : ℝ := min 1 ((2 * M)⁻¹ ^ 2)
  have hd : 0 < d := lt_min zero_lt_one (sq_pos_of_ne_zero (by positivity))
  let B : ℝ := Real.exp (M * |y0|) + 1 + M * (1 + Real.exp 1)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨max (M ^ 2 + M) (B / d), by positivity, fun z hz => ?_⟩
  have hzM : ‖z‖ ≤ M := hz
  have hae1 : ∀ᵐ y ∂c.levy, y0 ≤ y := by
    rw [ae_iff]
    convert hbelow using 3
    ext a
    simp
  have hae2 : ∀ᵐ y ∂c.levy, y ≤ 0 := by
    rw [ae_iff]
    convert hpos using 3
    ext a
    simp
  filter_upwards [hae1, hae2] with y hy1 hy2
  by_cases hsmall : M * |y| ≤ 1
  · exact (norm_jumpTerm_small' hM1 hzM hsmall).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have h1 : 1 < M * |y| := lt_of_not_ge hsmall
    have hMpos : 0 < M := by positivity
    have hypos : 0 < |y| := by nlinarith [abs_nonneg y]
    have hyabs : (2 * M)⁻¹ < |y| := by
      rw [inv_eq_one_div]
      have ha : 1 / (2 * M) < 1 / M := by
        apply one_div_lt_one_div_of_lt (by positivity)
        nlinarith
      have hb : 1 / M < |y| := by
        rw [div_lt_iff₀ hMpos]
        linarith [mul_comm M |y|]
      exact ha.trans hb
    have hmin : d ≤ min 1 (y ^ 2) := by
      dsimp [d]
      have hsq : ((2 * M)⁻¹) ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) hyabs.le 2
      exact min_le_min le_rfl hsq
    have hB : ‖jumpTerm z y‖ ≤ B := by
      unfold jumpTerm
      calc
        _ ≤ ‖Complex.exp (z * y)‖ + ‖(1 : ℂ)‖ + ‖z * (compensation y : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ Real.exp (M * |y|) + 1 + M * (1 + Real.exp 1) := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have he : ‖Complex.exp (z * y)‖ ≤ Real.exp (M * |y|) := by
            rw [Complex.norm_exp]
            refine Real.exp_le_exp.mpr ?_
            have hre : (z * (y : ℂ)).re ≤ ‖z * (y : ℂ)‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hre
            nlinarith [abs_nonneg y, hzM, abs_nonneg y]
          have hc := mul_le_mul hzM (abs_compensation_le y) (abs_nonneg _) (zero_le_one.trans hM1)
          linarith
        _ ≤ B := by
          have hle : M * |y| ≤ M * |y0| := by
            have : |y| ≤ |y0| := by
              rw [abs_of_nonpos hy2, abs_of_nonpos hy0]
              linarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
          dsimp [B]
          linarith [Real.exp_le_exp.mpr hle]
    calc
      _ ≤ B := hB
      _ = (B / d) * d := by field_simp [hd.ne']
      _ ≤ max (M ^ 2 + M) (B / d) * min 1 (y ^ 2) :=
        mul_le_mul (le_max_right _ _) hmin hd.le
          (le_trans (by positivity : (0 : ℝ) ≤ M ^ 2 + M) (le_max_left _ _))

/-- The complex exponent of a driver with jumps bounded below is continuous. -/
theorem continuous_exponent_truncated (c : Characteristics) {y : ℝ} (hy : y < 0)
    (hpos : c.levy (Ioi 0) = 0) (_hk : c.killing = 0) :
    Continuous (N1.exponent (truncatedCharacteristics c y)) := by
  let cy := truncatedCharacteristics c y
  have hposy : cy.levy (Ioi 0) = 0 := truncatedCharacteristics_levy_Ioi hy hpos
  have hbelowy : cy.levy (Iio y) = 0 := by
    rw [truncatedCharacteristics_levy, Measure.restrict_apply measurableSet_Iio]
    have h := show Iio y ∩ Ici y = ∅ from by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ici, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hlt hge => (not_le_of_gt hlt) hge
    rw [h, measure_empty]
  have hpoly : Continuous (fun z : ℂ => cy.sigmaSq * z ^ 2 / 2 + cy.drift * z) := by fun_prop
  have hint : Continuous (fun z : ℂ => ∫ x, jumpTerm z x ∂cy.levy) := by
    rw [continuous_iff_continuousAt]
    intro z0
    let M : ℝ := ‖z0‖ + 2
    have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg z0]
    obtain ⟨C, hC0, hC⟩ := jumpTerm_bound_uniform hy.le hbelowy hposy hM1
    have hbound : Integrable (fun x : ℝ => C * min 1 (x ^ 2)) cy.levy :=
      (integrable_min_sq cy).const_mul C
    have hcont : ∀ᵐ x ∂cy.levy, Continuous fun z : ℂ => jumpTerm z x :=
      ae_of_all _ fun x => continuous_jumpTerm x
    have hneigh : ∀ᶠ z in 𝓝 z0, ‖z‖ ≤ M := by
      have : Metric.ball z0 1 ∈ 𝓝 z0 := Metric.ball_mem_nhds z0 zero_lt_one
      filter_upwards [this] with z hz
      have hdist : ‖z - z0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - z0‖ + ‖z0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - z0) z0
      calc
        ‖z‖ ≤ ‖z - z0‖ + ‖z0‖ := htri
        _ ≤ 1 + ‖z0‖ := by linarith
        _ ≤ M := by dsimp [M]; linarith [norm_nonneg z0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ => C * min 1 (x ^ 2))
      (Eventually.of_forall fun z => (measurable_jumpTerm z).aestronglyMeasurable) ?_
      hbound ?_
    · filter_upwards [hneigh] with z hz
      exact hC z hz
    · exact ae_of_all _ fun x => (continuous_jumpTerm x).continuousAt.tendsto
  exact hpoly.add hint


/-- The exponential moment of a driver with jumps bounded below at any real
exponent, including negative ones, is given by its Laplace exponent. -/
theorem mgf_truncated_driver {c : Characteristics} {y : ℝ} (hy : y < 0)
    (hpos : c.levy (Ioi 0) = 0) (hk : c.killing = 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {η : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hη : IsDriver (truncatedCharacteristics c y) η ζ μ) (t : ℝ≥0) (q : ℝ) :
    mgf (fun ω => η ω t) μ q =
      Real.exp ((t : ℝ) * (((truncatedCharacteristics c y).Psi q).toReal)) := by
  let _ : IsProbabilityMeasure μ := hη.isProbabilityMeasure
  let cy := truncatedCharacteristics c y
  let tr : ℝ := t
  have hposy : cy.levy (Ioi 0) = 0 := truncatedCharacteristics_levy_Ioi hy hpos
  have hbelowy : cy.levy (Iio y) = 0 := by
    rw [truncatedCharacteristics_levy, Measure.restrict_apply measurableSet_Iio]
    have h := show Iio y ∩ Ici y = ∅ from by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ici, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hlt hge => (not_le_of_gt hlt) hge
    rw [h, measure_empty]
  let P (n : ℕ) := approxMeasure cy t n
  let a : ℝ → ℂ := fun u => Complex.exp (tr * exponent cy ((u : ℂ) * Complex.I))
  have ha : ContinuousAt a 0 := by
    dsimp [a]
    refine Complex.continuous_exp.continuousAt.comp ?_
    exact continuousAt_const.mul (((continuous_exponent_truncated c hy hpos hk).comp
      (by fun_prop : Continuous fun u : ℝ => (u : ℂ) * Complex.I)).continuousAt)
  have hcharP : ∀ u : ℝ, Tendsto (fun n => charFun (P n : Measure ℝ) u) atTop (𝓝 (a u)) := by
    intro u
    have hlim := tendsto_approxExponent (c := cy) hy.le hbelowy hposy ((u : ℂ) * Complex.I)
    have hlim2 : Tendsto (fun n => Complex.exp (tr * approxExponent cy ((u : ℂ) * Complex.I) n))
        atTop (𝓝 (Complex.exp (tr * exponent cy ((u : ℂ) * Complex.I)))) :=
      (Complex.continuous_exp.tendsto _).comp (hlim.const_mul (tr : ℂ))
    have heq (n : ℕ) : charFun (P n : Measure ℝ) u =
        Complex.exp (tr * approxExponent cy ((u : ℂ) * Complex.I) n) := by
      rw [← complexMGF_id_mul_I]
      exact complexMGF_approxMeasure hy.le hbelowy hposy t n _
    exact hlim2.congr fun n => (heq n).symm
  obtain ⟨ν, hνchar, hνlim⟩ :=
    exists_weakLimit_of_charFun (P := P) ha hcharP
  have hηchar : ∀ u : ℝ, charFun (μ.map (fun ω => η ω t)) u = a u := by
    intro u
    have hη0 : (fun ω => η ω t) = fun ω => η ω t - η ω 0 := by
      funext ω
      rw [hη.zero ω, sub_zero]
    rw [hη0]
    have h := N4.charFun_map_increment hη (s := 0) (t := t) zero_le u
    simpa [a, cy, tr] using h
  have hlaw : μ.map (fun ω => η ω t) = (ν : Measure ℝ) := by
    have : IsProbabilityMeasure (μ.map (fun ω => η ω t)) :=
      (Measure.isProbabilityMeasure_map_iff (hη.measurable t).aemeasurable).2 inferInstance
    apply Measure.ext_of_charFun
    funext u
    rw [hηchar u, ← hνchar u]
  have hmgf_map : mgf (fun ω => η ω t) μ q = mgf id (μ.map (fun ω => η ω t)) q := by
    have hmeas : AEMeasurable (fun ω => η ω t) μ := (hη.measurable t).aemeasurable
    have hX : AEStronglyMeasurable (fun x : ℝ => Real.exp (q * id x))
        (μ.map (fun ω => η ω t)) := by fun_prop
    exact (mgf_map (μ := μ) (Y := fun ω => η ω t) (X := id) hmeas (t := q) hX).symm
  rw [hmgf_map, hlaw]
  -- Now compute the mgf of ν by tilting the approximations.
  have hmom : Tendsto (fun n => mgf id (P n : Measure ℝ) q) atTop
      (𝓝 (Real.exp (tr * ((cy.Psi q).toReal)))) := by
    have hlim := tendsto_approxExponent (c := cy) hy.le hbelowy hposy (q : ℂ)
    have hlim2 : Tendsto (fun n => Complex.exp (tr * approxExponent cy (q : ℂ) n))
        atTop (𝓝 (Complex.exp (tr * exponent cy (q : ℂ)))) :=
      (Complex.continuous_exp.tendsto _).comp (hlim.const_mul (tr : ℂ))
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hlim2
    have heq (n : ℕ) : mgf id (P n : Measure ℝ) q =
        (Complex.exp (tr * approxExponent cy (q : ℂ) n)).re := by
      have h := complexMGF_approxMeasure hy.le hbelowy hposy t n (q : ℂ)
      rw [complexMGF_ofReal] at h
      have := congrArg Complex.re h
      simpa using this
    have htarget : (Complex.exp (tr * exponent cy (q : ℂ))).re =
        Real.exp (tr * ((cy.Psi q).toReal)) := by
      rw [exponent_truncated_real c hy hpos hk q, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
    rw [← htarget]
    exact hre.congr fun n => (heq n).symm
  -- convergence of the tilted approximations
  have hint (n : ℕ) : Integrable (fun x : ℝ => Real.exp (q * x)) (P n : Measure ℝ) :=
    integrable_exp_approxMeasure hbelowy hposy t n q
  let Q (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨(P n : Measure ℝ).tilted (fun x => q * x), isProbabilityMeasure_tilted (hint n)⟩
  have hQeq : ∀ n, (Q n : Measure ℝ) = (P n : Measure ℝ).tilted (fun x => q * x) := fun _ => rfl
  have hQlim : ∃ Q₀ : ProbabilityMeasure ℝ, Tendsto Q atTop (𝓝 Q₀) := by
    let aQ : ℝ → ℂ := fun u =>
      Complex.exp (tr * (exponent cy ((q : ℂ) + (u : ℂ) * Complex.I) - exponent cy (q : ℂ)))
    have haQ : ContinuousAt aQ 0 := by
      dsimp [aQ]
      refine Complex.continuous_exp.continuousAt.comp ?_
      refine continuousAt_const.mul (ContinuousAt.sub ?_ continuousAt_const)
      exact ((continuous_exponent_truncated c hy hpos hk).comp
        (by fun_prop : Continuous fun u : ℝ => (q : ℂ) + (u : ℂ) * Complex.I)).continuousAt
    have hcharQ : ∀ u : ℝ, Tendsto (fun n => charFun (Q n : Measure ℝ) u) atTop (𝓝 (aQ u)) := by
      intro u
      have hchar (n : ℕ) : charFun (Q n : Measure ℝ) u =
          Complex.exp (tr * approxExponent cy ((q : ℂ) + (u : ℂ) * Complex.I) n) /
            Complex.exp (tr * approxExponent cy (q : ℂ) n) := by
        have hnum := complexMGF_approxMeasure hy.le hbelowy hposy t n ((q : ℂ) + (u : ℂ) * Complex.I)
        have hden : ((mgf id (P n : Measure ℝ) q : ℝ) : ℂ) =
            Complex.exp (tr * approxExponent cy (q : ℂ) n) := by
          rw [← complexMGF_ofReal]
          exact complexMGF_approxMeasure hy.le hbelowy hposy t n (q : ℂ)
        rw [hQeq n, N1.charFun_tilted, hnum, hden]
      have hlim1 := tendsto_approxExponent (c := cy) hy.le hbelowy hposy
        ((q : ℂ) + (u : ℂ) * Complex.I)
      have hlim2 := tendsto_approxExponent (c := cy) hy.le hbelowy hposy (q : ℂ)
      have hexp1 : Tendsto (fun n => Complex.exp (tr *
          approxExponent cy ((q : ℂ) + (u : ℂ) * Complex.I) n)) atTop
          (𝓝 (Complex.exp (tr * exponent cy ((q : ℂ) + (u : ℂ) * Complex.I)))) :=
        (Complex.continuous_exp.tendsto _).comp (hlim1.const_mul (tr : ℂ))
      have hexp2 : Tendsto (fun n => Complex.exp (tr * approxExponent cy (q : ℂ) n)) atTop
          (𝓝 (Complex.exp (tr * exponent cy (q : ℂ)))) :=
        (Complex.continuous_exp.tendsto _).comp (hlim2.const_mul (tr : ℂ))
      have hquot := hexp1.div hexp2 (Complex.exp_ne_zero _)
      have haQeq : Complex.exp (tr * exponent cy ((q : ℂ) + (u : ℂ) * Complex.I)) /
          Complex.exp (tr * exponent cy (q : ℂ)) = aQ u := by
        dsimp [aQ]
        rw [← Complex.exp_sub]
        congr 1
        ring
      have hfun : (fun n => charFun (Q n : Measure ℝ) u) =
          fun n => Complex.exp (tr * approxExponent cy ((q : ℂ) + (u : ℂ) * Complex.I) n) /
            Complex.exp (tr * approxExponent cy (q : ℂ) n) := by
        funext n
        exact hchar n
      rw [hfun, ← haQeq]
      exact hquot
    obtain ⟨Q₀, _, hQ₀⟩ := exists_weakLimit_of_charFun (P := Q) haQ hcharQ
    exact ⟨Q₀, hQ₀⟩
  obtain ⟨Q₀, hQ₀⟩ := hQlim
  exact N1.mgf_of_tendsto_tilted q (Real.exp (tr * ((cy.Psi q).toReal)))
    (Real.exp_pos _) hνlim hQ₀ hQeq hmom hint


/-- If the sum of `q`-powers of the negative jumps is finite (for `q > 0`) and
there are infinitely many negative jumps, then every rank is attained. -/
theorem forall_exists_isRankedNegJump_of_infinite {f : Path} {q : ℝ} (hq : 0 < q)
    (hfin : jumpPowerSum f q ⊤ ≠ ⊤)
    (hinf : {s : ℝ≥0 | 0 < negJump f s}.Infinite) :
    ∀ j : ℕ, ∃ s : ℝ≥0, IsRankedNegJump f j s := by
  classical
  let S : Set ℝ≥0 := {s | 0 < negJump f s}
  have hS_inf : S.Infinite := hinf
  let rank : {s : ℝ≥0 // s ∈ S} → ℕ := fun s =>
    (exists_rank_of_jumpPowerSum_ne_top hq.le hfin s.2).choose
  have hrank_spec (s : {s : ℝ≥0 // s ∈ S}) : IsRankedNegJump f (rank s) s.1 :=
    (exists_rank_of_jumpPowerSum_ne_top hq.le hfin s.2).choose_spec
  have hrank_inj : Function.Injective rank := by
    intro a b hab
    apply Subtype.ext
    apply isRankedNegJump_unique (hrank_spec a)
    rw [hab]
    exact hrank_spec b
  -- For every `j`, there is a jump of some rank `k ≥ j`.
  have hex_ge (j : ℕ) : ∃ s : {s : ℝ≥0 // s ∈ S}, j ≤ rank s := by
    by_contra h
    push Not at h
    have _ : Infinite {s : ℝ≥0 // s ∈ S} := hS_inf.to_subtype
    have hfin_range : ((fun s : {s : ℝ≥0 // s ∈ S} => rank s) '' Set.univ).Finite := by
      refine (Finset.finite_toSet (Finset.range j)).subset ?_
      rintro n ⟨s, _, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (h s))
    exact (Set.infinite_univ (α := {s : ℝ≥0 // s ∈ S})).image hrank_inj.injOn hfin_range
  intro j
  obtain ⟨s, hs⟩ := hex_ge j
  let k := rank s
  have hkj : k = j ∨ j < k := by
    rcases eq_or_lt_of_le hs with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  rcases hkj with hkj | hjk
  · exact ⟨s.1, by simpa [show rank s = j from hkj] using hrank_spec s⟩
  let P : Set ℝ≥0 :=
    {t | negJump f s.1 < negJump f t ∨ (negJump f t = negJump f s.1 ∧ s.1 < t)}
  have hP : P.encard = k := (hrank_spec s).2
  have hPfin : P.Finite := Set.finite_of_encard_eq_coe hP
  have hsubS : P ⊆ S := by
    intro t ht
    have hpos : 0 < negJump f s.1 := s.2
    rcases ht with hlt | ⟨he, _⟩
    · exact hpos.trans hlt
    · simpa [S, he] using hpos
  let rP (t : P) : ℕ := rank ⟨t.1, hsubS t.2⟩
  have hrP_spec (t : P) : IsRankedNegJump f (rP t) t.1 := hrank_spec ⟨t.1, hsubS t.2⟩
  have hrP_inj : Function.Injective rP := by
    intro a b hab
    apply Subtype.ext
    apply isRankedNegJump_unique (hrP_spec a)
    rw [hab]
    exact hrP_spec b
  have hrP_lt (t : P) : rP t < k := by
    let Q : Set ℝ≥0 :=
      {u | negJump f t.1 < negJump f u ∨ (negJump f u = negJump f t.1 ∧ t.1 < u)}
    have hQsub : Q ⊆ P := by
      intro u hu
      rcases hu with htu | ⟨heu, htu⟩
      · rcases t.2 with hst | ⟨het, hst⟩
        · exact Or.inl (hst.trans htu)
        · exact Or.inl (by rw [← het]; exact htu)
      · rcases t.2 with hst | ⟨het, hst⟩
        · exact Or.inl (by rw [heu]; exact hst)
        · exact Or.inr ⟨by rw [heu, het], hst.trans htu⟩
    have htP : t.1 ∈ P := t.2
    have htnotQ : t.1 ∉ Q := by
      rintro (hlt | ⟨_, hlt⟩) <;> exact (lt_irrefl _ hlt).elim
    have hQssub : Q ⊂ P :=
      (Set.ssubset_iff_of_subset hQsub).mpr ⟨t.1, htP, htnotQ⟩
    have hQfin : Q.Finite := by
      have hQsub' : Q ⊆ {u | negJump f t.1 < negJump f u ∨
          (negJump f u = negJump f t.1 ∧ t.1 < u)} := subset_rfl
      exact Set.finite_of_encard_eq_coe (hrP_spec t).2
    have hlt := hQfin.encard_lt_encard hQssub
    rw [hP] at hlt
    have hQenc : Q.encard = (rP t : ℕ∞) := (hrP_spec t).2
    rw [hQenc] at hlt
    exact_mod_cast hlt
  let _ : Fintype P := hPfin.fintype
  have hcardP : Fintype.card P = k := by
    have hcast : (Fintype.card P : ℕ∞) = (k : ℕ∞) := by
      have h1 : (Fintype.card P : ℕ∞) = P.encard := by
        rw [Set.encard_eq_coe_toFinset_card P, Set.toFinset_card]
      rw [h1, hP]
    exact Nat.cast_injective hcast
  let F : Finset ℕ := Finset.univ.image rP
  have hFcard : F.card = k := by
    rw [Finset.card_image_of_injective _ hrP_inj]
    exact hcardP
  have hFsub : F ⊆ Finset.range k := by
    intro n hn
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (hrP_lt t)
  have hFeq : F = Finset.range k := by
    apply Finset.eq_of_subset_of_card_le hFsub
    simp [hFcard]
  have hjmem : j ∈ F := by
    rw [hFeq]
    exact Finset.mem_range.mpr hjk
  obtain ⟨t, _, hrt⟩ := Finset.mem_image.mp hjmem
  refine ⟨t.1, ?_⟩
  rw [← hrt]
  exact hrP_spec t


/-- If the Lévy measure has infinite mass near zero from below, some negative
level cuts off a nonzero part of it. -/
theorem exists_neg_cutoff {c : Characteristics} (hinf : c.levy (Iio 0) = ⊤) :
    ∃ y : ℝ, y < 0 ∧ c.levy (Iio y) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hU : c.levy (Iio 0) = 0 := by
    have hcover : Iio (0 : ℝ) = ⋃ n : ℕ, Iio (-(1 / (n + 1 : ℝ))) := by
      ext x
      simp only [mem_Iio, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < -x by linarith)
        refine ⟨n, ?_⟩
        have hpos : 0 < (n + 1 : ℝ) := by positivity
        linarith
      · rintro ⟨n, hn⟩
        have hpos : 0 < (n + 1 : ℝ) := by positivity
        have hpos' : 0 < (1 : ℝ) / (n + 1) := one_div_pos.mpr hpos
        linarith
    rw [hcover]
    exact measure_iUnion_null fun n => hcon (-(1 / (n + 1 : ℝ))) (by
      have hpos : 0 < (n + 1 : ℝ) := by positivity
      have hpos' : 0 < (1 : ℝ) / (n + 1) := one_div_pos.mpr hpos
      linarith)
  simp [hinf] at hU


/-- The rates of negative marks can exceed the exponents of the residual drivers. -/
theorem exists_cutoff_exponent_lt_rate {c : Characteristics}
    (hinf : c.levy (Iio 0) = ⊤) (hpos : c.levy (Ioi 0) = 0)
    (hk : c.killing = 0) {q : ℝ} (hq : q ≤ 0) :
    ∃ y < 0, c.levy (Iio y) ≠ 0 ∧
      ((truncatedCharacteristics c y).Psi q).toReal < (c.levy (Iio y)).toReal := by
  let c₀ := truncatedCharacteristics c (-1)
  have hlo : c₀.levy (Iio (-1)) = 0 := by
    change (c.levy.restrict (Ici (-1))) (Iio (-1)) = 0
    rw [Measure.restrict_apply measurableSet_Iio, disjoint_iff_inter_eq_empty.mp (Iio_disjoint_Ici le_rfl),
      measure_empty]
  let f := jumpTerm (q : ℂ)
  have hf : Integrable f c₀.levy :=
    integrable_jumpTerm_of_bound (by norm_num) hlo
      (truncatedCharacteristics_levy_Ioi (by norm_num) hpos) _
  let B : ℝ := max 0 (c.sigmaSq * q ^ 2 / 2 + c.drift * q + ∫ x, ‖f x‖ ∂c₀.levy)
  have hB : 0 ≤ B := le_max_left _ _
  let a (n : ℕ) : ℝ := -(1 / ((n : ℝ) + 1))
  have ha (n : ℕ) : a n < 0 := neg_lt_zero.mpr (by positivity)
  have ha₁ (n : ℕ) : -1 ≤ a n := by
    dsimp [a]
    have h : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
    linarith
  have ha_mono : Monotone a := by
    intro m n hmn
    dsimp [a]
    exact neg_le_neg (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have hcover : Iio (0 : ℝ) = ⋃ n, Iio (a n) := by
    ext x
    simp only [mem_Iio, mem_iUnion]
    refine ⟨fun hx => ?_, fun ⟨n, hn⟩ => hn.trans (ha n)⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < -x by linarith)
    exact ⟨n, by dsimp [a]; linarith⟩
  have hs : (⨆ n, c.levy (Iio (a n))) = ⊤ := by
    calc
      _ = c.levy (⋃ n, Iio (a n)) := ((monotone_Iio.comp ha_mono).measure_iUnion).symm
      _ = ⊤ := by rw [← hcover, hinf]
  obtain ⟨n, hn⟩ : ∃ n, ENNReal.ofReal B < c.levy (Iio (a n)) := by
    apply lt_iSup_iff.mp
    rw [hs]
    exact ENNReal.ofReal_lt_top
  let y := a n
  have hy : y < 0 := ha n
  have hr : B < (c.levy (Iio y)).toReal := by
    simpa [ENNReal.toReal_ofReal hB] using
      ENNReal.toReal_strict_mono (levy_Iio_lt_top c hy).ne hn
  refine ⟨y, hy, (zero_le.trans_lt hn).ne', ?_⟩
  let cy := truncatedCharacteristics c y
  have hle : cy.levy ≤ c₀.levy := Measure.restrict_mono (Ici_subset_Ici.mpr (ha₁ n)) le_rfl
  have hJ : (∫ x, f x ∂cy.levy).re ≤ ∫ x, ‖f x‖ ∂c₀.levy :=
    ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
      ((norm_integral_le_integral_norm _).trans
        (integral_mono_measure hle (ae_of_all _ fun _ => norm_nonneg _) hf.norm))
  have hd : cy.drift * q ≤ c.drift * q := by
    apply mul_le_mul_of_nonpos_right _ hq
    change c.drift ≤ c.drift + ∫ x in Iio y, (1 - Real.exp x) ∂c.levy
    apply le_add_of_nonneg_right
    exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Iio).mono fun x hx =>
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (hx.trans hy).le))
  have he := congrArg Complex.re (exponent_truncated_real c hy hpos hk q)
  simp only [Complex.ofReal_re] at he
  rw [← he]
  change ((c.sigmaSq * (q : ℂ) ^ 2 / 2 + cy.drift * (q : ℂ)) +
    ∫ x, f x ∂cy.levy : ℂ).re < _
  have hpoly : c.sigmaSq * (q : ℂ) ^ 2 / 2 + cy.drift * (q : ℂ) =
      ((c.sigmaSq * q ^ 2 / 2 + cy.drift * q : ℝ) : ℂ) := by
    push_cast
    norm_num
  rw [hpoly, Complex.add_re, Complex.ofReal_re]
  calc
    _ ≤ c.sigmaSq * q ^ 2 / 2 + c.drift * q + ∫ x, ‖f x‖ ∂c₀.levy := by
      exact add_le_add (by linarith only [hd]) hJ
    _ ≤ B := le_max_right _ _
    _ < _ := hr


set_option linter.style.haveILetI false in
/-- Left limits add for càdlàg paths. -/
lemma leftLim_add_of_cadlag {f g : Path} (hf : IsCadlag f) (hg : IsCadlag g)
    {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim (fun s => f s + g s) t =
      Function.leftLim f t + Function.leftLim g t := by
  letI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply leftLim_eq_of_tendsto
  exact (hf.tendsto_nhdsLT_leftLim t).add (hg.tendsto_nhdsLT_leftLim t)

lemma signedJump_add_of_cadlag {f g : Path} (hf : IsCadlag f) (hg : IsCadlag g)
    {t : ℝ≥0} (ht : 0 < t) :
    signedJump (fun s => f s + g s) t = signedJump f t + signedJump g t := by
  unfold signedJump
  rw [leftLim_add_of_cadlag hf hg ht]
  ring

set_option linter.style.haveILetI false in
/-- At the `k`-th switch time of the marked compound Poisson process, the
jump of its first coordinate is the `k`-th mark. -/
lemma signedJump_markedSwitchPath_fst {r : ℝ} (hr : 0 < r) {g m : ℕ → ℝ}
    (hg : (∀ i, 0 < g i) ∧ Tendsto (BGW.Probability.RealWalk.partialSum g) atTop atTop) (k : ℕ) :
    let t : ℝ≥0 := (BGW.Probability.RealWalk.partialSum g (k + 1) / r).toNNReal
    signedJump (fun s => (markedSwitchPath r (g, m) s).1) t = m k := by
  intro t
  have hsum_nonneg (j : ℕ) : 0 ≤ BGW.Probability.RealWalk.partialSum g j := by
    dsimp [BGW.Probability.RealWalk.partialSum]
    exact Finset.sum_nonneg fun i _ => (hg.1 i).le
  have hsum_strict : StrictMono (BGW.Probability.RealWalk.partialSum g) := by
    intro a b hab
    have hba : b = a + (b - a) := (Nat.add_sub_of_le hab.le).symm
    rw [hba, BGW.Probability.RealWalk.partialSum_add]
    have hpos_block : 0 < BGW.Probability.RealWalk.blockSum g a (b - a) := by
      dsimp [BGW.Probability.RealWalk.blockSum]
      apply Finset.sum_pos
      · intro i _
        exact hg.1 (a + i)
      · rw [Finset.nonempty_iff_ne_empty]
        intro h
        have hmem : (0 : ℕ) ∈ Finset.range (b - a) :=
          Finset.mem_range.mpr (Nat.sub_pos_of_lt hab)
        rw [h] at hmem
        exact (Finset.notMem_empty 0) hmem
    linarith
  have hsum_pos (j : ℕ) (hj : 0 < j) : 0 < BGW.Probability.RealWalk.partialSum g j := by
    have h := hsum_strict hj
    simpa [BGW.Probability.RealWalk.partialSum] using h
  have htpos : 0 < t := by
    dsimp [t]
    apply Real.toNNReal_pos.mpr
    exact div_pos (hsum_pos (k + 1) (Nat.succ_pos k)) hr
  have hrt : r * (t : ℝ) = BGW.Probability.RealWalk.partialSum g (k + 1) := by
    dsimp [t]
    rw [← Real.coe_toNNReal']
    rw [Real.coe_toNNReal _ (div_nonneg (hsum_nonneg (k + 1)) hr.le)]
    field_simp [hr.ne']
  have hswitch_t : switchCount r g t = k + 1 := by
    rw [switchCount_eq_iff hg, hrt]
    constructor
    · exact Or.inr (le_refl _)
    · exact hsum_strict (Nat.lt_succ_self (k + 1))
  have hval : (markedSwitchPath r (g, m) t).1 = BGW.Probability.RealWalk.partialSum m (k + 1) := by
    simp [markedSwitchPath, hswitch_t]
  letI hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
  have hleft : Function.leftLim (fun s => (markedSwitchPath r (g, m) s).1) t =
      BGW.Probability.RealWalk.partialSum m k := by
    apply leftLim_eq_of_tendsto
    have hev : ∀ᶠ s in 𝓝[<] t, switchCount r g s = k := by
      have hlt : ∀ᶠ s : ℝ≥0 in 𝓝[<] t, r * (s : ℝ) < BGW.Probability.RealWalk.partialSum g (k + 1) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [← hrt]
        exact mul_lt_mul_of_pos_left (show (s : ℝ) < (t : ℝ) from NNReal.coe_lt_coe.mpr hs) hr
      have hge : ∀ᶠ s : ℝ≥0 in 𝓝[<] t, BGW.Probability.RealWalk.partialSum g k ≤ r * (s : ℝ) := by
        by_cases hk0 : k = 0
        · subst k
          filter_upwards [] with s
          simp only [BGW.Probability.RealWalk.partialSum, Finset.range_zero, Finset.sum_empty]
          exact mul_nonneg hr.le (by positivity)
        · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
          have hlt2 : BGW.Probability.RealWalk.partialSum g k < BGW.Probability.RealWalk.partialSum g (k + 1) :=
            hsum_strict (Nat.lt_succ_self k)
          have hcont : Tendsto (fun s : ℝ≥0 => r * (s : ℝ)) (𝓝[<] t)
              (𝓝 (BGW.Probability.RealWalk.partialSum g (k + 1))) := by
            rw [← hrt]
            exact ((continuous_const.mul continuous_subtype_val).continuousAt.tendsto).mono_left
              nhdsWithin_le_nhds
          exact (hcont.eventually (eventually_gt_nhds hlt2)).mono fun s hs => hs.le
      filter_upwards [hlt, hge] with s hs1 hs2
      rw [switchCount_eq_iff hg]
      exact ⟨Or.inr hs2, hs1⟩
    have htend : Tendsto (fun s => (markedSwitchPath r (g, m) s).1) (𝓝[<] t)
        (𝓝 (BGW.Probability.RealWalk.partialSum m k)) := by
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hev] with s hs
      simp [markedSwitchPath, hs]
    exact htend
  rw [signedJump, hval, hleft]
  have hsum_succ : BGW.Probability.RealWalk.partialSum m (k + 1) =
      BGW.Probability.RealWalk.partialSum m k + m k := by
    rw [BGW.Probability.RealWalk.partialSum_add]
    simp [BGW.Probability.RealWalk.blockSum]
  linarith


/-- The marked compound Poisson addition to a spectrally negative driver gives
infinitely many negative jumps almost surely. -/
theorem ae_infinite_neg_jumps_markedSpine {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {η : Ω → Path} {ζ : Ω → ℝ≥0∞} {b : Characteristics}
    (hη : IsDriver b η ζ ν) (hpos : b.levy (Ioi 0) = 0)
    {r : ℝ} (hr : 0 < r) (M : ProbabilityMeasure ℝ)
    (hM : ∀ᵐ x ∂(M : Measure ℝ), x < 0) :
    ∀ᵐ p : Ω × ((ℕ → ℝ) × (ℕ → ℝ)) ∂(ν.prod (markedSwitchLaw M)),
      {s : ℝ≥0 | 0 < s ∧ signedJump (markedSpinePath η r p) s < 0}.Infinite := by
  let P : Measure (Ω × ((ℕ → ℝ) × (ℕ → ℝ))) := ν.prod (markedSwitchLaw M)
  have hg_ae : ∀ᵐ p ∂P, (∀ i, 0 < p.2.1 i) ∧ Tendsto (BGW.Probability.RealWalk.partialSum p.2.1) atTop atTop := by
    have hmp : MeasurePreserving (fun p : Ω × ((ℕ → ℝ) × (ℕ → ℝ)) => p.2.1) P
        (gapLaw : Measure (ℕ → ℝ)) :=
      (measurePreserving_fst (μ := (gapLaw : Measure (ℕ → ℝ)))
        (ν := (BGW.Probability.RealWalk.iidLaw M : Measure (ℕ → ℝ)))).comp
        (measurePreserving_snd (μ := ν) (ν := markedSwitchLaw M))
    exact hmp.quasiMeasurePreserving.ae ae_gapLaw_good
  have hm_ae : ∀ᵐ p ∂P, ∀ i, p.2.2 i < 0 := by
    have hmi : ∀ᵐ m ∂(BGW.Probability.RealWalk.iidLaw M : Measure (ℕ → ℝ)), ∀ i, m i < 0 := by
      rw [ae_all_iff]
      intro i
      have hmp := (measurePreserving_eval_infinitePi (fun _ : ℕ => (M : Measure ℝ)) i)
      exact hmp.quasiMeasurePreserving.ae hM
    have hmp : MeasurePreserving (fun p : Ω × ((ℕ → ℝ) × (ℕ → ℝ)) => p.2.2) P
        (BGW.Probability.RealWalk.iidLaw M : Measure (ℕ → ℝ)) :=
      (measurePreserving_snd (μ := (gapLaw : Measure (ℕ → ℝ)))
        (ν := (BGW.Probability.RealWalk.iidLaw M : Measure (ℕ → ℝ)))).comp
        (measurePreserving_snd (μ := ν) (ν := markedSwitchLaw M))
    exact hmp.quasiMeasurePreserving.ae hmi
  have hηn : ∀ᵐ v ∂ν, ∀ s : ℝ≥0, 0 < s → signedJump (η v) s ≤ 0 :=
    GrowthFragmentationMartingales.N28.ae_signedJump_nonpos hη hpos
  have hηn_prod : ∀ᵐ p ∂P, ∀ s : ℝ≥0, 0 < s → signedJump (η p.1) s ≤ 0 :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := markedSwitchLaw M)).ae hηn
  filter_upwards [hηn_prod, hg_ae, hm_ae] with p hnp hgp hmp
  -- the switch times form an infinite set of negative jump times
  let τ (k : ℕ) : ℝ≥0 := (BGW.Probability.RealWalk.partialSum p.2.1 (k + 1) / r).toNNReal
  have hτpos (k : ℕ) : 0 < τ k := by
    dsimp [τ]
    apply Real.toNNReal_pos.mpr
    have hsum_nonneg : (0 : ℝ) ≤ BGW.Probability.RealWalk.partialSum p.2.1 (k + 1) := by
      dsimp [BGW.Probability.RealWalk.partialSum]
      exact Finset.sum_nonneg fun i _ => (hgp.1 i).le
    have hsum_pos : 0 < BGW.Probability.RealWalk.partialSum p.2.1 (k + 1) := by
      dsimp [BGW.Probability.RealWalk.partialSum]
      apply Finset.sum_pos
      · intro i _; exact hgp.1 i
      · exact Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)
    exact div_pos hsum_pos hr
  have hτinj : Function.Injective τ := by
    intro a b hab
    have hsum_strict : StrictMono (BGW.Probability.RealWalk.partialSum p.2.1) := by
      intro i j hij
      have hba : j = i + (j - i) := (Nat.add_sub_of_le hij.le).symm
      rw [hba, BGW.Probability.RealWalk.partialSum_add]
      have hpos_block : 0 < BGW.Probability.RealWalk.blockSum p.2.1 i (j - i) := by
        dsimp [BGW.Probability.RealWalk.blockSum]
        apply Finset.sum_pos
        · intro k _; exact hgp.1 (i + k)
        · rw [Finset.nonempty_iff_ne_empty]
          intro h
          have : (0 : ℕ) ∈ Finset.range (j - i) := Finset.mem_range.mpr (Nat.sub_pos_of_lt hij)
          rw [h] at this
          exact (Finset.notMem_empty 0) this
      linarith
    have hdiv : BGW.Probability.RealWalk.partialSum p.2.1 (a + 1) / r =
        BGW.Probability.RealWalk.partialSum p.2.1 (b + 1) / r := by
      dsimp [τ] at hab
      have hnn : ((τ a : ℝ) = (τ b : ℝ)) := congrArg (fun x : ℝ≥0 => (x : ℝ)) hab
      dsimp [τ] at hnn
      rw [← Real.coe_toNNReal', ← Real.coe_toNNReal'] at hnn
      rw [Real.coe_toNNReal _ (div_nonneg (by
        dsimp [BGW.Probability.RealWalk.partialSum]; exact Finset.sum_nonneg fun i _ => (hgp.1 i).le) hr.le),
        Real.coe_toNNReal _ (div_nonneg (by
        dsimp [BGW.Probability.RealWalk.partialSum]; exact Finset.sum_nonneg fun i _ => (hgp.1 i).le) hr.le)] at hnn
      exact hnn
    have hmul := congrArg (fun x : ℝ => x * r) hdiv
    field_simp [hr.ne'] at hmul
    exact Nat.succ_injective (hsum_strict.injective hmul)
  have hτjump (k : ℕ) : signedJump (markedSpinePath η r p) (τ k) < 0 := by
    have hηcad : IsCadlag (η p.1) := hη.cadlag p.1
    have hJcad : IsCadlag (fun s => (markedSwitchPath r p.2 s).1) :=
      isCadlag_switchCount_comp hr p.2.1
        (fun n => BGW.Probability.RealWalk.partialSum p.2.2 n)
    have hsplit := signedJump_add_of_cadlag hηcad hJcad (hτpos k)
    have hηle := hnp (τ k) (hτpos k)
    have hJeq : signedJump (fun s => (markedSwitchPath r p.2 s).1) (τ k) = p.2.2 k := by
      dsimp [τ]
      exact signedJump_markedSwitchPath_fst hr hgp k
    have hmk := hmp k
    unfold markedSpinePath
    rw [hsplit, hJeq]
    linarith
  have hsub : (fun k : ℕ => τ k) '' Set.univ ⊆ {s : ℝ≥0 | 0 < s ∧ signedJump (markedSpinePath η r p) s < 0} := by
    rintro s ⟨k, -, rfl⟩
    exact ⟨hτpos k, hτjump k⟩
  exact (Set.infinite_univ (α := ℕ)).image hτinj.injOn |>.mono hsub


theorem levyBelowProb_ae_lt_zero {c : Characteristics} {y : ℝ} (hy : y < 0)
    (hnz : c.levy (Iio y) ≠ 0) :
    ∀ᵐ z ∂(levyBelowProb c y hy hnz : Measure ℝ), z < 0 := by
  have hrestr : ∀ᵐ z ∂(c.levy.restrict (Iio y)), z < 0 := by
    filter_upwards [ae_restrict_mem (μ := c.levy) (s := Iio y) measurableSet_Iio] with z hz
    exact hz.trans hy
  have hsm := Measure.ae_smul_measure hrestr (ENNReal.ofReal ((c.levy (Iio y)).toReal))⁻¹
  simpa [levyBelowProb] using hsm

end N3

end GrowthFragmentationArea
