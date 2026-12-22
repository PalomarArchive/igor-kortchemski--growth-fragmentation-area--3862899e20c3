/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N2Area
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Infinite series of independent nonnegative random variables

This file supplies the elementary `L¹` and characteristic-function estimates for the series in
Lemma 3.5. The coefficients are kept separate from the random variables so that the same estimates
also apply to differences of two coefficient sequences.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N11

/-- A series of independent random variables with deterministic nonnegative coefficients. -/
noncomputable def seriesSum {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → ℝ) (A : Ω → ℝ)
    (w : ℕ → Ω) : ℝ :=
  (∑' i, ENNReal.ofReal (a i) * ENNReal.ofReal (A (w i))).toReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → ℝ}

theorem measurable_seriesSum (a : ℕ → ℝ) (hA : Measurable A) :
    Measurable (fun w : ℕ → Ω => seriesSum a A w) := by
  unfold seriesSum
  exact ENNReal.measurable_toReal.comp (Measurable.tsum fun i =>
    measurable_const.mul (ENNReal.measurable_ofReal.comp (hA.comp (measurable_pi_apply i))))

private lemma seriesSum_eq_tsum (a : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i)
    (hA0 : ∀ ω, 0 ≤ A ω) (w : ℕ → Ω) :
    seriesSum a A w = ∑' i, a i * A (w i) := by
  unfold seriesSum
  rw [ENNReal.tsum_toReal_eq (fun i => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro i
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hA0 (w i))]
  rw [ENNReal.toReal_ofReal (ha0 i)]

omit [IsProbabilityMeasure μ] in
private lemma lintegral_ofReal_area (hA0 : ∀ ω, 0 ≤ A ω)
    (hAint : Integrable A μ) (hmean : ∫ ω, A ω ∂μ = 1) :
    ∫⁻ ω, ENNReal.ofReal (A ω) ∂μ = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal hAint (Eventually.of_forall hA0), hmean,
    ENNReal.ofReal_one]

private lemma lintegral_seriesTerm (a : ℕ → ℝ) (i : ℕ) (hA : Measurable A)
    (hA0 : ∀ ω, 0 ≤ A ω) (hAint : Integrable A μ) (hmean : ∫ ω, A ω ∂μ = 1) :
    ∫⁻ w : ℕ → Ω, ENNReal.ofReal (a i) * ENNReal.ofReal (A (w i))
      ∂Measure.infinitePi (fun _ => μ) = ENNReal.ofReal (a i) := by
  calc
    _ = ENNReal.ofReal (a i) *
        ∫⁻ w : ℕ → Ω, ENNReal.ofReal (A (w i)) ∂Measure.infinitePi (fun _ => μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (a i) * ∫⁻ ω, ENNReal.ofReal (A ω) ∂μ := by
      congr 1
      simpa only [Function.comp_apply] using
        (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).lintegral_comp
          (ENNReal.measurable_ofReal.comp hA)
    _ = _ := by rw [lintegral_ofReal_area hA0 hAint hmean, mul_one]

private lemma lintegral_seriesSum_raw (a : ℕ → ℝ) (hA : Measurable A)
    (hA0 : ∀ ω, 0 ≤ A ω) (hAint : Integrable A μ) (hmean : ∫ ω, A ω ∂μ = 1) :
    ∫⁻ w : ℕ → Ω, ∑' i, ENNReal.ofReal (a i) * ENNReal.ofReal (A (w i))
      ∂Measure.infinitePi (fun _ => μ) = ∑' i, ENNReal.ofReal (a i) := by
  rw [lintegral_tsum (f := fun i (w : ℕ → Ω) =>
    ENNReal.ofReal (a i) * ENNReal.ofReal (A (w i))) (fun i => (measurable_const.mul
    (ENNReal.measurable_ofReal.comp (hA.comp (measurable_pi_apply i)))).aemeasurable)]
  exact tsum_congr (lintegral_seriesTerm a · hA hA0 hAint hmean)

private lemma ae_seriesSum_summable {a : ℕ → ℝ} (ha : Summable a) (ha0 : ∀ i, 0 ≤ a i)
    (hA : Measurable A) (hA0 : ∀ ω, 0 ≤ A ω) (hAint : Integrable A μ)
    (hmean : ∫ ω, A ω ∂μ = 1) : ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      Summable fun i => a i * A (w i) := by
  have hm : AEMeasurable (fun w : ℕ → Ω =>
      ∑' i, ENNReal.ofReal (a i) * ENNReal.ofReal (A (w i)))
      (Measure.infinitePi (fun _ => μ)) := (Measurable.tsum fun i => measurable_const.mul
    (ENNReal.measurable_ofReal.comp (hA.comp (measurable_pi_apply i)))).aemeasurable
  have ht : (∫⁻ w : ℕ → Ω, ∑' i, ENNReal.ofReal (a i) * ENNReal.ofReal (A (w i))
      ∂Measure.infinitePi (fun _ => μ)) ≠ ⊤ := by
    rw [lintegral_seriesSum_raw a hA hA0 hAint hmean]
    exact ha.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' hm ht] with w hw
  apply (ENNReal.summable_toReal hw.ne).congr
  intro i
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha0 i), ENNReal.toReal_ofReal (hA0 (w i))]

private lemma lintegral_seriesSum {a : ℕ → ℝ} (ha : Summable a) (hA : Measurable A) (hA0 : ∀ ω, 0 ≤ A ω) (hAint : Integrable A μ)
    (hmean : ∫ ω, A ω ∂μ = 1) :
    ∫⁻ w : ℕ → Ω, ENNReal.ofReal (seriesSum a A w) ∂Measure.infinitePi (fun _ => μ) =
      ∑' i, ENNReal.ofReal (a i) := by
  have hfinite : ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      ∑' i, ENNReal.ofReal (a i) * ENNReal.ofReal (A (w i)) < ⊤ := by
    have hm : AEMeasurable (fun w : ℕ → Ω =>
        ∑' i, ENNReal.ofReal (a i) * ENNReal.ofReal (A (w i)))
        (Measure.infinitePi (fun _ => μ)) := (Measurable.tsum fun i => measurable_const.mul
      (ENNReal.measurable_ofReal.comp (hA.comp (measurable_pi_apply i)))).aemeasurable
    have ht : (∫⁻ w : ℕ → Ω, ∑' i, ENNReal.ofReal (a i) * ENNReal.ofReal (A (w i))
        ∂Measure.infinitePi (fun _ => μ)) ≠ ⊤ := by
      rw [lintegral_seriesSum_raw a hA hA0 hAint hmean]
      exact ha.tsum_ofReal_ne_top
    exact ae_lt_top' hm ht
  calc
    _ = ∫⁻ w : ℕ → Ω, ∑' i, ENNReal.ofReal (a i) * ENNReal.ofReal (A (w i))
        ∂Measure.infinitePi (fun _ => μ) := by
      apply lintegral_congr_ae
      filter_upwards [hfinite] with w hw
      exact ENNReal.ofReal_toReal hw.ne
    _ = _ := lintegral_seriesSum_raw a hA hA0 hAint hmean

private lemma integrable_seriesSum {a : ℕ → ℝ} (ha : Summable a) (hA : Measurable A)
    (hA0 : ∀ ω, 0 ≤ A ω) (hAint : Integrable A μ) (hmean : ∫ ω, A ω ∂μ = 1) :
    Integrable (fun w : ℕ → Ω => seriesSum a A w) (Measure.infinitePi (fun _ => μ)) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (measurable_seriesSum a hA).aestronglyMeasurable
    (Eventually.of_forall fun w => ENNReal.toReal_nonneg)).mp
  rw [lintegral_seriesSum ha hA hA0 hAint hmean]
  exact ha.tsum_ofReal_ne_top


private lemma integral_seriesSum {a : ℕ → ℝ} (ha : Summable a) (ha0 : ∀ i, 0 ≤ a i)
    (hA : Measurable A) (hA0 : ∀ ω, 0 ≤ A ω) (hAint : Integrable A μ)
    (hmean : ∫ ω, A ω ∂μ = 1) :
    ∫ w : ℕ → Ω, seriesSum a A w ∂Measure.infinitePi (fun _ => μ) = ∑' i, a i := by
  have hi := integrable_seriesSum ha hA hA0 hAint hmean
  have ho := ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun w => ENNReal.toReal_nonneg)
  rw [lintegral_seriesSum ha hA hA0 hAint hmean,
    ← ENNReal.ofReal_tsum_of_nonneg ha0 ha] at ho
  have ht := congrArg ENNReal.toReal ho
  have hleft : 0 ≤ ∫ w : ℕ → Ω, seriesSum a A w ∂Measure.infinitePi (fun _ => μ) :=
    integral_nonneg fun w => ENNReal.toReal_nonneg
  have hright : 0 ≤ ∑' i, a i := tsum_nonneg ha0
  simpa only [ENNReal.toReal_ofReal hleft, ENNReal.toReal_ofReal hright] using ht


private lemma integral_seriesSum_sub_le {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (hA : Measurable A)
    (hA0 : ∀ ω, 0 ≤ A ω) (hAint : Integrable A μ) (hmean : ∫ ω, A ω ∂μ = 1) :
    ∫ w : ℕ → Ω, |seriesSum b A w - seriesSum a A w| ∂Measure.infinitePi (fun _ => μ) ≤
      ∑' i, |b i - a i| := by
  let d : ℕ → ℝ := fun i => |b i - a i|
  have hd : Summable d := by simpa only [d] using (hb.sub ha).abs
  have hd0 : ∀ i, 0 ≤ d i := fun i => abs_nonneg _
  have hia := integrable_seriesSum ha hA hA0 hAint hmean
  have hib := integrable_seriesSum hb hA hA0 hAint hmean
  have hid := integrable_seriesSum hd hA hA0 hAint hmean
  have hpoint : ∀ᵐ w ∂Measure.infinitePi (fun _ : ℕ => μ),
      |seriesSum b A w - seriesSum a A w| ≤ seriesSum d A w := by
    filter_upwards [ae_seriesSum_summable ha ha0 hA hA0 hAint hmean,
      ae_seriesSum_summable hb hb0 hA hA0 hAint hmean] with w hwa hwb
    rw [seriesSum_eq_tsum a ha0 hA0, seriesSum_eq_tsum b hb0 hA0,
      seriesSum_eq_tsum d hd0 hA0, ← (hwb.hasSum.sub hwa.hasSum).tsum_eq]
    calc
      |∑' i, (b i * A (w i) - a i * A (w i))| ≤
          ∑' i, ‖b i * A (w i) - a i * A (w i)‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hwb.sub hwa).norm
      _ = ∑' i, d i * A (w i) := by
        apply tsum_congr
        intro i
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hA0 (w i))]
  calc
    _ ≤ ∫ w : ℕ → Ω, seriesSum d A w ∂Measure.infinitePi (fun _ => μ) := by
      apply integral_mono_ae ((hib.sub hia).norm) hid hpoint
    _ = ∑' i, d i := integral_seriesSum hd hd0 hA hA0 hAint hmean
    _ = _ := rfl


theorem norm_charFun_seriesSum_sub_le {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (hA : Measurable A)
    (hA0 : ∀ ω, 0 ≤ A ω) (hAint : Integrable A μ) (hmean : ∫ ω, A ω ∂μ = 1)
    (θ : ℝ) :
    ‖charFun ((Measure.infinitePi (fun _ : ℕ => μ)).map (seriesSum b A)) θ -
        charFun ((Measure.infinitePi (fun _ : ℕ => μ)).map (seriesSum a A)) θ‖ ≤
      |θ| * ∑' i, |b i - a i| := by
  let P : Measure (ℕ → Ω) := Measure.infinitePi (fun _ => μ)
  have he (Z : (ℕ → Ω) → ℝ) (hZ : Measurable Z) : Integrable (fun w => Complex.exp (θ * Z w * Complex.I)) P := by
    have hr : Measurable (fun w => θ * Z w) := measurable_const.mul hZ
    refine (integrable_const (1 : ℝ) (μ := P)).mono' ?_ ?_
    · have hc : Measurable (fun w : ℕ → Ω => ((θ * Z w : ℝ) : ℂ) * Complex.I) :=
        (Complex.measurable_ofReal.comp hr).mul
          (measurable_const : Measurable (fun _ : ℕ → Ω => Complex.I))
      have hm : AEStronglyMeasurable
          (fun w : ℕ → Ω => Complex.exp (((θ * Z w : ℝ) : ℂ) * Complex.I)) P :=
        (Complex.measurable_exp.comp hc).aestronglyMeasurable
      simpa only [Complex.ofReal_mul] using hm
    · filter_upwards [] with w
      simp [Complex.norm_exp]
  have hpoint (x y : ℝ) : ‖Complex.exp (θ * x * Complex.I) - Complex.exp (θ * y * Complex.I)‖ ≤
      |θ| * |x - y| := by
    calc
      _ = ‖Complex.exp (θ * y * Complex.I) *
          (Complex.exp (Complex.I * (θ * (x - y))) - 1)‖ := by
        congr 1
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 1
        ring
      _ = ‖Complex.exp (Complex.I * (θ * (x - y))) - 1‖ := by
        rw [norm_mul, Complex.norm_exp]
        simp
      _ ≤ ‖θ * (x - y)‖ := by
        simpa only [Complex.ofReal_mul, Complex.ofReal_sub] using
          (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ * (x - y)))
      _ = |θ| * |x - y| := by simp only [norm_mul, Real.norm_eq_abs]
  have hia := integrable_seriesSum ha hA hA0 hAint hmean
  have hib := integrable_seriesSum hb hA hA0 hAint hmean
  change Integrable (seriesSum a A) P at hia
  change Integrable (seriesSum b A) P at hib
  have hL1 : Integrable (fun w : ℕ → Ω => |seriesSum b A w - seriesSum a A w|) P := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hib.sub hia).norm
  rw [charFun_apply_real, charFun_apply_real,
    integral_map (measurable_seriesSum b hA).aemeasurable (by fun_prop),
    integral_map (measurable_seriesSum a hA).aemeasurable (by fun_prop),
    ← integral_sub (he (seriesSum b A) (measurable_seriesSum b hA)) (he (seriesSum a A) (measurable_seriesSum a hA))]
  calc
    ‖∫ w : ℕ → Ω, (Complex.exp (θ * seriesSum b A w * Complex.I) -
        Complex.exp (θ * seriesSum a A w * Complex.I)) ∂P‖ ≤
        ∫ w : ℕ → Ω, ‖Complex.exp (θ * seriesSum b A w * Complex.I) -
          Complex.exp (θ * seriesSum a A w * Complex.I)‖ ∂P :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℕ → Ω, |θ| * |seriesSum b A w - seriesSum a A w| ∂P := by
      apply integral_mono_ae ((he (seriesSum b A) (measurable_seriesSum b hA)).sub (he (seriesSum a A) (measurable_seriesSum a hA))).norm
        (hL1.const_mul |θ|)
      filter_upwards [] with w
      exact hpoint _ _
    _ = |θ| * ∫ w : ℕ → Ω, |seriesSum b A w - seriesSum a A w| ∂P := by
      rw [integral_const_mul]
    _ ≤ |θ| * ∑' i, |b i - a i| := by
      gcongr
      exact integral_seriesSum_sub_le ha hb ha0 hb0 hA hA0 hAint hmean


private lemma norm_charFun_finiteSum_le (a : ℕ → ℝ) (n j : ℕ) (hj : j < n)
    (hA : Measurable A) (θ : ℝ) :
    ‖charFun ((Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun w => ∑ i ∈ Finset.range n, a i * A (w i))) θ‖ ≤
      ‖charFun (μ.map A) (a j * θ)‖ := by
  let P : Measure (ℕ → Ω) := Measure.infinitePi (fun _ => μ)
  have hind : iIndepFun (fun i (w : ℕ → Ω) => a i * A (w i)) P := by
    have hi : iIndepFun (fun i (w : ℕ → Ω) => A (w i)) P :=
      iIndepFun_infinitePi (X := fun _ => A) (fun _ => hA)
    simpa only [Function.comp_def, Pi.mul_apply] using
      hi.comp (fun i z => a i * z) (fun _ => measurable_const.mul measurable_id)
  have hcoord (i : ℕ) (t : ℝ) : charFun (P.map (fun w => a i * A (w i))) t =
      charFun (μ.map A) (a i * t) := by
    have hc := charFun_map_mul_comp (μ := P) (f := fun w => A (w i))
      (hA.comp (measurable_pi_apply i)).aemeasurable (a i) t
    rw [hc]
    have hlaw : P.map (fun w => A (w i)) = μ.map A := by
      calc
        _ = (P.map (fun w => w i)).map A := by
          simpa only [Function.comp_def] using
            (Measure.map_map (μ := P) hA (measurable_pi_apply i)).symm
        _ = _ := by dsimp only [P]; rw [Measure.infinitePi_map_eval]
    rw [hlaw]
  have hprod := congrFun ((hind.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod
    (fun i _ => (measurable_const.mul (hA.comp (measurable_pi_apply i))).aemeasurable)) θ
  simp only [Function.comp_def, Pi.mul_apply] at hprod
  change ‖charFun (P.map (fun w => ∑ i ∈ Finset.range n, a i * A (w i))) θ‖ ≤ _
  have hprod' : charFun (P.map (fun w => ∑ i ∈ Finset.range n, a i * A (w i))) θ =
      ∏ i ∈ Finset.range n, charFun (μ.map A) (a i * θ) := by
    rw [hprod]
    simp only [Finset.prod_apply]
    apply Finset.prod_congr rfl
    intro i hi
    exact hcoord i θ
  rw [hprod']
  rw [norm_prod, ← Finset.mul_prod_erase (Finset.range n)
    (fun i => ‖charFun (μ.map A) (a i * θ)‖) (Finset.mem_range.mpr hj)]
  have hrest : ∏ i ∈ (Finset.range n).erase j, ‖charFun (μ.map A) (a i * θ)‖ ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro i hi
      exact norm_nonneg _
    · intro i hi
      exact norm_charFun_le_one (μ := μ.map A) _
  calc
    _ ≤ ‖charFun (μ.map A) (a j * θ)‖ * 1 :=
      mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
    _ = _ := mul_one _

private def trunc (a : ℕ → ℝ) (n i : ℕ) : ℝ := if i < n then a i else 0

private lemma summable_trunc (a : ℕ → ℝ) (n : ℕ) : Summable (trunc a n) := by
  apply summable_of_ne_finset_zero (s := Finset.range n)
  intro i hi
  simp only [Finset.mem_range, not_lt] at hi
  simp [trunc, not_lt.mpr hi]

private lemma trunc_nonneg {a : ℕ → ℝ} (ha0 : ∀ i, 0 ≤ a i) (n i : ℕ) : 0 ≤ trunc a n i := by
  by_cases hi : i < n <;> simp [trunc, hi, ha0 i]

private lemma seriesSum_trunc (a : ℕ → ℝ) (ha0 : ∀ i, 0 ≤ a i) (n : ℕ)
    (hA0 : ∀ ω, 0 ≤ A ω) (w : ℕ → Ω) :
    seriesSum (trunc a n) A w = ∑ i ∈ Finset.range n, a i * A (w i) := by
  rw [seriesSum_eq_tsum _ (trunc_nonneg ha0 n) hA0]
  calc
    _ = ∑ i ∈ Finset.range n, trunc a n i * A (w i) := by
      apply tsum_eq_sum
      intro i hi
      simp only [Finset.mem_range, not_lt] at hi
      simp [trunc, not_lt.mpr hi]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [trunc, Finset.mem_range.mp hi]

private lemma tendsto_tsum_trunc_sub (a : ℕ → ℝ) (ha : Summable a) :
    Tendsto (fun n => ∑' i, |trunc a n i - a i|) atTop (𝓝 0) := by
  have ht := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun n i => |trunc a n i - a i|) (g := fun _ => 0) (bound := fun i => |a i|)
    ha.abs (fun i => ?_) (Eventually.of_forall fun n i => ?_)
  · simpa using ht
  · apply tendsto_const_nhds.congr'
    filter_upwards [Ioi_mem_atTop i] with n hn
    have hn' : i < n := hn
    simp [trunc, hn']
  · by_cases hi : i < n <;> simp [trunc, hi]

theorem norm_charFun_seriesSum_le {a : ℕ → ℝ} (ha : Summable a) (ha0 : ∀ i, 0 ≤ a i)
    (hA : Measurable A) (hA0 : ∀ ω, 0 ≤ A ω) (hAint : Integrable A μ)
    (hmean : ∫ ω, A ω ∂μ = 1) (j : ℕ) (θ : ℝ) :
    ‖charFun ((Measure.infinitePi (fun _ : ℕ => μ)).map (seriesSum a A)) θ‖ ≤
      ‖charFun (μ.map A) (a j * θ)‖ := by
  have hlim : Tendsto (fun n => charFun ((Measure.infinitePi (fun _ : ℕ => μ)).map
      (seriesSum (trunc a n) A)) θ) atTop
      (𝓝 (charFun ((Measure.infinitePi (fun _ : ℕ => μ)).map (seriesSum a A)) θ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => norm_charFun_seriesSum_sub_le ha (summable_trunc a n) ha0
        (trunc_nonneg ha0 n) hA hA0 hAint hmean θ)
    simpa using (tendsto_tsum_trunc_sub a ha).const_mul |θ|
  apply le_of_tendsto (tendsto_norm.comp hlim)
  filter_upwards [Ioi_mem_atTop j] with n hn
  change ‖charFun ((Measure.infinitePi (fun _ : ℕ => μ)).map
    (seriesSum (trunc a n) A)) θ‖ ≤ _
  rw [show seriesSum (trunc a n) A = fun w => ∑ i ∈ Finset.range n, a i * A (w i) from
    funext (seriesSum_trunc a ha0 n hA0)]
  exact norm_charFun_finiteSum_le a n j hn hA θ

end GrowthFragmentationArea.N11
