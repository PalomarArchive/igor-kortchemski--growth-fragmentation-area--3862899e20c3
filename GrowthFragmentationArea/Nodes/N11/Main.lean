/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N11.Fourier
public import GrowthFragmentationArea.Nodes.N11.Weighted
public import GrowthFragmentationArea.Nodes.N5aFourier
public import GrowthFragmentationArea.Nodes.N5bDecay
public import GrowthFragmentationArea.Statements.Sections13

/-!
# Area-specific estimates for Lemma 3.5

This file instantiates the series estimates with the intrinsic area and transfers the characteristic
function decay through positive scalings.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N11

open GrowthFragmentationMartingales

private lemma charFun_decay_map_mul {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b))
    {a : ℝ} (ha : 0 < a) :
    ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ,
      ‖charFun (ν.map (a * ·)) θ‖ ≤ C * (1 + |θ|) ^ (-b) := by
  intro b
  by_cases hb : 0 < b
  · obtain ⟨C, hC⟩ := hdecay b
    have hC0 : 0 ≤ C := by
      by_contra hn
      have hn' : C < 0 := lt_of_not_ge hn
      have hp : 0 < (1 + |(0 : ℝ)|) ^ (-b) := Real.rpow_pos_of_pos (by positivity) _
      have hm := hC 0
      have hneg := mul_neg_of_neg_of_pos hn' hp
      linarith [norm_nonneg (charFun ν 0)]
    let c := min a 1
    have hc : 0 < c := lt_min ha zero_lt_one
    refine ⟨C * c ^ (-b), fun θ => ?_⟩
    rw [charFun_map_mul]
    have hbase : c * (1 + |θ|) ≤ 1 + |a * θ| := by
      rw [abs_mul, abs_of_pos ha, mul_add, mul_one]
      apply add_le_add
      · exact min_le_right _ _
      · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg θ)
    have hp : (1 + |a * θ|) ^ (-b) ≤ c ^ (-b) * (1 + |θ|) ^ (-b) := by
      calc
        _ ≤ (c * (1 + |θ|)) ^ (-b) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbase (neg_nonpos.mpr hb.le)
        _ = _ := Real.mul_rpow hc.le (by positivity)
    calc
      _ ≤ C * (1 + |a * θ|) ^ (-b) := hC (a * θ)
      _ ≤ C * (c ^ (-b) * (1 + |θ|) ^ (-b)) :=
        mul_le_mul_of_nonneg_left hp hC0
      _ = _ := by ring
  · have hb' : b ≤ 0 := le_of_not_gt hb
    refine ⟨1, fun θ => ?_⟩
    rw [charFun_map_mul]
    calc
      _ ≤ 1 := norm_charFun_le_one _
      _ ≤ 1 * (1 + |θ|) ^ (-b) := by
        rw [one_mul]
        exact Real.one_le_rpow (by linarith [abs_nonneg θ]) (neg_nonneg.mpr hb')


variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private lemma integrable_area (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    Integrable (fun ω => area α 1 ωm (ξ ω) (ζ ω)) μ := by
  apply integrable_toReal_of_lintegral_ne_top (measurable_genLimit_one hξ).aemeasurable
  rw [h.lintegral_genLimit hξ]
  exact ENNReal.one_ne_top

private lemma integral_area (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    ∫ ω, area α 1 ωm (ξ ω) (ζ ω) ∂μ = 1 := by
  unfold area
  rw [integral_toReal (measurable_genLimit_one hξ).aemeasurable (h.ae_genLimit_lt_top hξ),
    h.lintegral_genLimit hξ, ENNReal.toReal_one]

private lemma weightedLaw_eq_seriesSum (m : ℝ) (x : ℕ → ℝ) :
    weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) m x =
      (Measure.infinitePi (fun _ : ℕ => μ)).map
        (seriesSum (fun i => x i ^ m) (fun ω => area α 1 ωm (ξ ω) (ζ ω))) := rfl

private lemma weightedLaw_isProbability (hξ : IsCellDriving c ξ ζ μ) (m : ℝ) (x : ℕ → ℝ) :
    IsProbabilityMeasure (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) m x) := by
  let _ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  unfold weightedLaw
  infer_instance

private lemma weightedLaw_Iio (hξ : IsCellDriving c ξ ζ μ) (m : ℝ) (x : ℕ → ℝ) :
    weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) m x (Iio 0) = 0 := by
  rw [weightedLaw_eq_seriesSum, Measure.map_apply
    (measurable_seriesSum _ (measurable_area hξ)) measurableSet_Iio]
  have hpre : (seriesSum (fun i => x i ^ m) (fun ω => area α 1 ωm (ξ ω) (ζ ω))) ⁻¹'
      Iio 0 = ∅ := by
    ext w
    simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false]
    exact not_lt_of_ge ENNReal.toReal_nonneg
  rw [hpre, measure_empty]

private lemma exists_pos_of_IsLm_ne_zero {m : ℝ} {x : ℕ → ℝ} (hx : IsLm m x) (hx0 : x ≠ 0) :
    ∃ j, 0 < x j := by
  by_contra hn
  push Not at hn
  apply hx0
  funext j
  exact le_antisymm (hn j) (hx.1 j)

private lemma weightedLaw_charFun_decay (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    {x : ℕ → ℝ} (hx : IsLm ωm x) (hx0 : x ≠ 0) :
    ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ,
      ‖charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) θ‖ ≤
        C * (1 + |θ|) ^ (-b) := by
  let _ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let _ : IsProbabilityMeasure (areaLaw α ωm μ ξ ζ) := h.isProbabilityMeasure_areaLaw hξ
  obtain ⟨j, hj⟩ := exists_pos_of_IsLm_ne_zero hx hx0
  have haj : 0 < x j ^ ωm := Real.rpow_pos_of_pos hj _
  intro b
  obtain ⟨C, hC⟩ := charFun_decay_map_mul (ν := areaLaw α ωm μ ξ ζ)
    (h.charFun_areaLaw_decay hξ) haj b
  refine ⟨C, fun θ => ?_⟩
  calc
    _ ≤ ‖charFun (μ.map (fun ω => area α 1 ωm (ξ ω) (ζ ω))) (x j ^ ωm * θ)‖ := by
      rw [weightedLaw_eq_seriesSum]
      exact norm_charFun_seriesSum_le hx.2 (fun i => Real.rpow_nonneg (hx.1 i) _)
        (measurable_area hξ) (fun ω => ENNReal.toReal_nonneg) (integrable_area h hξ)
        (integral_area h hξ) j θ
    _ = ‖charFun ((areaLaw α ωm μ ξ ζ).map (x j ^ ωm * ·)) θ‖ := by
      rw [areaLaw, charFun_map_mul]
    _ ≤ _ := hC θ


private lemma tendsto_integral_charFun_sub (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) {x : ℕ → ℝ} (hx : IsLm ωm x) (hx0 : x ≠ 0)
    {y : ℕ → ℕ → ℝ} (hy : ∀ n, IsLm ωm (y n))
    (hdist : Tendsto (fun n => lmDist ωm x (y n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ θ : ℝ,
      ‖charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm (y n)) θ -
        charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) θ‖)
      atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let _ : IsProbabilityMeasure (areaLaw α ωm μ ξ ζ) := h.isProbabilityMeasure_areaLaw hξ
  let _ (n : ℕ) : IsProbabilityMeasure
      (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm (y n)) :=
    weightedLaw_isProbability hξ ωm (y n)
  let _ : IsProbabilityMeasure
      (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) :=
    weightedLaw_isProbability hξ ωm x
  have hpoint (θ : ℝ) : Tendsto (fun n =>
      charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm (y n)) θ) atTop
      (𝓝 (charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) θ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    · simpa using hdist.const_mul |θ|
    · simpa only [weightedLaw_eq_seriesSum, lmDist, abs_sub_comm] using
        (norm_charFun_seriesSum_sub_le hx.2 (hy n).2
          (fun i => Real.rpow_nonneg (hx.1 i) _)
          (fun i => Real.rpow_nonneg ((hy n).1 i) _) (measurable_area hξ)
          (fun ω => ENNReal.toReal_nonneg) (integrable_area h hξ) (integral_area h hξ) θ)
  obtain ⟨j, hj⟩ := exists_pos_of_IsLm_ne_zero hx hx0
  have haj : 0 < x j ^ ωm := Real.rpow_pos_of_pos hj _
  let d := min (x j ^ ωm / 2) 1
  have hd : 0 < d := lt_min (half_pos haj) zero_lt_one
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdx : d ≤ x j ^ ωm := (min_le_left _ _).trans (half_le_self haj.le)
  have hevent : ∀ᶠ n in atTop, d ≤ y n j ^ ωm := by
    have hn : ∀ᶠ n in atTop, lmDist ωm x (y n) < x j ^ ωm / 2 :=
      (tendsto_order.1 hdist).2 _ (half_pos haj)
    filter_upwards [hn] with n hn
    have hs : Summable (fun i => |x i ^ ωm - y n i ^ ωm|) :=
      (hx.2.sub (hy n).2).abs
    have hsingle : |x j ^ ωm - y n j ^ ωm| ≤ lmDist ωm x (y n) := by
      exact hs.le_tsum j (fun i _ => abs_nonneg _)
    have hlow : x j ^ ωm / 2 ≤ y n j ^ ωm := by
      have habs := (le_abs_self (x j ^ ωm - y n j ^ ωm)).trans_lt (hsingle.trans_lt hn)
      linarith
    exact (min_le_left _ _).trans hlow
  obtain ⟨C, hC⟩ := h.charFun_areaLaw_decay hξ 2
  have hC0 : 0 ≤ C := by
    by_contra hn
    have hn' : C < 0 := lt_of_not_ge hn
    have hp : 0 < (1 + |(0 : ℝ)|) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have hm := hC 0
    have hneg := mul_neg_of_neg_of_pos hn' hp
    linarith [norm_nonneg (charFun (areaLaw α ωm μ ξ ζ) 0)]
  let K := C * d ^ (-(2 : ℝ))
  have hscaled {a : ℝ} (ha : d ≤ a) (θ : ℝ) :
      ‖charFun (μ.map (fun ω => area α 1 ωm (ξ ω) (ζ ω))) (a * θ)‖ ≤
        K * (1 + |θ|) ^ (-(2 : ℝ)) := by
    have ha0 : 0 < a := hd.trans_le ha
    have hbase : d * (1 + |θ|) ≤ 1 + |a * θ| := by
      rw [abs_mul, abs_of_pos ha0, mul_add, mul_one]
      apply add_le_add hd1
      exact mul_le_mul_of_nonneg_right ha (abs_nonneg θ)
    have hp : (1 + |a * θ|) ^ (-(2 : ℝ)) ≤ d ^ (-(2 : ℝ)) * (1 + |θ|) ^ (-(2 : ℝ)) := by
      calc
        _ ≤ (d * (1 + |θ|)) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num)
        _ = _ := Real.mul_rpow hd.le (by positivity)
    calc
      _ ≤ C * (1 + |a * θ|) ^ (-(2 : ℝ)) := hC (a * θ)
      _ ≤ C * (d ^ (-(2 : ℝ)) * (1 + |θ|) ^ (-(2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hp hC0
      _ = _ := by simp only [K]; ring
  let G : ℝ → ℝ := fun θ => (2 * K) * (1 + |θ|) ^ (-(2 : ℝ))
  have hG : Integrable G := by
    exact (integrable_one_add_norm (μ := volume) (by simp)).const_mul (2 * K)
  have hbound : ∀ᶠ n in atTop, ∀ᵐ θ : ℝ,
      ‖charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm (y n)) θ -
        charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) θ‖ ≤ G θ := by
    filter_upwards [hevent] with n hn
    filter_upwards [] with θ
    have hyb : ‖charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm (y n)) θ‖ ≤
        K * (1 + |θ|) ^ (-(2 : ℝ)) := by
      rw [weightedLaw_eq_seriesSum]
      exact (norm_charFun_seriesSum_le (hy n).2
        (fun i => Real.rpow_nonneg ((hy n).1 i) _) (measurable_area hξ)
        (fun ω => ENNReal.toReal_nonneg) (integrable_area h hξ) (integral_area h hξ) j θ).trans
        (hscaled hn θ)
    have hxb : ‖charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) θ‖ ≤
        K * (1 + |θ|) ^ (-(2 : ℝ)) := by
      rw [weightedLaw_eq_seriesSum]
      exact (norm_charFun_seriesSum_le hx.2 (fun i => Real.rpow_nonneg (hx.1 i) _)
        (measurable_area hξ) (fun ω => ENNReal.toReal_nonneg) (integrable_area h hξ)
        (integral_area h hξ) j θ).trans (hscaled hdx θ)
    calc
      _ ≤ ‖charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm (y n)) θ‖ +
          ‖charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) θ‖ :=
        norm_sub_le _ _
      _ ≤ K * (1 + |θ|) ^ (-(2 : ℝ)) + K * (1 + |θ|) ^ (-(2 : ℝ)) :=
        add_le_add hyb hxb
      _ = G θ := by simp only [G]; ring
  have hbound' : ∀ᶠ n in atTop, ∀ᵐ θ : ℝ,
      ‖(‖charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm (y n)) θ -
        charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) θ‖ : ℝ)‖ ≤ G θ := by
    filter_upwards [hbound] with n hn
    filter_upwards [hn] with θ hθ
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hθ
  have hlim : ∀ᵐ θ : ℝ, Tendsto (fun n =>
      ‖charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm (y n)) θ -
        charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) θ‖)
      atTop (𝓝 0) := by
    filter_upwards [] with θ
    have ht := ((hpoint θ).sub_const
      (charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) θ)).norm
    simpa only [sub_self, norm_zero] using ht
  have hi := tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (l := atTop) (F := fun n θ =>
      ‖charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm (y n)) θ -
        charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) θ‖)
    (f := fun _ => 0) G (Eventually.of_forall fun n =>
      (continuous_charFun.sub continuous_charFun).norm.aestronglyMeasurable) hbound' hG hlim
  simpa using hi

private lemma weightedDensity_eventually (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) {x : ℕ → ℝ} (hx : IsLm ωm x) (hx0 : x ≠ 0)
    {y : ℕ → ℕ → ℝ} (hy : ∀ n, IsLm ωm (y n)) (hy0 : ∀ n, y n ≠ 0)
    (hdist : Tendsto (fun n => lmDist ωm x (y n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ r : ℝ, 0 < r →
      |weightedDensity α ωm μ ξ ζ (y n) r - weightedDensity α ωm μ ξ ζ x r| < ε := by
  let _ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let _ (n : ℕ) : IsProbabilityMeasure
      (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm (y n)) :=
    weightedLaw_isProbability hξ ωm (y n)
  let _ : IsProbabilityMeasure
      (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) :=
    weightedLaw_isProbability hξ ωm x
  have hi := tendsto_integral_charFun_sub (α := α) h hξ hx hx0 hy hdist
  have he : ∀ᶠ n in atTop,
      (1 / (2 * Real.pi)) * ∫ θ : ℝ,
        ‖charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm (y n)) θ -
          charFun (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) θ‖ < ε := by
    apply (tendsto_order.1 (hi.const_mul (1 / (2 * Real.pi)))).2 _
    simpa only [mul_zero] using hε
  rw [eventually_atTop] at he
  obtain ⟨N, hN⟩ := he
  refine ⟨N, fun n hn r hr => ?_⟩
  have hb := distDensity_sub_le_integral
    (weightedLaw_charFun_decay (α := α) h hξ (hy n) (hy0 n))
    (weightedLaw_charFun_decay (α := α) h hξ hx hx0) r
  change |distDensity (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm (y n)) r -
    distDensity (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) r| < ε
  exact hb.trans_lt (hN n hn)


/-- Lemma 3.5, proved from the series and inverse-Fourier estimates above. -/
theorem lemma3_5_main : Lemma3_5 := by
  intro c ωm ωp α h Ω _ μ ξ ζ hξ x hx hx0
  let _ : IsProbabilityMeasure
      (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x) :=
    weightedLaw_isProbability hξ ωm x
  have hd := smoothDensity_of_charFun_decay'
    (weightedLaw_Iio (α := α) hξ ωm x) (weightedLaw_charFun_decay h hξ hx hx0)
  refine ⟨hd.1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [weightedDensity] using hd.2.1
  · simpa only [weightedDensity] using hd.2.2.1.continuousOn
  · simpa only [weightedDensity, iteratedDeriv_zero] using (hd.2.2.2 0).1
  · simpa only [weightedDensity, iteratedDeriv_zero] using (hd.2.2.2 0).2
  · intro ε hε
    by_contra! H
    have H' (n : ℕ) := H (1 / ((n : ℝ) + 1)) (by positivity)
    choose y hyLm hy0 hydist r hr hdiff using H'
    have hdist : Tendsto (fun n => lmDist ωm x (y n)) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => tsum_nonneg fun i => abs_nonneg _)
        (fun n => (hydist n).le)
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ := weightedDensity_eventually h hξ hx hx0 hyLm hy0 hdist hε
    exact (not_lt_of_ge (hdiff N)) (hN N le_rfl (r N) (hr N))

end GrowthFragmentationArea.N11
