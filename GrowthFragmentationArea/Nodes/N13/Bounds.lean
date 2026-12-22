/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N13.Birth
public import GrowthFragmentationArea.Nodes.N3MomB

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N13

open GrowthFragmentationMartingales
open N6 N20 N26

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

theorem ae_positive_initialSize_zeroLine (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (α : ℝ) (n : ℕ) :
    ∀ᵐ w ∂μ, 0 < initialSize α 1 (ξ w) (ζ w) (List.replicate n 0) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => zero_lt_one
  | succ n ih =>
    let u : Ulam := List.replicate n 0
    filter_upwards [ih, h.ae_negJumpSize_pos (α := α) (isCellDriving_subtree hξ u)] with w hw hj
    have hc : cell α 1 (ξ w) (ζ w) u =
        cellProcess α (initialSize α 1 (ξ w) (ζ w) u) (ξ w u) (ζ w u) := by
      cases u <;> rfl
    change 0 < negJumpSize (cell α 1 (ξ w) (ζ w) u) 0
    rw [hc, negJumpSize_cellProcess_eq_mul ((hξ.isDriver u).cadlag w) hw.le]
    exact mul_pos hw (hj 0)

private theorem integrable_unitJump_neg (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (α : ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun w => negJumpSize (cell α 1 (ξ w) (ζ w) []) 0 ^ (-b)) μ := by
  have hm := N20.measurable_initialSize hξ α 1 [0]
  have hM : Measurable (fun w => ENNReal.ofReal
      (negJumpSize (cell α 1 (ξ w) (ζ w) []) 0) ^ (-b)) :=
    (ENNReal.continuous_rpow_const.measurable.comp hm.ennreal_ofReal)
  refine (integrable_toReal_of_lintegral_ne_top hM.aemeasurable
    (h.lintegral_largestJump_rpow_neg_lt_top (α := α) hξ hb).ne).congr ?_
  filter_upwards [h.ae_negJumpSize_pos (α := α) hξ] with w hw
  rw [ENNReal.ofReal_rpow_of_pos (hw 0), ENNReal.toReal_ofReal (Real.rpow_nonneg (hw 0).le _)]

theorem integrable_initialSize_zeroLine_neg (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (α : ℝ) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun w => initialSize α 1 (ξ w) (ζ w) (List.replicate n 0) ^ (-b)) μ := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  induction n generalizing b with
  | zero => simp [initialSize]
  | succ n ih =>
    let u : Ulam := List.replicate n 0
    let J (w : Ω) := negJumpSize (cellProcess α 1 (ξ w u) (ζ w u)) 0
    let X (w : Ω) := initialSize α 1 (ξ w) (ζ w) u
    have hX := ih (b := 2 * b) (by positivity)
    have hJ := integrable_unitJump_neg h (isCellDriving_subtree hξ u) α
      (b := 2 * b) (by positivity)
    have hsum : Integrable (fun w => (X w ^ (-(2*b)) + J w ^ (-(2*b))) * (1/2)) μ :=
      (hX.add hJ).mul_const _
    refine hsum.mono' ((N20.measurable_initialSize hξ α 1 _).pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_positive_initialSize_zeroLine h hξ α n,
      h.ae_negJumpSize_pos (α := α) (isCellDriving_subtree hξ u)] with w hw hj
    have hc : cell α 1 (ξ w) (ζ w) u = cellProcess α (X w) (ξ w u) (ζ w u) := by
      change cell α 1 (ξ w) (ζ w) u =
        cellProcess α (initialSize α 1 (ξ w) (ζ w) u) (ξ w u) (ζ w u)
      cases u <;> rfl
    change ‖negJumpSize (cell α 1 (ξ w) (ζ w) u) 0 ^ (-b)‖ ≤ _
    have hx : 0 < X w := hw
    have hj' : 0 < J w := hj 0
    rw [hc, negJumpSize_cellProcess_eq_mul ((hξ.isDriver u).cadlag w) hx.le,
      Real.mul_rpow hx.le hj'.le, Real.norm_of_nonneg (by positivity)]
    have hp (z : ℝ) (hz : 0 ≤ z) : z ^ (-(2*b)) = (z ^ (-b)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
      congr 1
      push_cast
      ring
    rw [hp _ hx.le, hp _ hj'.le]
    exact (by nlinarith [sq_nonneg (X w ^ (-b) - J w ^ (-b))])

/-- A common density bound in terms of any strictly positive weight. -/
theorem exists_weightedDensity_le (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (α : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ℕ → ℝ}, IsLm ωm x → ∀ j, 0 < x j →
      ∀ r, weightedDensity α ωm μ ξ ζ x r ≤ C * x j ^ (-ωm) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let A (w : Ω) := area α 1 ωm (ξ w) (ζ w)
  let ν := areaLaw α ωm μ ξ ζ
  let ν' := ν.map (fun z => (-1 : ℝ) * z)
  let : IsProbabilityMeasure ν := h.isProbabilityMeasure_areaLaw hξ
  let : IsProbabilityMeasure ν' := by dsimp [ν']; infer_instance
  have hdecay := h.charFun_areaLaw_decay (α := α) hξ
  have hreflect (θ : ℝ) : ‖charFun ν' θ‖ = ‖charFun ν θ‖ := by
    rw [show ν' = ν.map ((-1 : ℝ) * ·) from rfl, charFun_map_mul, neg_one_mul,
      charFun_neg, Complex.norm_conj]
  have hdecay' : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ,
      ‖charFun ν' θ‖ ≤ C * (1 + |θ|) ^ (-b) := by
    intro b
    simpa only [hreflect] using hdecay b
  have hzero (r : ℝ) (hr : 0 < r) : distDensity ν' r = 0 := by
    unfold distDensity
    have he : (fun s => (ν' (Iic s)).toReal) =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      have hset : (fun w => (-1 : ℝ) * A w) ⁻¹' Iic s = univ := by
        ext w
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true, neg_one_mul]
        exact (neg_nonpos.mpr ENNReal.toReal_nonneg).trans hs.le
      change ((μ.map A).map (fun z => (-1 : ℝ) * z) (Iic s)).toReal = 1
      rw [Measure.map_map (by fun_prop) (measurable_area hξ)]
      change (μ.map (fun w => (-1 : ℝ) * A w) (Iic s)).toReal = 1
      rw [Measure.map_apply ((measurable_area hξ).const_mul _) measurableSet_Iic]
      change (μ ((fun w => (-1 : ℝ) * A w) ⁻¹' Iic s)).toReal = 1
      rw [hset, measure_univ, ENNReal.toReal_one]
    rw [he.deriv_eq, deriv_const]
  obtain ⟨K, hK⟩ := hdecay 2
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0)
  let F (θ : ℝ) := 2 * K * (1 + ‖θ‖) ^ (-(2 : ℝ))
  have hF : Integrable F :=
    (integrable_one_add_norm (μ := volume) (by simp)).const_mul _
  have hF0 : ∀ θ, 0 ≤ F θ := fun θ => by dsimp [F]; positivity
  let C := (1 / (2 * Real.pi)) * ∫ θ, F θ
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg hF0)
  refine ⟨C, hC, ?_⟩
  intro x hx j hj r
  let y (i : ℕ) := (x j)⁻¹ * x i
  have hy : IsLm ωm y := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hj.le) (hx.1 i), ?_⟩
    simpa only [y, Real.mul_rpow (inv_nonneg.mpr hj.le) (hx.1 _)] using
      hx.2.mul_left ((x j)⁻¹ ^ ωm)
  have hyj : y j = 1 := inv_mul_cancel₀ hj.ne'
  have hy0 : y ≠ 0 := fun he => by simp [he] at hyj
  have hxy : x = fun i => x j * y i := by
    funext i
    simp [y, hj.ne']
  have hscale := weightedDensity_scale (α := α) (ωm := ωm) μ (measurable_area hξ) hj hy.1 r
  rw [← hxy] at hscale
  rw [hscale, mul_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hj.le _)
  let s := x j ^ (-ωm) * r
  change weightedDensity α ωm μ ξ ζ y s ≤ C
  by_cases hs : 0 < s
  · have hAi : Integrable A μ := by
      apply integrable_toReal_of_lintegral_ne_top (measurable_genLimit_one hξ).aemeasurable
      rw [h.lintegral_genLimit hξ]
      exact ENNReal.one_ne_top
    have hAmean : ∫ w, A w ∂μ = 1 := by
      dsimp [A, area]
      rw [integral_toReal (measurable_genLimit_one hξ).aemeasurable (h.ae_genLimit_lt_top hξ),
        h.lintegral_genLimit hξ, ENNReal.toReal_one]
    let ρ := weightedLaw μ A ωm y
    let : IsProbabilityMeasure ρ := by dsimp [ρ, weightedLaw]; infer_instance
    have hchar (θ : ℝ) : ‖charFun ρ θ‖ ≤ ‖charFun ν θ‖ := by
      have he := N11.norm_charFun_seriesSum_le hy.2 (fun i => Real.rpow_nonneg (hy.1 i) _)
        (measurable_area hξ) (fun _ => ENNReal.toReal_nonneg) hAi hAmean j θ
      change ‖charFun ((Measure.infinitePi (fun _ : ℕ => μ)).map
        (N11.seriesSum (fun i => y i ^ ωm) A)) θ‖ ≤ ‖charFun (μ.map A) θ‖
      simpa only [hyj, Real.one_rpow, one_mul] using he
    have hρ : ∀ b : ℝ, ∃ D : ℝ, ∀ θ : ℝ, ‖charFun ρ θ‖ ≤ D * (1 + |θ|) ^ (-b) := by
      intro b
      obtain ⟨D, hD⟩ := hdecay b
      exact ⟨D, fun θ => (hchar θ).trans (hD θ)⟩
    have hnorm (θ : ℝ) : ‖charFun ρ θ - charFun ν' θ‖ ≤ F θ := by
      calc
        _ ≤ ‖charFun ρ θ‖ + ‖charFun ν' θ‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [hreflect]
          simpa [F, Real.norm_eq_abs, two_mul, add_mul] using
            add_le_add ((hchar θ).trans (hK θ)) (hK θ)
    have hint : Integrable (fun θ => ‖charFun ρ θ - charFun ν' θ‖) :=
      hF.mono' (by fun_prop) (Eventually.of_forall fun θ => by simpa using hnorm θ)
    have hbound := N11.distDensity_sub_le_integral hρ hdecay' s
    rw [hzero s hs, sub_zero] at hbound
    exact (le_abs_self _).trans (hbound.trans
      (mul_le_mul_of_nonneg_left (integral_mono hint hF hnorm) (by positivity)))
  · rw [(lemma3_5_proof c ωm ωp α h Ω μ ξ ζ hξ y hy hy0).2.1 s (le_of_not_gt hs)]
    exact hC

end GrowthFragmentationArea.N13
