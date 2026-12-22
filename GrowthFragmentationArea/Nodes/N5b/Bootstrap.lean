/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N5b.Smoothing
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Node N5b: bootstrap from vanishing at infinity to polynomial decay

Given the two-weight smoothing inequality for the characteristic function and negative moments of
the largest weight, vanishing at infinity improves to decay of every polynomial order.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea
namespace N5b

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- If a norm-bounded function tends to `0` at infinity in the cocompact topology, then it is
eventually bounded by any `ε > 0` outside a closed ball. -/
lemma exists_abs_ge_bound_of_cocompact_tendsto_zero {f : ℝ → ℝ}
    (h : Tendsto f (cocompact ℝ) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ θ : ℝ, R < |θ| → |f θ| ≤ ε := by
  have hmem : {θ : ℝ | |f θ| < ε} ∈ cocompact ℝ := by
    have hb : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hε
    simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using h.eventually hb
  obtain ⟨R, hR⟩ := (Metric.mem_cocompact_iff_closedBall_compl_subset (0 : ℝ)).mp hmem
  refine ⟨R, fun θ hθ => ?_⟩
  have hmemθ : θ ∈ (Metric.closedBall (0 : ℝ) R)ᶜ := by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right]
    exact not_le.mpr hθ
  exact le_of_lt (hR hmemθ)

private lemma min_le_min_mul_max_inv {T θ x : ℝ} (hT : 0 < T) (hx : 0 < x) :
    min |θ| T ≤ min (x * |θ|) T * max 1 x⁻¹ := by
  rcases le_total 1 x with hx1 | hx1
  · rw [max_eq_left (inv_le_one_of_one_le₀ hx1), mul_one]
    refine min_le_min (a := x * |θ|) (b := T) (c := |θ|) (d := T) ?_ le_rfl
    nlinarith [abs_nonneg θ, hx1]
  · rw [max_eq_right ((one_le_inv₀ hx).mpr hx1)]
    by_cases h : x * |θ| ≤ T
    · rw [min_eq_left h]
      have hxne : x ≠ 0 := hx.ne'
      have : x * |θ| * x⁻¹ = |θ| := by field_simp
      rw [this]
      exact min_le_left _ _
    · have hTlt : T < x * |θ| := lt_of_not_ge h
      rw [min_eq_right (le_of_lt hTlt)]
      have hθ : T / x < |θ| := by
        rw [div_lt_iff₀ hx]
        linarith [mul_comm x |θ|]
      have hle : T ≤ T / x := by
        rw [le_div_iff₀ hx]
        nlinarith [hT, hx1, hx]
      have hTθ : T < |θ| := lt_of_le_of_lt hle hθ
      rw [min_eq_right (le_of_lt hTθ)]
      have : T * x⁻¹ = T / x := by field_simp
      rw [this]
      exact hle

/-- The bootstrap: two-factor smoothing inequality, a positive smallest factor at infinity, and
negative moments of the largest weight upgrade vanishing at infinity to every polynomial rate. -/
lemma decay_of_two_factor_bound {γ : Ω → ℕ → ℝ}
    (hγmeas : ∀ j, Measurable fun ω => γ ω j)
    (hγnonneg : ∀ j, ∀ᵐ ω ∂μ, 0 ≤ γ ω j)
    (hγ0pos : ∀ᵐ ω ∂μ, 0 < γ ω 0)
    (hγ1pos : ∀ᵐ ω ∂μ, 0 < γ ω 1)
    (hγ0mom : ∀ r : ℝ, 0 < r → ∫⁻ ω, ENNReal.ofReal (γ ω 0 ^ (-r)) ∂μ < ⊤)
    (hbound : ∀ θ : ℝ, ‖charFun ν θ‖ ≤
      ∫ ω, ‖charFun ν (γ ω 0 * θ)‖ * ‖charFun ν (γ ω 1 * θ)‖ ∂μ)
    (hφ0 : Tendsto (fun θ : ℝ => ‖charFun ν θ‖) (cocompact ℝ) (𝓝 0))
    {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b) := by
  let φ : ℝ → ℂ := charFun ν
  let G : Ω → ℝ := fun ω => γ ω 0
  let H : Ω → ℝ := fun ω => γ ω 1
  have hG_meas : Measurable G := hγmeas 0
  have hH_meas : Measurable H := hγmeas 1
  have hG_nonneg : ∀ᵐ ω ∂μ, 0 ≤ G ω := hγnonneg 0
  have hH_pos : ∀ᵐ ω ∂μ, 0 < H ω := hγ1pos
  have hG_pos : ∀ᵐ ω ∂μ, 0 < G ω := hγ0pos
  -- Integrability of `G ^ (-b)`
  have hGpow_meas : Measurable fun ω => G ω ^ (-b) := hG_meas.pow_const (-b)
  have hGpow_nonneg : ∀ᵐ ω ∂μ, 0 ≤ G ω ^ (-b) := by
    filter_upwards [hG_nonneg] with ω hω
    exact Real.rpow_nonneg hω _
  have hGpow_int : Integrable (fun ω => G ω ^ (-b)) μ :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hGpow_meas.aestronglyMeasurable
      hGpow_nonneg).mp (hγ0mom b hb).ne
  let M : Ω → ℝ := fun ω => max 1 (G ω ^ (-b))
  have hM_meas : Measurable M := measurable_const.max hGpow_meas
  have hM_nonneg : ∀ᵐ ω ∂μ, 0 ≤ M ω := by
    filter_upwards with ω
    exact le_trans zero_le_one (le_max_left _ _)
  have hM_int : Integrable M μ := by
    have hbnd : Integrable (fun ω => (1 : ℝ) + G ω ^ (-b)) μ :=
      (integrable_const (1 : ℝ)).add hGpow_int
    refine hbnd.mono' hM_meas.aestronglyMeasurable ?_
    filter_upwards [hG_nonneg] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    have hx : 0 ≤ G ω ^ (-b) := Real.rpow_nonneg hω _
    exact max_le (by linarith) (by linarith)
  -- The contraction coefficient `ρ θ`
  let ρ : ℝ → ℝ := fun θ => ∫ ω, M ω * ‖φ (H ω * θ)‖ ∂μ
  have hφ_bound : ∀ ε > 0, ∃ R : ℝ, ∀ θ : ℝ, R < |θ| → ‖φ θ‖ ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := exists_abs_ge_bound_of_cocompact_tendsto_zero hφ0 hε
    refine ⟨R, fun θ hθ => ?_⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hR θ hθ
  -- `ρ θ → 0` as `|θ| → ∞`
  have hρ_eventually : ∃ R : ℝ, 0 < R ∧ ∀ θ : ℝ, R < |θ| → ρ θ ≤ 1 / 2 := by
    by_contra hnot
    push Not at hnot
    choose θ hθ_abs hθ_rho using fun n : ℕ => hnot (n + 1) (by positivity)
    have hθn_ge : ∀ n : ℕ, (n : ℝ) < |θ n| := by
      intro n
      have := hθ_abs n
      linarith
    have hmeas_F : ∀ n : ℕ,
        AEStronglyMeasurable (fun ω : Ω => M ω * ‖φ (H ω * θ n)‖) μ := by
      intro n
      exact (hM_meas.mul ((measurable_charFun.comp (hH_meas.mul measurable_const)).norm)).aestronglyMeasurable
    have hbound_F : ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖M ω * ‖φ (H ω * θ n)‖‖ ≤ M ω := by
      intro n
      filter_upwards [hM_nonneg] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hω (norm_nonneg _))]
      have hle1 : ‖φ (H ω * θ n)‖ ≤ 1 := norm_charFun_le_one _
      nlinarith [hω, norm_nonneg (φ (H ω * θ n))]
    have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => M ω * ‖φ (H ω * θ n)‖) atTop (𝓝 (M ω * 0)) := by
      filter_upwards [hH_pos] with ω hωpos
      have htend : Tendsto (fun n : ℕ => ‖φ (H ω * θ n)‖) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨R, hR⟩ := hφ_bound (ε / 2) (by positivity)
        obtain ⟨N, hN⟩ := exists_nat_gt (R / H ω)
        refine ⟨N, fun n hn => ?_⟩
        have hn' : R / H ω < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
        have hprod_gt : R < H ω * (n : ℝ) := by
          simpa [mul_comm] using (div_lt_iff₀ hωpos).mp hn'
        have harg : R < |H ω * θ n| := by
          rw [abs_mul, abs_of_pos hωpos]
          nlinarith [hθn_ge n, hωpos]
        have hle := hR (H ω * θ n) harg
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        linarith
      simpa using htend.const_mul (M ω)
    have htend_int := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n ω => M ω * ‖φ (H ω * θ n)‖) (f := fun _ => 0) M hmeas_F hM_int hbound_F
      (by simpa using hlim)
    have hcontra : ∀ᶠ n in atTop, (1 / 2 : ℝ) < ρ (θ n) := by
      filter_upwards with n
      exact hθ_rho n
    have hzero : Tendsto (fun n : ℕ => ρ (θ n)) atTop (𝓝 0) := by
      simpa [ρ, mul_zero, integral_zero] using htend_int
    obtain ⟨n, hn1, hn2⟩ := (hcontra.and (hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
    linarith
  obtain ⟨R₀, hR₀pos, hR₀⟩ := hρ_eventually
  let R : ℝ := max R₀ 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRbound : ∀ θ : ℝ, R < |θ| → ρ θ ≤ 1 / 2 := by
    intro θ hθ
    exact hR₀ θ (lt_of_le_of_lt (le_max_left _ _) hθ)
  -- The truncated supremum `F T`
  let S : ℝ → Set ℝ := fun T => (fun θ : ℝ => (min |θ| T) ^ b * ‖φ θ‖) '' Set.univ
  let F : ℝ → ℝ := fun T => sSup (S T)
  have hF_bdd : ∀ T : ℝ, 0 < T → BddAbove (S T) := by
    intro T hT
    refine ⟨T ^ b, ?_⟩
    rintro y ⟨θ, -, rfl⟩
    have hmin0 : 0 ≤ min |θ| T := le_min (abs_nonneg θ) hT.le
    have hminT : min |θ| T ≤ T := min_le_right _ _
    have hpow : (min |θ| T) ^ b ≤ T ^ b := Real.rpow_le_rpow hmin0 hminT hb.le
    have hφ1 : ‖φ θ‖ ≤ 1 := norm_charFun_le_one θ
    calc
      (min |θ| T) ^ b * ‖φ θ‖ ≤ (min |θ| T) ^ b * 1 :=
        mul_le_mul_of_nonneg_left hφ1 (Real.rpow_nonneg hmin0 b)
      _ = (min |θ| T) ^ b := mul_one _
      _ ≤ T ^ b := hpow
  have hF_mem : ∀ T : ℝ, 0 < T → ∀ θ : ℝ,
      (min |θ| T) ^ b * ‖φ θ‖ ≤ F T := by
    intro T hT θ
    exact le_csSup (hF_bdd T hT) ⟨θ, Set.mem_univ θ, rfl⟩
  have hF_nonneg : ∀ T : ℝ, 0 < T → 0 ≤ F T := by
    intro T hT
    have h0 : (0 : ℝ) ∈ S T := by
      refine ⟨0, Set.mem_univ 0, ?_⟩
      simp [Real.zero_rpow hb.ne', hT.le]
    exact le_trans (by simp) (le_csSup (hF_bdd T hT) h0)
  -- Contraction inequality
  have hcontraction : ∀ θ : ℝ, R < |θ| → ∀ T : ℝ, 0 < T →
      (min |θ| T) ^ b * ‖φ θ‖ ≤ F T * ρ θ := by
    intro θ hθR T hT
    -- First, use the two-factor bound and the pointwise bound
    have hstep1 : (min |θ| T) ^ b * ‖φ θ‖ ≤
        ∫ ω, ((min |θ| T) ^ b * ‖φ (G ω * θ)‖) * ‖φ (H ω * θ)‖ ∂μ := by
      have hpow0 : 0 ≤ (min |θ| T) ^ b := Real.rpow_nonneg (le_min (abs_nonneg θ) hT.le) b
      calc
        (min |θ| T) ^ b * ‖φ θ‖
          ≤ (min |θ| T) ^ b *
              ∫ ω, ‖φ (G ω * θ)‖ * ‖φ (H ω * θ)‖ ∂μ :=
            mul_le_mul_of_nonneg_left (hbound θ) hpow0
        _ = ∫ ω, (min |θ| T) ^ b * (‖φ (G ω * θ)‖ * ‖φ (H ω * θ)‖) ∂μ := by
            rw [integral_const_mul]
        _ = ∫ ω, ((min |θ| T) ^ b * ‖φ (G ω * θ)‖) * ‖φ (H ω * θ)‖ ∂μ := by
            apply integral_congr_ae
            refine ae_of_all _ fun ω => by ring
    have hpt : ∀ᵐ ω ∂μ,
        ((min |θ| T) ^ b * ‖φ (G ω * θ)‖) * ‖φ (H ω * θ)‖ ≤
          (F T * M ω) * ‖φ (H ω * θ)‖ := by
      filter_upwards [hG_pos] with ω hGω
      have harg : |G ω * θ| = G ω * |θ| := by rw [abs_mul, abs_of_pos hGω]
      have hmin : min |θ| T ≤ min (G ω * |θ|) T * max 1 (G ω)⁻¹ :=
        min_le_min_mul_max_inv hT hGω
      have h0 : 0 ≤ min |θ| T := le_min (abs_nonneg θ) hT.le
      have h0' : 0 ≤ min (G ω * |θ|) T := le_min (mul_nonneg hGω.le (abs_nonneg θ)) hT.le
      have hmax0 : 0 ≤ max 1 (G ω)⁻¹ := le_trans zero_le_one (le_max_left _ _)
      have hpow := Real.rpow_le_rpow h0 hmin hb.le
      rw [Real.mul_rpow h0' hmax0] at hpow
      have hpow2 : (min |θ| T) ^ b ≤ (min |G ω * θ| T) ^ b * max 1 (G ω ^ (-b)) := by
        have hmaxeq : (max 1 (G ω)⁻¹) ^ b = max 1 (G ω ^ (-b)) := by
          rcases le_total 1 (G ω) with hG1 | hG1
          · have hxinv : (G ω)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hG1
            have hpow1 : G ω ^ (-b) ≤ 1 := by
              rw [Real.rpow_neg hGω.le b]
              exact inv_le_one_of_one_le₀ (Real.one_le_rpow hG1 hb.le)
            rw [max_eq_left hxinv, max_eq_left hpow1, Real.one_rpow]
          · have hxinv : 1 ≤ (G ω)⁻¹ := (one_le_inv₀ hGω).mpr hG1
            have hpow1 : 1 ≤ G ω ^ (-b) := by
              rw [Real.rpow_neg hGω.le b]
              exact (one_le_inv₀ (Real.rpow_pos_of_pos hGω b)).mpr (Real.rpow_le_one hGω.le hG1 hb.le)
            rw [max_eq_right hxinv, max_eq_right hpow1, Real.inv_rpow hGω.le b,
              Real.rpow_neg hGω.le b]
        rw [← hmaxeq]
        simpa [harg] using hpow
      have hFθ : (min |G ω * θ| T) ^ b * ‖φ (G ω * θ)‖ ≤ F T :=
        hF_mem T hT (G ω * θ)
      have hnonneg_min : 0 ≤ (min |G ω * θ| T) ^ b :=
        Real.rpow_nonneg (le_min (abs_nonneg _) hT.le) b
      calc
        ((min |θ| T) ^ b * ‖φ (G ω * θ)‖) * ‖φ (H ω * θ)‖
          ≤ ((min |G ω * θ| T) ^ b * max 1 (G ω ^ (-b)) * ‖φ (G ω * θ)‖) *
              ‖φ (H ω * θ)‖ := by
            gcongr
        _ = ((min |G ω * θ| T) ^ b * ‖φ (G ω * θ)‖) * max 1 (G ω ^ (-b)) *
              ‖φ (H ω * θ)‖ := by ring
        _ ≤ (F T * M ω) * ‖φ (H ω * θ)‖ := by
            gcongr
    -- Integrability of the left integrand
    have hleft_meas : Measurable fun ω : Ω =>
        ((min |θ| T) ^ b * ‖φ (G ω * θ)‖) * ‖φ (H ω * θ)‖ := by
      have hφ_meas : Measurable fun x : ℝ => ‖φ x‖ := measurable_charFun.norm
      have hGθ : Measurable fun ω : Ω => G ω * θ := hG_meas.mul measurable_const
      have hHθ : Measurable fun ω : Ω => H ω * θ := hH_meas.mul measurable_const
      exact (measurable_const.mul (hφ_meas.comp hGθ)).mul (hφ_meas.comp hHθ)
    have hleft_int : Integrable (fun ω : Ω =>
        ((min |θ| T) ^ b * ‖φ (G ω * θ)‖) * ‖φ (H ω * θ)‖) μ := by
      refine Integrable.of_bound (C := T ^ b) hleft_meas.aestronglyMeasurable ?_
      refine ae_of_all _ fun ω => ?_
      have hpowle : (min |θ| T) ^ b ≤ T ^ b :=
        Real.rpow_le_rpow (le_min (abs_nonneg θ) hT.le) (min_le_right _ _) hb.le
      have hφ1 : ‖φ (G ω * θ)‖ ≤ 1 := norm_charFun_le_one _
      have hφ2 : ‖φ (H ω * θ)‖ ≤ 1 := norm_charFun_le_one _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (le_min (abs_nonneg θ) hT.le) b) (norm_nonneg _)) (norm_nonneg _))]
      calc
        ((min |θ| T) ^ b * ‖φ (G ω * θ)‖) * ‖φ (H ω * θ)‖
            ≤ ((min |θ| T) ^ b * 1) * 1 := by gcongr
        _ = (min |θ| T) ^ b := by ring
        _ ≤ T ^ b := hpowle
    have hright_int : Integrable (fun ω : Ω => (F T * M ω) * ‖φ (H ω * θ)‖) μ := by
      have hφ_meas : Measurable fun x : ℝ => ‖φ x‖ := measurable_charFun.norm
      have hHθ : Measurable fun ω : Ω => H ω * θ := hH_meas.mul measurable_const
      have hmeas : Measurable fun ω : Ω => (F T * M ω) * ‖φ (H ω * θ)‖ :=
        (measurable_const.mul hM_meas).mul (hφ_meas.comp hHθ)
      have hbnd : Integrable (fun ω : Ω => |F T| * M ω) μ := hM_int.const_mul |F T|
      refine hbnd.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [hM_nonneg] with ω hMω
      have hF0 : 0 ≤ F T := hF_nonneg T hT
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hF0 hMω) (norm_nonneg _))]
      have hφ1 : ‖φ (H ω * θ)‖ ≤ 1 := norm_charFun_le_one _
      have h1 : F T * M ω * ‖φ (H ω * θ)‖ ≤ F T * M ω * 1 :=
        mul_le_mul_of_nonneg_left hφ1 (mul_nonneg hF0 hMω)
      have h2 : F T * M ω ≤ |F T| * M ω :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hMω
      linarith
    have hstep2 : ∫ ω, ((min |θ| T) ^ b * ‖φ (G ω * θ)‖) * ‖φ (H ω * θ)‖ ∂μ ≤
        ∫ ω, (F T * M ω) * ‖φ (H ω * θ)‖ ∂μ :=
      integral_mono_ae hleft_int hright_int hpt
    have hstep3 : ∫ ω, (F T * M ω) * ‖φ (H ω * θ)‖ ∂μ = F T * ρ θ := by
      simp only [ρ]
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun ω => by ring
    linarith
  -- Bound `F T ≤ 2 * R^b`
  have hF_le : ∀ T : ℝ, 0 < T → F T ≤ 2 * R ^ b := by
    intro T hT
    have hpoint : ∀ θ : ℝ, (min |θ| T) ^ b * ‖φ θ‖ ≤ R ^ b + F T * (1 / 2) := by
      intro θ
      by_cases hθR : R < |θ|
      · have h1 := hcontraction θ hθR T hT
        have h2 : ρ θ ≤ 1 / 2 := hRbound θ hθR
        have hF0 : 0 ≤ F T := hF_nonneg T hT
        have h3 : F T * ρ θ ≤ F T * (1 / 2) := mul_le_mul_of_nonneg_left h2 hF0
        have h4 : F T * (1 / 2) ≤ R ^ b + F T * (1 / 2) :=
          le_add_of_nonneg_left (Real.rpow_nonneg hRpos.le b)
        linarith
      · have hθabs : |θ| ≤ R := le_of_not_gt hθR
        have hminle : min |θ| T ≤ |θ| := min_le_left _ _
        have hpowle : (min |θ| T) ^ b ≤ |θ| ^ b :=
          Real.rpow_le_rpow (le_min (abs_nonneg θ) hT.le) hminle hb.le
        have hRpow : |θ| ^ b ≤ R ^ b := Real.rpow_le_rpow (abs_nonneg θ) hθabs hb.le
        have hφ1 : ‖φ θ‖ ≤ 1 := norm_charFun_le_one θ
        have hnon1 : 0 ≤ R ^ b := Real.rpow_nonneg hRpos.le b
        have hnon2 : 0 ≤ F T * (1 / 2) := mul_nonneg (hF_nonneg T hT) (by positivity)
        calc
          (min |θ| T) ^ b * ‖φ θ‖ ≤ (min |θ| T) ^ b * 1 :=
            mul_le_mul_of_nonneg_left hφ1 (Real.rpow_nonneg (le_min (abs_nonneg θ) hT.le) b)
          _ = (min |θ| T) ^ b := mul_one _
          _ ≤ |θ| ^ b := hpowle
          _ ≤ R ^ b := hRpow
          _ ≤ R ^ b + F T * (1 / 2) := le_add_of_nonneg_right hnon2
    have hnonempty : (S T).Nonempty := ⟨0, ⟨0, Set.mem_univ 0, by simp [Real.zero_rpow hb.ne', hT.le]⟩⟩
    have hFbound : F T ≤ R ^ b + F T * (1 / 2) :=
      csSup_le hnonempty (by rintro y ⟨θ, -, rfl⟩; exact hpoint θ)
    have hhalf : F T / 2 ≤ R ^ b := by linarith
    linarith
  -- Conclude
  refine ⟨max ((2 : ℝ) ^ b * (2 * R ^ b)) ((2 : ℝ) ^ b), fun θ => ?_⟩
  by_cases hθ : |θ| < 1
  · have hφ1 : ‖φ θ‖ ≤ 1 := norm_charFun_le_one θ
    have hbase : 1 ≤ (1 + |θ|) ^ (-b) * (2 : ℝ) ^ b := by
      have hle : 1 + |θ| ≤ 2 := by linarith
      have hpos : 0 < 1 + |θ| := by positivity
      have hrpow : (1 + |θ|) ^ b ≤ (2 : ℝ) ^ b := Real.rpow_le_rpow (by positivity) hle hb.le
      have h1 : (1 : ℝ) ≤ (1 + |θ|) ^ (-b) * (1 + |θ|) ^ b := by
        rw [← Real.rpow_add hpos]
        simp
      have h2 : (1 + |θ|) ^ (-b) * (1 + |θ|) ^ b ≤ (1 + |θ|) ^ (-b) * (2 : ℝ) ^ b := by
        gcongr
      linarith
    calc
      ‖φ θ‖ ≤ 1 := hφ1
      _ ≤ (2 : ℝ) ^ b * (1 + |θ|) ^ (-b) := by
        have h2b : 0 < (2 : ℝ) ^ b := Real.rpow_pos_of_pos (by norm_num) b
        have := hbase
        nlinarith [h2b, Real.rpow_nonneg (by positivity : (0:ℝ) ≤ 1 + |θ|) (-b)]
      _ ≤ max ((2 : ℝ) ^ b * (2 * R ^ b)) ((2 : ℝ) ^ b) * (1 + |θ|) ^ (-b) := by
        gcongr
        exact le_max_right _ _
  · have hθ1 : 1 ≤ |θ| := le_of_not_gt hθ
    have hθpos : 0 < |θ| := by linarith
    have hF := hF_le |θ| hθpos
    have hmem := hF_mem |θ| hθpos θ
    have hmin : min |θ| |θ| = |θ| := min_eq_left le_rfl
    rw [hmin] at hmem
    have hθpow : 0 < |θ| ^ b := Real.rpow_pos_of_pos hθpos b
    have hdiv : ‖φ θ‖ ≤ 2 * R ^ b * |θ| ^ (-b) := by
      have h1 : |θ| ^ b * ‖φ θ‖ * |θ| ^ (-b) = ‖φ θ‖ := by
        rw [Real.rpow_neg hθpos.le b]
        field_simp [hθpow.ne']
      rw [← h1]
      exact mul_le_mul_of_nonneg_right (hmem.trans hF) (Real.rpow_nonneg hθpos.le (-b))
    have hle2 : 1 + |θ| ≤ 2 * |θ| := by linarith
    have h2θ : (2 * |θ|) ^ (-b) ≤ (1 + |θ|) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle2 (by linarith)
    have h2rpow : (2 * |θ|) ^ (-b) = (2 : ℝ) ^ (-b) * |θ| ^ (-b) :=
      Real.mul_rpow (by norm_num) (abs_nonneg θ)
    have hpow2b : (2 : ℝ) ^ b * (2 : ℝ) ^ (-b) = 1 := by
      rw [← Real.rpow_add (by norm_num)]
      simp
    have hθinv : |θ| ^ (-b) ≤ (2 : ℝ) ^ b * (1 + |θ|) ^ (-b) := by
      have h2b0 : 0 ≤ (2 : ℝ) ^ b := Real.rpow_nonneg (by norm_num) b
      have := mul_le_mul_of_nonneg_left h2θ h2b0
      rw [h2rpow] at this
      calc
        |θ| ^ (-b) = 1 * |θ| ^ (-b) := by ring
        _ = ((2 : ℝ) ^ b * (2 : ℝ) ^ (-b)) * |θ| ^ (-b) := by rw [hpow2b]
        _ = (2 : ℝ) ^ b * ((2 : ℝ) ^ (-b) * |θ| ^ (-b)) := by ring
        _ ≤ (2 : ℝ) ^ b * (1 + |θ|) ^ (-b) := this
    calc
      ‖φ θ‖ ≤ 2 * R ^ b * |θ| ^ (-b) := hdiv
      _ ≤ 2 * R ^ b * ((2 : ℝ) ^ b * (1 + |θ|) ^ (-b)) := by
        gcongr
      _ = ((2 : ℝ) ^ b * (2 * R ^ b)) * (1 + |θ|) ^ (-b) := by ring
      _ ≤ max ((2 : ℝ) ^ b * (2 * R ^ b)) ((2 : ℝ) ^ b) * (1 + |θ|) ^ (-b) := by
        gcongr
        exact le_max_left _ _

end N5b
end GrowthFragmentationArea
