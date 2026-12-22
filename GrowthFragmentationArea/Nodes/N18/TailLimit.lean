/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N18.AreaConditioning
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales

namespace GrowthFragmentationArea.N18

theorem tendsto_weighted_entrance_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x : ℕ → Ω → ℝ} (hx : ∀ n, Measurable (x n))
    (hpos : ∀ᵐ w ∂μ, ∀ n, 0 < x n w)
    (hzero : ∀ᵐ w ∂μ, Tendsto (fun n => x n w) atTop (𝓝 0))
    {τ : ℝ → ℝ≥0∞} (hτ : Measurable τ) (hτle : ∀ s, τ s ≤ 1)
    {q δ r D : ℝ} (hq : 0 < q) (hδ : 0 < δ) (hr : 0 < r)
    (htail : Tendsto (fun s : ℝ => (τ s).toReal / s ^ (-(δ / q))) atTop (𝓝 D)) :
    Tendsto (fun n => ∫⁻ w, ENNReal.ofReal (x n w ^ (-δ)) * τ (r / x n w ^ q) ∂μ)
      atTop (𝓝 (ENNReal.ofReal (D * r ^ (-(δ / q))))) := by
  let k := δ / q
  have hk : 0 < k := div_pos hδ hq
  let H (s : ℝ) := (τ s).toReal * s ^ k
  have hH : Tendsto H atTop (𝓝 D) := by
    refine htail.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp [H, k, Real.rpow_neg hs.le, div_eq_mul_inv]
  obtain ⟨R, hR, hbound⟩ : ∃ R : ℝ, 0 < R ∧ ∀ s ≥ R, H s < D + 1 := by
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hH.eventually (gt_mem_nhds (lt_add_one D)))
    exact ⟨max R 1, zero_lt_one.trans_le (le_max_right _ _), fun s hs =>
      hR s ((le_max_left _ _).trans hs)⟩
  let M := max (D + 1) (R ^ k)
  have hM (s : ℝ) (hs : 0 < s) : H s ≤ M := by
    by_cases h : R ≤ s
    · exact (hbound s h).le.trans (le_max_left _ _)
    · have hτ' : (τ s).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hτle s)
      calc
        H s ≤ 1 * s ^ k := mul_le_mul_of_nonneg_right hτ' (Real.rpow_nonneg hs.le _)
        _ ≤ M := by
          rw [one_mul]
          exact (Real.rpow_le_rpow hs.le (le_of_not_ge h) hk.le).trans (le_max_right _ _)
  let J (z : ℝ) := ENNReal.ofReal (z ^ (-δ)) * τ (r / z ^ q)
  have hJ (z : ℝ) (hz : 0 < z) : J z = ENNReal.ofReal (H (r / z ^ q) * r ^ (-k)) := by
    change ENNReal.ofReal (z ^ (-δ)) * τ (r / z ^ q) = _
    have hτtop (s : ℝ) : τ s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hτle s)
    rw [← ENNReal.ofReal_toReal (hτtop (r / z ^ q)), ← ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _)]
    congr 1
    unfold H
    rw [Real.div_rpow hr.le (Real.rpow_nonneg hz.le _), ← Real.rpow_mul hz.le,
      show q * k = δ by dsimp [k]; field_simp [hq.ne'],
      Real.rpow_neg hz.le, Real.rpow_neg hr.le]
    field_simp [(Real.rpow_pos_of_pos hz δ).ne', (Real.rpow_pos_of_pos hr k).ne']
  have hJmeas : Measurable J :=
    (measurable_id.pow_const _).ennreal_ofReal.mul
      (hτ.comp (measurable_const.div (measurable_id.pow_const _)))
  have htendsto := tendsto_lintegral_of_dominated_convergence
    (μ := μ) (F := fun n w => J (x n w))
    (f := fun _ => ENNReal.ofReal (D * r ^ (-k))) (fun _ => ENNReal.ofReal (M * r ^ (-k)))
    (fun n => hJmeas.comp (hx n))
    (fun n => hpos.mono fun w hw => by
      change J (x n w) ≤ _
      rw [hJ _ (hw n)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (hM _ (div_pos hr (Real.rpow_pos_of_pos (hw n) _))) (Real.rpow_nonneg hr.le _)))
    (by simp)
    (by
      filter_upwards [hpos, hzero] with w hw hw0
      have hw0' : Tendsto (fun n => x n w) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hw0, Eventually.of_forall hw⟩
      have hR : Tendsto (fun n => r / x n w ^ q) atTop atTop := by
        have hR' := ((tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hq)).comp hw0').const_mul_atTop hr
        refine hR'.congr' (Eventually.of_forall fun n => ?_)
        change r * (x n w ^ (-q)) = r / x n w ^ q
        rw [Real.rpow_neg (hw n).le, div_eq_mul_inv]
      have hlim : Tendsto (fun n => H (r / x n w ^ q) * r ^ (-k)) atTop (𝓝 (D * r ^ (-k))) :=
        ((hH.comp hR).mul_const _)
      refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim).congr' ?_
      exact Eventually.of_forall fun n => (hJ _ (hw n)).symm)
  simpa only [lintegral_const, measure_univ, mul_one] using htendsto

end GrowthFragmentationArea.N18
