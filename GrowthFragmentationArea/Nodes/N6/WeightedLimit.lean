/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace GrowthFragmentationArea.N6

/-- Countable sums with finite deterministic weights commute almost surely with
a liminf when each of the nonnegative summands preserves its mean in the limit. -/
theorem ae_liminf_weighted_sum {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {W : ι → ℝ≥0∞} (hW : (∑' j, W j) ≠ ⊤)
    {F : ι → ℕ → Ω → ℝ≥0∞} {G : ι → Ω → ℝ≥0∞}
    (hF : ∀ j n, Measurable (F j n)) (hG : ∀ j, Measurable (G j))
    (hconv : ∀ᵐ w ∂μ, ∀ j, Tendsto (fun n => F j n w) atTop (𝓝 (G j w)))
    (hbound : ∀ j n, (∫⁻ w, F j n w ∂μ) ≤ 1) (hmean : ∀ j, (∫⁻ w, G j w ∂μ) = 1) :
    (fun w => liminf (fun n => ∑' j, W j * F j n w) atTop) =ᵐ[μ]
      fun w => ∑' j, W j * G j w := by
  let S (w : Ω) := ∑' j, W j * G j w
  let T (n : ℕ) (w : Ω) := ∑' j, W j * F j n w
  have hWj (j : ι) : W j ≠ ⊤ := ne_top_of_le_ne_top hW (ENNReal.le_tsum j)
  have hTm (n : ℕ) : Measurable (T n) := Measurable.tsum fun j => (hF j n).const_mul _
  have hS : ∫⁻ w, S w ∂μ = ∑' j, W j := by
    simp only [S, lintegral_tsum (fun j => ((hG j).const_mul (W j)).aemeasurable),
      lintegral_const_mul _ (hG _), hmean, mul_one]
  have hT (n : ℕ) : (∫⁻ w, T n w ∂μ) ≤ ∑' j, W j := by
    simp only [T, lintegral_tsum (fun j => ((hF j n).const_mul (W j)).aemeasurable),
      lintegral_const_mul _ (hF _ _)]
    exact ENNReal.tsum_le_tsum fun j => (mul_le_mul_right (hbound j n) (W j)).trans_eq (mul_one _)
  have hle : S ≤ᵐ[μ] fun w => liminf (fun n => T n w) atTop := by
    filter_upwards [hconv] with w hw
    change (∑' j, W j * G j w) ≤ _
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have ht := tendsto_finsetSum s fun j _ =>
       (ENNReal.continuous_const_mul (hWj j)).continuousAt.tendsto.comp (hw j)
    rw [← ht.liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall fun n => ENNReal.sum_le_tsum s)
  symm
  apply ae_eq_of_ae_le_of_lintegral_le hle (hS ▸ hW) (Measurable.liminf hTm).aemeasurable
  rw [hS]
  exact (lintegral_liminf_le hTm).trans
    (liminf_le_of_frequently_le (Frequently.of_forall hT))

end GrowthFragmentationArea.N6
