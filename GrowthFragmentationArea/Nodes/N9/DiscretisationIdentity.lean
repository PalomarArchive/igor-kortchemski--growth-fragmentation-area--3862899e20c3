/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N9.TailCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The finite-level tail identity and its derivative -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace GrowthFragmentationArea.N9

theorem tendsto_crossing_error {F C U : ℝ → ℝ} {r q κ d G : ℝ}
    (hD : HasDerivAt F (-d) r)
    (hC : Tendsto C (𝓝[>] 0) (𝓝 G))
    (hF : ∀ x > 0, F r = (1 - Real.exp (-(x * κ))) * C x +
      Real.exp (-(x * κ)) * (F (r * Real.exp (-(x * q))) + U x)) :
    Tendsto (fun x => (1 / x) * U x) (𝓝[>] 0) (𝓝 (κ * (F r - G) - r * q * d)) := by
  have he : HasDerivAt (fun x : ℝ => Real.exp (x * κ)) κ 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const κ).exp)
  have he' : Tendsto (fun x => (1 / x) * (Real.exp (x * κ) - 1)) (𝓝[>] 0) (𝓝 κ) := by
    have hh := he.tendsto_slope_zero.mono_left
      (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => hx.ne'))
    simpa only [smul_eq_mul, zero_add, zero_mul, Real.exp_zero, one_div] using hh
  have hi : HasDerivAt (fun x : ℝ => r * Real.exp (-(x * q))) (-(r * q)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const q).neg.exp.const_mul r)
  have hd : HasDerivAt (fun x : ℝ => F (r * Real.exp (-(x * q)))) (r * q * d) 0 := by
    have hh : HasDerivAt F (-d) (r * Real.exp (-((0 : ℝ) * q))) := by simpa using hD
    change HasDerivAt (F ∘ fun x => r * Real.exp (-(x * q))) (r * q * d) 0
    rw [show r * q * d = -d * -(r * q) by ring]
    exact hh.comp 0 hi
  have hd' : Tendsto (fun x => (1 / x) * (F (r * Real.exp (-(x * q))) - F r))
      (𝓝[>] 0) (𝓝 (r * q * d)) := by
    have hh := hd.tendsto_slope_zero.mono_left
      (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => hx.ne'))
    simpa only [smul_eq_mul, zero_add, zero_mul, neg_zero, Real.exp_zero,
      mul_one, one_div] using hh
  refine ((he'.mul (tendsto_const_nhds.sub hC)).sub hd').congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  have hf := congrArg (Real.exp (x * κ) * ·) (hF x hx)
  have hone : Real.exp (x * κ) * Real.exp (-(x * κ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hlin : U x = (Real.exp (x * κ) - 1) * (F r - C x) -
      (F (r * Real.exp (-(x * q))) - F r) := by
    rw [mul_add, ← mul_assoc _ (_ - _) _, mul_sub, mul_one, hone,
      ← mul_assoc (Real.exp (x * κ)) (Real.exp (-(x * κ))) _, hone, one_mul] at hf
    nlinarith only [hf]
  rw [hlin]
  ring

end GrowthFragmentationArea.N9
