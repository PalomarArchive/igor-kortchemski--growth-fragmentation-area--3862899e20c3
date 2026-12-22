/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N5a.Fourier
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Node N5a: a fast-decaying characteristic function gives a smooth density

A probability measure `ν` on `ℝ` carried by `[0, ∞)` whose characteristic function decays faster
than every power of `|θ|` has a density in `C^∞(ℝ)` whose derivatives all tend to `0` at `±∞`
("standard Fourier analysis", proof of Theorem 1.1). Since the density vanishes on `(-∞, 0)`, all
its derivatives vanish at `0`; in particular `distDensity ν` (the derivative of the distribution
function) is that density everywhere.

Route: Fourier inversion `f(r) = (2π)⁻¹ ∫ e^{-iθr} φ(θ) dθ` with `φ` integrable against every
`|θ|^k`; differentiation under the integral (`f^{(k)}` is the inverse transform of
`(-iθ)^k φ(θ)`); the Riemann–Lebesgue lemma for the limits at `±∞`; `ν = f dr` by uniqueness of
characteristic functions (Mathlib's `Measure.ext_of_charFun`); the distribution function is then
`∫_{-∞}^s f`, with derivative `f`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

theorem smoothDensity_of_charFun_decay {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0)
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) :
    ν = volume.withDensity (fun r => ENNReal.ofReal (distDensity ν r)) ∧
      (∀ r ≤ 0, distDensity ν r = 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) (distDensity ν) ∧
      ∀ n : ℕ, iteratedDeriv n (distDensity ν) 0 = 0 ∧
        Tendsto (iteratedDeriv n (distDensity ν)) atTop (𝓝 0) := by
  exact N5a.smoothDensity_of_charFun_decay_aux hν hdecay

/-- The form used in Theorem 1.1, on `(0, ∞)`. -/
theorem smoothDensity_of_charFun_decay' {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0)
    (hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun ν θ‖ ≤ C * (1 + |θ|) ^ (-b)) :
    ν = volume.withDensity (fun r => ENNReal.ofReal (distDensity ν r)) ∧
      (∀ r ≤ 0, distDensity ν r = 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (distDensity ν) (Ioi 0) ∧
      ∀ n : ℕ, Tendsto (iteratedDeriv n (distDensity ν)) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (iteratedDeriv n (distDensity ν)) atTop (𝓝 0) := by
  obtain ⟨hmeas, hzero, hdiff, hderiv⟩ := smoothDensity_of_charFun_decay hν hdecay
  refine ⟨hmeas, hzero, hdiff.contDiffOn, fun n => ?_⟩
  have hcont : Continuous (iteratedDeriv n (distDensity ν)) :=
    hdiff.continuous_iteratedDeriv n (by simp)
  have ht := hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0) (a := 0))
  rw [(hderiv n).1] at ht
  exact ⟨ht, (hderiv n).2⟩

end GrowthFragmentationArea
