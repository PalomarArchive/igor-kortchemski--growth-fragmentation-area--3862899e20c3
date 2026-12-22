/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N8.StoppedPowers

/-! The stopped jump weights inherit polynomial moment bounds from the passage time. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N8

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N5 (negativeMarkPower)
open GrowthFragmentationMartingales.N28 (markSumBefore measurable_markSumBefore)
open GrowthFragmentationMartingales.N17 (upperPassage)

private theorem absorb_power (t u : ℝ≥0∞) (n : ℕ) :
    t * (1 + u) ^ n ≤ u ^ (n + 1) / 2 +
      ((2 ^ (n + 1) * t) + (2 ^ (n + 1) * t) ^ (n + 1)) := by
  let d : ℝ≥0∞ := 2 ^ (n + 1) * t
  change _ ≤ u ^ (n + 1) / 2 + (d + d ^ (n + 1))
  have hid (v : ℝ≥0∞) : t * (2 * v) ^ n = d * v ^ n / 2 := by
    rw [mul_pow]
    have he : d * v ^ n = (t * (2 ^ n * v ^ n)) * 2 := by
      dsimp only [d]
      rw [pow_succ']
      ac_rfl
    change t * (2 ^ n * v ^ n) = _
    rw [he, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
  by_cases hu : u ≤ 1
  · have hb : 1 + u ≤ 2 * (1 : ℝ≥0∞) := by simpa [one_add_one_eq_two] using add_le_add_right hu 1
    calc
      _ ≤ t * (2 * 1) ^ n := mul_le_mul' le_rfl (pow_le_pow_left' hb _)
      _ = d / 2 := by rw [hid, one_pow, mul_one]
      _ ≤ _ := ENNReal.half_le_self.trans (le_self_add.trans le_add_self)
  · have hb : 1 + u ≤ 2 * u := by
      rw [two_mul]
      exact add_le_add_left (le_of_not_ge hu) _
    refine (mul_le_mul' le_rfl (pow_le_pow_left' hb n)).trans ?_
    rw [hid]
    rcases le_total d u with h | h
    · exact (ENNReal.div_le_div_right (by rw [pow_succ']; gcongr) _).trans le_self_add
    · calc
        _ ≤ d * u ^ n := ENNReal.half_le_self
        _ ≤ d ^ (n + 1) := by rw [pow_succ']; gcongr
        _ ≤ _ := le_add_self.trans le_add_self

/-- A bound for the full power follows from the uniform bounds for capped sums. -/
theorem lintegral_stopped_power {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {f : Ω → Path} {ζ : Ω → ℝ≥0∞} (hf : IsDriver c f ζ μ)
    {q : ℝ} (hq : 0 ≤ q) (x : ℝ) (hfin : ∀ᵐ w ∂μ, upperPassage x (f w) ≠ ⊤)
    (n : ℕ) :
    let T w := upperPassage x (f w)
    let S w := markSumBefore q (f w) (T w)
    let D := 2 ^ (n + 1) * ((n + 1 : ℝ≥0∞) * (∫⁻ z, negativeMarkPower q z ∂c.levy))
    (∫⁻ w, S w ^ (n + 1) ∂μ) ≤ 2 *
      (D * (∫⁻ w, T w ∂μ) + D ^ (n + 1) * (∫⁻ w, T w ^ (n + 1) ∂μ)) := by
  intro T S D
  let C := (n + 1 : ℝ≥0∞) * (∫⁻ z, negativeMarkPower q z ∂c.levy)
  let _ := hf.isProbabilityMeasure
  have hT : Measurable T :=
    N17.measurable_upperPassage measurable_const hf.measurable hf.cadlag
  have hS : Measurable S := (measurable_markSumBefore q).comp
    (hT.prodMk (GrowthFragmentationMartingales.N4.measurable_driverPath hf))
  let V (k : ℕ) (w : Ω) := min (S w) (k : ℝ≥0∞) ^ (n + 1)
  have hV (k : ℕ) : Measurable (V k) := (hS.min measurable_const).pow_const _
  have hmon : Monotone V := fun i j hij w => pow_le_pow_left'
    (min_le_min_left (S w) (Nat.cast_le.mpr hij)) _
  have hlim (w : Ω) : S w ^ (n + 1) = ⨆ k, V k w := by
    simp only [V, ← ENNReal.iSup_pow, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  simp_rw [hlim]
  rw [lintegral_iSup hV hmon]
  apply iSup_le
  intro k
  let I := ∫⁻ w, V k w ∂μ
  let J := D * (∫⁻ w, T w ∂μ) + D ^ (n + 1) * (∫⁻ w, T w ^ (n + 1) ∂μ)
  change I ≤ 2 * J
  have hI : I ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := (k : ℝ≥0∞) ^ (n + 1)) (by simp)
    exact (lintegral_mono (g := fun _ => (k : ℝ≥0∞) ^ (n + 1))
      fun w => pow_le_pow_left' (min_le_right (S w) _) _).trans_eq (by simp)
  have hh : I ≤ I / 2 + J := calc
    I ≤ ∫⁻ w, C * T w * (1 + min (S w) (k : ℝ≥0∞)) ^ n ∂μ :=
      lintegral_capped_stopped_power hf hq x hfin k n
    _ ≤ ∫⁻ w, V k w / 2 + (D * T w + (D * T w) ^ (n + 1)) ∂μ := by
      apply lintegral_mono
      intro w
      simpa only [V, D, C, mul_assoc] using
        absorb_power (C * T w) (min (S w) (k : ℝ≥0∞)) n
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [lintegral_add_left ((hV k).mul_const _) _,
        lintegral_mul_const _ (hV k), lintegral_add_left (hT.const_mul _) _]
      simp_rw [mul_pow]
      rw [lintegral_const_mul _ hT, lintegral_const_mul _ (hT.pow_const _)]
  have he : I / 2 + I / 2 ≤ J + I / 2 := by
    rw [ENNReal.add_halves, add_comm J]
    exact hh
  have hhalf := (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hI (by norm_num))).mp he
  rw [two_mul, ← ENNReal.add_halves I]
  exact add_le_add hhalf hhalf

end GrowthFragmentationArea.N8
