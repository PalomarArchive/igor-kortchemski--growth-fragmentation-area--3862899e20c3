/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N8.Marks
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The affine passage law bounds the mass of short intervals in the lower
driver's area distribution. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N8

/-- Markov's inequality for the real readout of an extended nonnegative sum. -/
theorem measure_toReal_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X μ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    μ {w | t < (X w).toReal} ≤
      (∫⁻ w, X w ^ s ∂μ) * ENNReal.ofReal (t ^ (-s)) := by
  have hpos : 0 < t ^ s := Real.rpow_pos_of_pos ht _
  have hε : ENNReal.ofReal (t ^ s) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have he : ENNReal.ofReal (t ^ (-s)) = (ENNReal.ofReal (t ^ s))⁻¹ := by
    rw [Real.rpow_neg ht.le, ENNReal.ofReal_inv_of_pos hpos]
  rw [he, ← div_eq_mul_inv]
  refine (measure_mono ?_).trans (meas_ge_le_lintegral_div (hX.pow_const s) hε ENNReal.ofReal_ne_top)
  intro w hw
  change t < (X w).toReal at hw
  have hbase : ENNReal.ofReal t ≤ X w :=
    (ENNReal.ofReal_le_ofReal hw.le).trans ENNReal.ofReal_toReal_le
  rw [← ENNReal.ofReal_rpow_of_nonneg ht.le hs.le]
  exact ENNReal.rpow_le_rpow hbase hs.le

private theorem rpow_ratio_sub_one_le {d a R : ℝ}
    (hR : 0 < R) (ha : 0 ≤ a) (haR : a ≤ R / 2) :
    (R / (R - a)) ^ d - 1 ≤ (2 * (⌈d⌉₊ : ℝ) * 2 ^ (⌈d⌉₊ - 1)) * (a / R) := by
  let n := ⌈d⌉₊
  let z := R / (R - a)
  have hden : 0 < R - a := by linarith
  have hz : 1 ≤ z := (le_div_iff₀ hden).mpr (by linarith)
  have hz2 : z ≤ 2 := (div_le_iff₀ hden).mpr (by linarith)
  have hza : z - 1 ≤ 2 * (a / R) := by
    have he : z - 1 = a / (R - a) := by
      dsimp [z]
      field_simp
      ring
    rw [he, show 2 * (a / R) = a / (R / 2) by ring]
    exact div_le_div_of_nonneg_left ha (by positivity) (by linarith)
  have hp := Real.rpow_le_rpow_of_exponent_le hz (Nat.le_ceil d)
  rw [Real.rpow_natCast] at hp
  have hh : z ^ n - 1 ≤ (z - 1) * n * 2 ^ (n - 1) := by
    have hz0 : 0 ≤ z := zero_le_one.trans hz
    have hzpow : 1 ≤ z ^ n := one_le_pow₀ hz
    simpa only [one_pow, abs_of_nonneg (sub_nonneg.mpr hzpow),
      abs_of_nonneg (sub_nonneg.mpr hz), abs_of_nonneg hz0, abs_one, max_eq_left hz]
      using (abs_pow_sub_pow_le (a := z) (b := (1 : ℝ)) (n := n)).trans
        (by rw [abs_of_nonneg hz0, abs_one, max_eq_left hz, abs_of_nonneg (sub_nonneg.mpr hz)]; gcongr)
  calc
    _ ≤ z ^ n - 1 := sub_le_sub_right hp 1
    _ ≤ _ := hh.trans (by
      calc
        _ ≤ (2 * (a / R)) * n * 2 ^ (n - 1) := by gcongr
        _ = _ := by ring)

theorem measure_Ioc_le_scaled_tail {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {d : ℝ} (hd : 0 ≤ d)
    (hscale : ∀ l r : ℝ, 0 < l → l < r →
      ρ (Ioi l) ≤ ENNReal.ofReal ((r / l) ^ d) * ρ (Ioi r))
    {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    ρ (Ioc l r) ≤ ENNReal.ofReal ((r / l) ^ d - 1) * ρ (Ioi r) := by
  rcases hlr.eq_or_lt with h | h
  · subst r
    simp
  have hratio : 1 ≤ (r / l) ^ d := Real.one_le_rpow
    ((le_div_iff₀ hl).mpr (by simpa using h.le)) hd
  have he : ENNReal.ofReal ((r / l) ^ d) =
      ENNReal.ofReal ((r / l) ^ d - 1) + 1 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hratio) zero_le_one,
      sub_add_cancel]
  have hset : Ioc l r ∪ Ioi r = Ioi l := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact hz.1
      · exact h.trans hz
    · intro hz
      rcases le_or_gt z r with hzr | hzr
      · exact Or.inl ⟨hz, hzr⟩
      · exact Or.inr hzr
  have hdis : Disjoint (Ioc l r) (Ioi r) :=
    Set.disjoint_left.mpr fun _ hz hzr => hzr.not_ge hz.2
  have hh := hscale l r hl h
  rw [← hset, measure_union hdis measurableSet_Ioi, he, add_mul, one_mul] at hh
  exact (ENNReal.add_le_add_iff_right (measure_ne_top ρ _)).mp hh

/-- Uniform short-interval estimate after rescaling, obtained from a tail moment
and the affine inequality for the tail. -/
theorem measure_scaled_window_le {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {d s B : ℝ} (hd : 0 ≤ d) (hs : 0 < s) (hB : 0 < B)
    (hscale : ∀ l r : ℝ, 0 < l → l < r →
      ρ (Ioi l) ≤ ENNReal.ofReal ((r / l) ^ d) * ρ (Ioi r))
    {M : ℝ≥0∞} (htail : ∀ t : ℝ, 0 < t → ρ (Ioi t) ≤ M * ENNReal.ofReal (t ^ (-s))) :
    ∃ C : ℝ≥0∞, (M ≠ ⊤ → C ≠ ⊤) ∧
      ∀ {R a b : ℝ}, 0 < R → 0 ≤ a → a ≤ R / 2 → 0 < b → b ≤ B →
        ρ {v | R - a < b * v ∧ b * v ≤ R} ≤ C * ENNReal.ofReal a * ENNReal.ofReal (R ^ (-(s + 1))) := by
  let D : ℝ := 2 * (⌈d⌉₊ : ℝ) * 2 ^ (⌈d⌉₊ - 1)
  have hD : 0 ≤ D := by positivity
  refine ⟨M * ENNReal.ofReal (D * B ^ s), fun hm => ENNReal.mul_ne_top hm ENNReal.ofReal_ne_top,
    ?_⟩
  intro R a b hR ha haR hb hbB
  have hl : 0 < (R - a) / b := div_pos (by linarith) hb
  have hr : 0 < R / b := div_pos hR hb
  have hle : (R - a) / b ≤ R / b := div_le_div_of_nonneg_right (by linarith) hb.le
  have he : {v | R - a < b * v ∧ b * v ≤ R} = Ioc ((R - a) / b) (R / b) := by
    ext v
    simp only [mem_ofPred_eq, mem_Ioc, div_lt_iff₀ hb, le_div_iff₀ hb]
    rw [mul_comm v b]
  have hz : (R / b) / ((R - a) / b) = R / (R - a) := by
    field_simp [hb.ne']
  have hp : (R / b) ^ (-s) ≤ B ^ s * R ^ (-s) := by
    rw [Real.div_rpow hR.le hb.le, Real.rpow_neg hb.le, div_inv_eq_mul, mul_comm (R ^ (-s))]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb.le hbB hs.le)
      (Real.rpow_nonneg hR.le _)
  rw [he]
  refine (measure_Ioc_le_scaled_tail hd hscale hl hle).trans ?_
  rw [hz]
  calc
    _ ≤ ENNReal.ofReal (D * (a / R)) * (M * ENNReal.ofReal (B ^ s * R ^ (-s))) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (rpow_ratio_sub_one_le (d := d) hR ha haR))
        ((htail _ hr).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hp)))
    _ = _ := by
      have hreal : (D * (a / R)) * (B ^ s * R ^ (-s)) =
          (D * B ^ s) * a * R ^ (-(s + 1)) := by
        rw [show -(s + 1) = -1 + -s by ring, Real.rpow_add hR, Real.rpow_neg_one]
        simp only [div_eq_mul_inv]
        ring
      rw [mul_left_comm _ M, ← ENNReal.ofReal_mul (mul_nonneg hD (div_nonneg ha hR.le)),
        hreal, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hD (Real.rpow_nonneg hB.le _)) ha),
        ENNReal.ofReal_mul (mul_nonneg hD (Real.rpow_nonneg hB.le _))]
      ac_rfl

end GrowthFragmentationArea.N8
