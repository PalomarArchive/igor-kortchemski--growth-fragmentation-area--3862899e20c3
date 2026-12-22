/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N8.TailWindows

/-! Product-measure and limit estimates for crossings of a high level. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N8

/-- Split the crossing event according to whether the increment is above half
the target level. -/
theorem measure_crossing_le {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {ν : Measure S} [IsProbabilityMeasure ν]
    {A : Ω → ℝ≥0∞} (hA : AEMeasurable A μ) {V : S → ℝ} (hV : Measurable V)
    {R b q : ℝ} (hR : 0 < R) (hq : 0 < q)
    {C : ℝ≥0∞}
    (hwindow : ∀ a : ℝ, 0 ≤ a → a ≤ R / 2 →
      ν {w | R - a < b * V w ∧ b * V w ≤ R} ≤ C * ENNReal.ofReal a * ENNReal.ofReal (R ^ (-q))) :
    (μ.prod ν) {z | R - b * V z.2 < (A z.1).toReal ∧ 0 ≤ R - b * V z.2} ≤
      (ENNReal.ofReal (2 ^ q) * (∫⁻ w, A w ^ q ∂μ) + C * (∫⁻ w, A w ∂μ)) *
        ENNReal.ofReal (R ^ (-q)) := by
  let X := hA.mk A
  have hX : Measurable X := hA.measurable_mk
  have he : A =ᵐ[μ] X := hA.ae_eq_mk
  rw [measure_congr (show
      {z : Ω × S | R - b * V z.2 < (A z.1).toReal ∧ 0 ≤ R - b * V z.2} =ᵐ[μ.prod ν]
      {z : Ω × S | R - b * V z.2 < (X z.1).toReal ∧ 0 ≤ R - b * V z.2} by
    filter_upwards [N7.ae_prod_left (Q := ν) he] with z hz
    simp [hz]),
    lintegral_congr_ae (he.mono fun _ hw => congrArg (fun z : ℝ≥0∞ => z ^ q) hw),
    lintegral_congr_ae he]
  let E : Set (Ω × S) := {z | R - b * V z.2 < (X z.1).toReal ∧ 0 ≤ R - b * V z.2}
  change (μ.prod ν) E ≤ _
  have hE : MeasurableSet E := by
    have hg : Measurable (fun z : Ω × S => R - b * V z.2) :=
      measurable_const.sub ((hV.comp measurable_snd).const_mul b)
    exact (measurableSet_lt hg (hX.ennreal_toReal.comp measurable_fst)).inter
      (measurableSet_le measurable_const hg)
  let D := ENNReal.ofReal (2 ^ q)
  let L := ENNReal.ofReal (R ^ (-q))
  have hstep (w : Ω) : ν (Prod.mk w ⁻¹' E) ≤ (D * X w ^ q + C * X w) * L := by
    by_cases hw : (X w).toReal ≤ R / 2
    · have hset : Prod.mk w ⁻¹' E =
          {v | R - (X w).toReal < b * V v ∧ b * V v ≤ R} := by
        ext v
        change R - b * V v < (X w).toReal ∧ 0 ≤ R - b * V v ↔ _
        simp only [mem_ofPred_eq]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hset]
      exact (hwindow _ ENNReal.toReal_nonneg hw).trans
        (mul_le_mul' ((mul_le_mul' le_rfl ENNReal.ofReal_toReal_le).trans le_add_self) le_rfl)
    · apply (measure_mono (subset_univ _)).trans
      rw [measure_univ]
      have hR2 : 0 < R / 2 := by positivity
      have hb : (ENNReal.ofReal (R / 2)) ^ q ≤ X w ^ q :=
        ENNReal.rpow_le_rpow
          ((ENNReal.ofReal_le_ofReal (le_of_not_ge hw)).trans ENNReal.ofReal_toReal_le) hq.le
      have heq : D * (ENNReal.ofReal (R / 2)) ^ q * L = 1 := by
        dsimp only [D, L]
        rw [ENNReal.ofReal_rpow_of_nonneg hR2.le hq.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q),
          ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hR2.le q)),
          Real.div_rpow hR.le (by norm_num), mul_div_left_comm,
          div_self (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne',
          mul_one, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      rw [← heq]
      exact mul_le_mul' ((mul_le_mul' le_rfl hb).trans le_self_add) le_rfl
  calc
    _ = ∫⁻ w, ν (Prod.mk w ⁻¹' E) ∂μ := Measure.prod_apply hE
    _ ≤ ∫⁻ w, (D * X w ^ q + C * X w) * L ∂μ := lintegral_mono hstep
    _ = _ := by
      have hm : Measurable (fun w => D * X w ^ q + C * X w) :=
        ((hX.pow_const q).const_mul D).add (hX.const_mul C)
      rw [lintegral_mul_const _ hm,
        lintegral_add_left (f := fun w => D * X w ^ q) ((hX.pow_const q).const_mul D),
        lintegral_const_mul _ (hX.pow_const q), lintegral_const_mul _ hX]

/-- Linear small-level moment bounds and a uniform short-window bound imply
the small-level limsup estimate. -/
theorem tendsto_crossing_limsup {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {ν : Measure S} [IsProbabilityMeasure ν]
    {A : ℝ → Ω → ℝ≥0∞} {V : S → ℝ} (hV : Measurable V) {b : ℝ → ℝ}
    (hA : ∀ x : ℝ, 0 < x → AEMeasurable (A x) μ)
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q)
    {K₁ K₂ C : ℝ≥0∞} (hK₁ : K₁ ≠ ⊤) (hK₂ : K₂ ≠ ⊤) (hC : C ≠ ⊤)
    (h₁ : ∀ᶠ x in 𝓝[>] 0, (∫⁻ w, A x w ∂μ) ≤ K₁ * ENNReal.ofReal x)
    (h₂ : ∀ᶠ x in 𝓝[>] 0, (∫⁻ w, A x w ^ q ∂μ) ≤ K₂ * ENNReal.ofReal x)
    (hwin : ∀ R : ℝ, 0 < R → ∀ᶠ x in 𝓝[>] 0, ∀ a : ℝ, 0 ≤ a → a ≤ R / 2 →
      ν {w | R - a < b x * V w ∧ b x * V w ≤ R} ≤ C * ENNReal.ofReal a * ENNReal.ofReal (R ^ (-q))) :
    Tendsto (fun R : ℝ => ENNReal.ofReal (R ^ p) *
      limsup (fun x : ℝ => ENNReal.ofReal (1 / x) *
        (μ.prod ν) {v | R - b x * V v.2 < (A x v.1).toReal ∧
          0 ≤ R - b x * V v.2}) (𝓝[>] 0)) atTop (𝓝 0) := by
  let D := ENNReal.ofReal (2 ^ q)
  let K := D * K₂ + C * K₁
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₂, ENNReal.mul_ne_top hC hK₁⟩
  have hq : 0 < q := (zero_lt_one.trans_le hp).trans hpq
  have hlim (R : ℝ) (hR : 0 < R) :
      limsup (fun x : ℝ => ENNReal.ofReal (1 / x) *
        (μ.prod ν) {v | R - b x * V v.2 < (A x v.1).toReal ∧
          0 ≤ R - b x * V v.2}) (𝓝[>] 0) ≤ K * ENNReal.ofReal (R ^ (-q)) := by
    apply limsup_le_of_le
    · isBoundedDefault
    filter_upwards [self_mem_nhdsWithin, h₁, h₂, hwin R hR] with x hx h1 h2 hw
    have hx' : 0 < x := hx
    have hprod := measure_crossing_le (hA x hx') hV hR hq hw
    calc
      _ ≤ ENNReal.ofReal (1 / x) *
        ((D * (K₂ * ENNReal.ofReal x) + C * (K₁ * ENNReal.ofReal x)) *
          ENNReal.ofReal (R ^ (-q))) :=
        mul_le_mul' le_rfl (hprod.trans (mul_le_mul'
          (add_le_add (mul_le_mul' le_rfl h2) (mul_le_mul' le_rfl h1)) le_rfl))
      _ = _ := by
        rw [← mul_assoc D, ← mul_assoc C, ← add_mul, one_div, ENNReal.ofReal_inv_of_pos hx']
        change (ENNReal.ofReal x)⁻¹ * ((K * ENNReal.ofReal x) * ENNReal.ofReal (R ^ (-q))) = _
        rw [show (ENNReal.ofReal x)⁻¹ * ((K * ENNReal.ofReal x) * ENNReal.ofReal (R ^ (-q))) =
            K * ((ENNReal.ofReal x)⁻¹ * ENNReal.ofReal x) * ENNReal.ofReal (R ^ (-q)) by ac_rfl,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hx').ne' ENNReal.ofReal_ne_top, mul_one]
  have hrpow : Tendsto (fun R : ℝ => R ^ (p - q)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hpq)
  have hvanish : Tendsto (fun R : ℝ => K * ENNReal.ofReal (R ^ (p - q))) atTop (𝓝 0) := by
    have h₀ : Tendsto (fun R : ℝ => ENNReal.ofReal (R ^ (p - q))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hrpow
    have hh := ((ENNReal.continuous_const_mul hK).tendsto (0 : ℝ≥0∞)).comp h₀
    simpa only [Function.comp_def, ENNReal.ofReal_zero, mul_zero] using hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvanish
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  refine (mul_le_mul' le_rfl (hlim R hR)).trans_eq ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR]
  rfl

end GrowthFragmentationArea.N8
