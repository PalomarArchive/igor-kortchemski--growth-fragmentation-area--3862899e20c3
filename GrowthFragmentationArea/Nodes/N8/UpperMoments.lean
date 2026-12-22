/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N8.MomentBound
public import GrowthFragmentationArea.Nodes.N8.Marks

/-! Linear small-level bounds for the moments of the stopped marked sum. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N8

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N5 (negativeMarkPower)
open GrowthFragmentationMartingales.N28 (markSumBefore measurable_markSumBefore)
open GrowthFragmentationMartingales.N17 (upperPassage)

theorem stopped_weight_nat_moment_bound {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c cp : Characteristics} {q r : ℝ} (hc : IsStanding c q r) (hcp : cp.IsShiftOf c r)
    {f : Ω → Path} {ζ : Ω → ℝ≥0∞} (hf : IsDriver cp f ζ ν) (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ x in 𝓝[>] 0,
      (∫⁻ w, markSumBefore q (f w) (upperPassage x (f w)) ^ (n + 1) ∂ν) ≤
        C * ENNReal.ofReal x := by
  obtain ⟨cp₀, hk₀, _, hl, hs₀⟩ := exists_shift_tilted c r (hc.pos.trans hc.lt)
    hc.kappa_upper ⟨1, zero_lt_one, fun _ hy => N1.kappa_ne_top_of_le hc (hc.lt.le.trans hy.1)⟩
  have hk := N13.killing_eq_zero_of_shift hc.kappa_upper hcp
  have hψ (v : ℝ) (hv : 0 ≤ v) : cp.Psi v = cp₀.Psi v := (hcp v hv).trans (hs₀ v hv).symm
  let hf₀ : IsDriver cp₀ f ζ ν :=
    { hf with
      laplace := fun s t hst v hv hfin => by
        rw [← hψ v hv, hk₀, ← hk]
        exact hf.laplace s t hst v hv (hψ v hv ▸ hfin)
      lifetime_gt := fun t => by rw [hk₀, ← hk]; exact hf.lifetime_gt t }
  let m := ∫⁻ z, negativeMarkPower q z ∂cp₀.levy
  have hm : m ≠ ⊤ := by
    change (∫⁻ z, negativeMarkPower q z ∂cp₀.levy) ≠ ⊤
    rw [hl]
    exact (N28.lintegral_negativeMarkPower_tilted_lt_top (hc.pos.trans hc.lt).le
      hc.kappa_upper hc.pos.le hc.kappa_lower.le).ne
  let D : ℝ≥0∞ := 2 ^ (n + 1) * ((n + 1 : ℝ≥0∞) * m)
  have htwo : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hn : (n + 1 : ℝ≥0∞) ≠ ⊤ := by simp
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top htwo) (ENNReal.mul_ne_top hn hm)
  obtain ⟨K₁, hK₁⟩ := IsStanding.exists_passageAbove_rpow_bound hc hcp hf (p := 1) le_rfl
  obtain ⟨K₂, hK₂⟩ := IsStanding.exists_passageAbove_rpow_bound hc hcp hf
    (p := ((n + 1 : ℕ) : ℝ)) (by exact_mod_cast Nat.le_add_left 1 n)
  refine ⟨2 * (D * ENNReal.ofReal K₁ + D ^ (n + 1) * ENNReal.ofReal K₂),
    ENNReal.mul_ne_top htwo (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top (ENNReal.pow_ne_top hD) ENNReal.ofReal_ne_top⟩), ?_⟩
  filter_upwards [self_mem_nhdsWithin, hK₁, hK₂] with x hx h1 h2
  have hx' : 0 < x := hx
  have he (w : Ω) := passageAbove_eq_upperPassage (hf.zero w) hx'
  simp_rw [he, ENNReal.rpow_one] at h1
  simp_rw [he, ENNReal.rpow_natCast] at h2
  have hfin : ∀ᵐ w ∂ν, upperPassage x (f w) ≠ ⊤ :=
    (hc.ae_eq_at_passageAbove_upper hcp hf hx').mono fun w hw => (he w ▸ hw.1).ne
  have ht (K : ℝ) : ENNReal.ofReal (K * x) = ENNReal.ofReal K * ENNReal.ofReal x := by
    rw [mul_comm K, ENNReal.ofReal_mul hx'.le, mul_comm]
  rw [ht] at h1 h2
  refine (lintegral_stopped_power hf₀ hc.pos.le x hfin n).trans ?_
  change 2 * (D * (∫⁻ w, upperPassage x (f w) ∂ν) +
      D ^ (n + 1) * (∫⁻ w, upperPassage x (f w) ^ (n + 1) ∂ν)) ≤ _
  refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl h1)
    (mul_le_mul' le_rfl h2))).trans_eq ?_
  rw [← mul_assoc D, ← mul_assoc (D ^ (n + 1)), ← add_mul, ← mul_assoc]

theorem stopped_weight_moment_bound {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {c cp : Characteristics} {q r : ℝ} (hc : IsStanding c q r) (hcp : cp.IsShiftOf c r)
    {f : Ω → Path} {ζ : Ω → ℝ≥0∞} (hf : IsDriver cp f ζ ν)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ x in 𝓝[>] 0,
      (∫⁻ w, markSumBefore q (f w) (upperPassage x (f w)) ^ p ∂ν) ≤ C * ENNReal.ofReal x := by
  let n := ⌈p⌉₊
  have hn : p ≤ ((n + 1 : ℕ) : ℝ) := (Nat.le_ceil p).trans (by exact_mod_cast Nat.le_succ n)
  obtain ⟨C₁, hC₁, h1⟩ := stopped_weight_nat_moment_bound hc hcp hf 0
  obtain ⟨C₂, hC₂, h2⟩ := stopped_weight_nat_moment_bound hc hcp hf n
  refine ⟨C₁ + C₂, ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩, ?_⟩
  filter_upwards [h1, h2] with x h1 h2
  let S (w : Ω) := markSumBefore q (f w) (upperPassage x (f w))
  have hS : Measurable S := (measurable_markSumBefore q).comp
    ((N17.measurable_upperPassage measurable_const hf.measurable hf.cadlag).prodMk
      (GrowthFragmentationMartingales.N4.measurable_driverPath hf))
  calc
    _ ≤ ∫⁻ w, S w + S w ^ (n + 1) ∂ν := by
      apply lintegral_mono
      intro w
      rcases le_total (S w) 1 with h | h
      · exact ((ENNReal.rpow_le_rpow_of_exponent_ge h hp).trans_eq (ENNReal.rpow_one _)).trans
          le_self_add
      · exact ((ENNReal.rpow_le_rpow_of_exponent_le h hn).trans_eq (ENNReal.rpow_natCast _ _)).trans
          le_add_self
    _ ≤ _ := by
      rw [lintegral_add_left hS, add_mul]
      exact add_le_add (by simpa only [zero_add, pow_one] using h1) h2

theorem area_moment_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {q r α : ℝ} (hc : IsStanding c q r)
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving c ξ ζ μ)
    {p : ℝ} (hp : 0 ≤ p) (hpr : p < r / q) :
    (∫⁻ w, ENNReal.ofReal (area α 1 q (ξ w) (ζ w)) ^ p ∂μ) ≠ ⊤ :=
  ne_top_of_le_ne_top (hc.lintegral_genLimit_rpow_lt_top (α := α) hξ hp hpr).ne
    (lintegral_mono fun _ => ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp)

theorem stopped_area_moment_bound {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {c cp : Characteristics} {q r α : ℝ}
    (hc : IsStanding c q r) (hcp : cp.IsShiftOf c r)
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving c ξ ζ μ)
    {ν : Measure S} {f : S → Path} {l : S → ℝ≥0∞} {Z : S → ℕ → ℝ}
    (hf : IsAreaMarked cp μ (fun w => area α 1 q (ξ w) (ζ w)) f l Z ν)
    {p : ℝ} (hp : 1 ≤ p) (hpr : p < r / q) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ x in 𝓝[>] 0,
      (∫⁻ w, markedSum (expPath (f w)) q (Z w) (Iio (passageAbove (f w) x)) ^ p ∂ν) ≤
        K * ENNReal.ofReal x := by
  let _ := (hξ.isDriver []).isProbabilityMeasure
  let M := ∫⁻ w, ENNReal.ofReal (area α 1 q (ξ w) (ζ w)) ^ p ∂μ
  have hM : M ≠ ⊤ := area_moment_ne_top hc hξ (zero_le_one.trans hp) hpr
  obtain ⟨C, hC, hbound⟩ := stopped_weight_moment_bound hc hcp hf.isDriver hp
  refine ⟨M * ENNReal.ofReal (Real.exp q) ^ p * C, by
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hM
      (ENNReal.rpow_lt_top_of_nonneg (zero_le_one.trans hp) ENNReal.ofReal_ne_top).ne) hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), hbound] with x hx hx1 hbx
  have hx' : 0 < x := hx
  have hcut := hc.ae_eq_at_passageAbove_upper hcp hf.isDriver hx'
  refine (lintegral_stopped_marks_le (measurable_area hξ) hf hc.pos hp hx' hcut).trans ?_
  rw [mul_assoc (M * _)]
  gcongr
  exact mul_le_of_le_one_right hc.pos.le hx1.le

end GrowthFragmentationArea.N8
