/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N2Area
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Order.Filter.CountablyGenerated

/-!
# Measurability of derivatives of parameterized monotone functions

For a jointly measurable family `F : α → ℝ → ℝ` of monotone functions, we show that
`x ↦ deriv (F x) r` is measurable. The derivative is expressed through the four Dini
derivatives at `r`, which are liminf/limsup of rational slopes and hence measurable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N13

/-- Positive rationals. -/
abbrev QPos := {q : ℚ // 0 < q}

/-- The filter of positive rationals tending to `0` from above. -/
noncomputable def qPosFilter : Filter QPos :=
  Filter.comap (fun q : QPos => (q.1 : ℝ)) (𝓝[>] (0 : ℝ))

theorem qPosFilter_hasCountableBasis :
    qPosFilter.HasCountableBasis (fun _ : ℕ => True)
      (fun n : ℕ => {q : QPos | (q.1 : ℝ) < 1 / ((n : ℝ) + 1)}) := by
  have hopen (n : ℕ) : Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ 𝓝[>] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨Iio (1 / ((n : ℝ) + 1)), isOpen_Iio, by simpa using hpos, ?_⟩
    intro x hx
    exact ⟨hx.2, hx.1⟩
  have hmem (n : ℕ) : {q : QPos | (q.1 : ℝ) < 1 / ((n : ℝ) + 1)} ∈ qPosFilter := by
    change _ ∈ Filter.comap (fun q : QPos => (q.1 : ℝ)) (𝓝[>] (0 : ℝ))
    rw [Filter.mem_comap]
    exact ⟨Ioo 0 (1 / ((n : ℝ) + 1)), hopen n, fun q hq => hq.2⟩
  refine ⟨Filter.HasBasis.mk ?_, Set.to_countable _⟩
  intro U
  constructor
  · intro hU
    change U ∈ Filter.comap (fun q : QPos => (q.1 : ℝ)) (𝓝[>] (0 : ℝ)) at hU
    rw [Filter.mem_comap] at hU
    obtain ⟨t, ht, htsub⟩ := hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp ht
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    refine ⟨n, trivial, ?_⟩
    intro q hq
    apply htsub
    apply hball
    have hqpos : (0 : ℝ) < (q.1 : ℝ) := Rat.cast_pos.mpr q.2
    have hqlt : (q.1 : ℝ) < 1 / ((n : ℝ) + 1) := hq
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hbound : 1 / ((n : ℝ) + 1) < ε := by
      have : (n : ℝ) > 1 / ε := hn
      have h2 : (n : ℝ) + 1 > 1 / ε := by linarith
      exact (div_lt_iff₀ hnpos).mpr (by
        have := mul_lt_mul_of_pos_left h2 hε
        field_simp [hε.ne'] at this
        linarith)
    refine ⟨Metric.mem_ball.mpr ?_, hqpos⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hqpos]
    exact hqlt.trans hbound
  · rintro ⟨n, -, hn⟩
    exact Filter.mem_of_superset (hmem n) hn

/-- The right slope of a function at `r` with step `q`. -/
noncomputable def slopeRight (F : ℝ → ℝ) (r q : ℝ) : ℝ := (F (r + q) - F r) / q

/-- The left slope of a function at `r` with step `q`. -/
noncomputable def slopeLeft (F : ℝ → ℝ) (r q : ℝ) : ℝ := (F r - F (r - q)) / q

/-- Upper and lower right Dini derivatives. -/
noncomputable def rightUpper (F : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  limsup (fun q : QPos => ENNReal.ofReal (slopeRight F r (q.1 : ℝ))) qPosFilter

noncomputable def rightLower (F : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  liminf (fun q : QPos => ENNReal.ofReal (slopeRight F r (q.1 : ℝ))) qPosFilter

/-- Upper and lower left Dini derivatives. -/
noncomputable def leftUpper (F : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  limsup (fun q : QPos => ENNReal.ofReal (slopeLeft F r (q.1 : ℝ))) qPosFilter

noncomputable def leftLower (F : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  liminf (fun q : QPos => ENNReal.ofReal (slopeLeft F r (q.1 : ℝ))) qPosFilter

theorem measurable_rightUpper {α : Type*} [MeasurableSpace α] {F : α → ℝ → ℝ}
    (hF : Measurable fun p : α × ℝ => F p.1 p.2) (r : ℝ) :
    Measurable fun x => rightUpper (F x) r := by
  apply Measurable.limsup' (u := qPosFilter)
  · intro q
    have h1 : Measurable fun x => F x (r + (q.1 : ℝ)) :=
      hF.comp (measurable_id.prodMk measurable_const)
    have h0 : Measurable fun x => F x r :=
      hF.comp (measurable_id.prodMk measurable_const)
    exact ENNReal.measurable_ofReal.comp ((h1.sub h0).div_const _)
  · exact qPosFilter_hasCountableBasis
  · intro n
    exact Set.to_countable _

theorem measurable_rightLower {α : Type*} [MeasurableSpace α] {F : α → ℝ → ℝ}
    (hF : Measurable fun p : α × ℝ => F p.1 p.2) (r : ℝ) :
    Measurable fun x => rightLower (F x) r := by
  apply Measurable.liminf' (v := qPosFilter)
  · intro q
    have h1 : Measurable fun x => F x (r + (q.1 : ℝ)) :=
      hF.comp (measurable_id.prodMk measurable_const)
    have h0 : Measurable fun x => F x r :=
      hF.comp (measurable_id.prodMk measurable_const)
    exact ENNReal.measurable_ofReal.comp ((h1.sub h0).div_const _)
  · exact qPosFilter_hasCountableBasis
  · intro n
    exact Set.to_countable _

theorem measurable_leftUpper {α : Type*} [MeasurableSpace α] {F : α → ℝ → ℝ}
    (hF : Measurable fun p : α × ℝ => F p.1 p.2) (r : ℝ) :
    Measurable fun x => leftUpper (F x) r := by
  apply Measurable.limsup' (u := qPosFilter)
  · intro q
    have h1 : Measurable fun x => F x (r - (q.1 : ℝ)) :=
      hF.comp (measurable_id.prodMk measurable_const)
    have h0 : Measurable fun x => F x r :=
      hF.comp (measurable_id.prodMk measurable_const)
    exact ENNReal.measurable_ofReal.comp ((h0.sub h1).div_const _)
  · exact qPosFilter_hasCountableBasis
  · intro n
    exact Set.to_countable _

theorem measurable_leftLower {α : Type*} [MeasurableSpace α] {F : α → ℝ → ℝ}
    (hF : Measurable fun p : α × ℝ => F p.1 p.2) (r : ℝ) :
    Measurable fun x => leftLower (F x) r := by
  apply Measurable.liminf' (v := qPosFilter)
  · intro q
    have h1 : Measurable fun x => F x (r - (q.1 : ℝ)) :=
      hF.comp (measurable_id.prodMk measurable_const)
    have h0 : Measurable fun x => F x r :=
      hF.comp (measurable_id.prodMk measurable_const)
    exact ENNReal.measurable_ofReal.comp ((h0.sub h1).div_const _)
  · exact qPosFilter_hasCountableBasis
  · intro n
    exact Set.to_countable _

end GrowthFragmentationArea.N13

namespace GrowthFragmentationArea.N13

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

instance qPosFilter_neBot : qPosFilter.NeBot := by
  rw [qPosFilter, Filter.comap_neBot_iff]
  intro t ht
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at ht
  obtain ⟨u, hu, husub⟩ := ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (show (0 : ℝ) < min ε 1 by positivity)
  have hqpos : (0 : ℝ) < (q : ℝ) := hq0
  have hqlt : (q : ℝ) < ε := lt_of_lt_of_le hqε (min_le_left _ _)
  refine ⟨⟨q, Rat.cast_pos.mp hq0⟩, husub ⟨?_, hqpos⟩⟩
  exact hball (Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos hqpos]; exact hqlt))

theorem slopeRight_nonneg {F : ℝ → ℝ} (hF : Monotone F) (r : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ slopeRight F r q := by
  unfold slopeRight
  by_cases h0 : q = 0
  · simp [h0]
  · have hpos : 0 < q := lt_of_le_of_ne hq (Ne.symm h0)
    exact div_nonneg (sub_nonneg.mpr (hF (le_add_of_nonneg_right hq))) hpos.le

theorem slopeLeft_nonneg {F : ℝ → ℝ} (hF : Monotone F) (r : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ slopeLeft F r q := by
  unfold slopeLeft
  by_cases h0 : q = 0
  · simp [h0]
  · have hpos : 0 < q := lt_of_le_of_ne hq (Ne.symm h0)
    exact div_nonneg (sub_nonneg.mpr (hF (sub_le_self r hq))) hpos.le

theorem tendsto_slopeRight_of_hasDerivWithinAt_Ioi {F : ℝ → ℝ} {r L : ℝ}
    (h : HasDerivWithinAt F L (Ioi r) r) :
    Tendsto (fun q : ℝ => slopeRight F r q) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hr : r ∉ Ioi r := by simp
  have hsl : Tendsto (slope F r) (𝓝[>] r) (𝓝 L) := by
    rw [hasDerivWithinAt_iff_tendsto_slope' hr] at h
    exact h
  have hadd : Tendsto (fun q : ℝ => r + q) (𝓝[>] (0 : ℝ)) (𝓝[>] r) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto ((fun _ : ℝ => r) + id) (𝓝 (0 : ℝ)) (𝓝 (r + 0)) :=
        (((continuous_const : Continuous fun _ : ℝ => r).add continuous_id)).tendsto (0 : ℝ)
      have heq : ((fun _ : ℝ => r) + id) = (fun q : ℝ => r + q) := by
        funext q
        simp
      rw [heq] at h0
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have hq' : 0 < q := hq
      show r < r + q
      linarith
  have hcomp := hsl.comp hadd
  refine hcomp.congr' (Filter.Eventually.of_forall fun q => ?_)
  simp [slope, slopeRight, div_eq_inv_mul]

theorem rightUpper_eq_rightLower_of_tendsto_slopeRight {F : ℝ → ℝ} {r L : ℝ}
    (h : Tendsto (fun q : ℝ => slopeRight F r q) (𝓝[>] (0 : ℝ)) (𝓝 L)) (_hL : 0 ≤ L) :
    rightUpper F r = ENNReal.ofReal L ∧ rightLower F r = ENNReal.ofReal L := by
  have hcomp : Tendsto (fun q : QPos => slopeRight F r (q.1 : ℝ)) qPosFilter (𝓝 L) := by
    rw [qPosFilter]
    exact h.comp tendsto_comap
  have hof : Tendsto (fun q : QPos => ENNReal.ofReal (slopeRight F r (q.1 : ℝ)))
      qPosFilter (𝓝 (ENNReal.ofReal L)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcomp
  exact ⟨hof.limsup_eq, hof.liminf_eq⟩

/-- A rational limit of slopes extends to a real limit by monotonicity. -/
theorem tendsto_slopeRight_of_tendsto_qPos {F : ℝ → ℝ} (hF : Monotone F) {r L : ℝ}
    (h : Tendsto (fun q : QPos => slopeRight F r (q.1 : ℝ)) qPosFilter (𝓝 L)) :
    Tendsto (fun q : ℝ => slopeRight F r q) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hL0 : 0 ≤ L := by
    apply ge_of_tendsto h
    filter_upwards with q
    exact slopeRight_nonneg hF r (le_of_lt (Rat.cast_pos.mpr q.2))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let ε' : ℝ := min ε 1
  have hε'pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hε'le1 : ε' ≤ 1 := min_le_right _ _
  have hmem : {q : QPos | dist (slopeRight F r (q.1 : ℝ)) L < ε' / 4} ∈ qPosFilter :=
    (Metric.tendsto_nhds.mp h) (ε' / 4) (by positivity)
  change _ ∈ Filter.comap (fun q : QPos => (q.1 : ℝ)) (𝓝[>] (0 : ℝ)) at hmem
  rw [Filter.mem_comap] at hmem
  obtain ⟨t, ht, htsub⟩ := hmem
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhdsWithin_iff.mp ht
  let η : ℝ := ε' / (8 * (L + 2))
  have hL2 : 0 < L + 2 := by linarith
  have hηpos : 0 < η := by positivity
  have hη_lt : η < 1 := by
    dsimp [η]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hε'le1]
  have hηL2 : η * (L + 2) = ε' / 8 := by
    dsimp [η]
    field_simp [hL2.ne']
  let δ : ℝ := min (ε₀ / 2) (1 / 2)
  have hδ : 0 < δ := by simp [δ, hε₀]
  refine ⟨δ, hδ, ?_⟩
  intro h hhpos hhδ
  have hhpos' : 0 < h := hhpos
  have hhδ' : h < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhpos'] at hhδ
    exact hhδ
  have hhltε₀ : h < ε₀ / 2 := lt_of_lt_of_le hhδ' (min_le_left _ _)
  have h1ηpos : 0 < 1 - η := by linarith
  obtain ⟨q₁, hq₁lo, hq₁hi⟩ := exists_rat_btwn
    (show h * (1 - η) < h by nlinarith [hhpos', hηpos])
  obtain ⟨q₂, hq₂lo, hq₂hi⟩ := exists_rat_btwn
    (show h < h * (1 + η) by nlinarith [hhpos', hηpos])
  have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by
    have : 0 < h * (1 - η) := mul_pos hhpos' h1ηpos
    linarith
  have hq₂pos : (0 : ℝ) < (q₂ : ℝ) := lt_trans hhpos' hq₂lo
  have hq₁ltε₀ : (q₁ : ℝ) < ε₀ := by linarith [hq₁hi, hhltε₀]
  have hq₂ltε₀ : (q₂ : ℝ) < ε₀ := by
    have h1η : 1 + η < 2 := by linarith
    have hmul : h * (1 + η) < h * 2 := mul_lt_mul_of_pos_left h1η hhpos'
    have hq₂lt : (q₂ : ℝ) < h * 2 := lt_trans hq₂hi hmul
    linarith [hhltε₀, hq₂lt]
  have hdist₁ : dist (slopeRight F r (q₁ : ℝ)) L < ε' / 4 := by
    have hv : (⟨q₁, Rat.cast_pos.mp hq₁pos⟩ : QPos) ∈ (fun q : QPos => (q.1 : ℝ)) ⁻¹' t := by
      apply hball
      refine ⟨?_, hq₁pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq₁pos]
      exact hq₁ltε₀
    exact htsub hv
  have hdist₂ : dist (slopeRight F r (q₂ : ℝ)) L < ε' / 4 := by
    have hv : (⟨q₂, Rat.cast_pos.mp hq₂pos⟩ : QPos) ∈ (fun q : QPos => (q.1 : ℝ)) ⁻¹' t := by
      apply hball
      refine ⟨?_, hq₂pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq₂pos]
      exact hq₂ltε₀
    exact htsub hv
  have hb₁ : L - ε' / 4 < slopeRight F r (q₁ : ℝ) := by
    have := (abs_lt.mp (by simpa [Real.dist_eq] using hdist₁)).1
    linarith
  have hb₂ : slopeRight F r (q₂ : ℝ) < L + ε' / 4 := by
    have := (abs_lt.mp (by simpa [Real.dist_eq] using hdist₂)).2
    linarith
  have hq₁eq : (q₁ : ℝ) * slopeRight F r (q₁ : ℝ) = F (r + (q₁ : ℝ)) - F r := by
    unfold slopeRight
    field_simp [hq₁pos.ne']
  have hq₂eq : (q₂ : ℝ) * slopeRight F r (q₂ : ℝ) = F (r + (q₂ : ℝ)) - F r := by
    unfold slopeRight
    field_simp [hq₂pos.ne']
  have hheq : h * slopeRight F r h = F (r + h) - F r := by
    unfold slopeRight
    field_simp [hhpos'.ne']
  have hsqueeze : (q₁ : ℝ) * slopeRight F r (q₁ : ℝ) ≤ h * slopeRight F r h ∧
      h * slopeRight F r h ≤ (q₂ : ℝ) * slopeRight F r (q₂ : ℝ) := by
    rw [hq₁eq, hq₂eq, hheq]
    refine ⟨sub_le_sub_right (hF (by linarith : r + (q₁ : ℝ) ≤ r + h)) _, ?_⟩
    exact sub_le_sub_right (hF (by linarith : r + h ≤ r + (q₂ : ℝ))) _
  have hs₂ : 0 ≤ slopeRight F r (q₂ : ℝ) := slopeRight_nonneg hF r hq₂pos.le
  have hupper : slopeRight F r h < L + ε := by
    have hle : h * slopeRight F r h < h * ((L + ε' / 4) * (1 + η)) := by
      refine lt_of_le_of_lt (hsqueeze.2) ?_
      have hq₂le : (q₂ : ℝ) ≤ h * (1 + η) := hq₂hi.le
      calc
        (q₂ : ℝ) * slopeRight F r (q₂ : ℝ) ≤ (h * (1 + η)) * slopeRight F r (q₂ : ℝ) :=
          mul_le_mul_of_nonneg_right hq₂le hs₂
        _ < (h * (1 + η)) * (L + ε' / 4) :=
          mul_lt_mul_of_pos_left hb₂ (by positivity)
        _ = h * ((L + ε' / 4) * (1 + η)) := by ring
    have hdiv : slopeRight F r h < (L + ε' / 4) * (1 + η) :=
      lt_of_mul_lt_mul_left hle hhpos'.le
    have hηprod : η * (L + ε' / 4) ≤ ε' / 8 := by
      calc
        η * (L + ε' / 4) ≤ η * (L + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hηpos.le
        _ = ε' / 8 := hηL2
    have hbound : (L + ε' / 4) * (1 + η) ≤ L + ε' := by
      have hEq : (L + ε' / 4) * (1 + η) = L + ε' / 4 + η * (L + ε' / 4) := by ring
      rw [hEq]
      linarith
    linarith [hε'le]
  have hlower : L - ε' < slopeRight F r h := by
    by_cases hLsmall : L < ε' / 2
    · linarith [slopeRight_nonneg hF r hhpos'.le]
    · have hLpos : 0 ≤ L - ε' / 4 := by linarith
      have hle : h * ((1 - η) * (L - ε' / 4)) ≤ h * slopeRight F r h := by
        have hq₁ge : h * (1 - η) ≤ (q₁ : ℝ) := hq₁lo.le
        calc
          h * ((1 - η) * (L - ε' / 4)) = (h * (1 - η)) * (L - ε' / 4) := by ring
          _ ≤ (q₁ : ℝ) * (L - ε' / 4) := mul_le_mul_of_nonneg_right hq₁ge hLpos
          _ ≤ (q₁ : ℝ) * slopeRight F r (q₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hb₁.le hq₁pos.le
          _ ≤ h * slopeRight F r h := hsqueeze.1
      have hdiv : (1 - η) * (L - ε' / 4) ≤ slopeRight F r h :=
        le_of_mul_le_mul_left hle hhpos'
      have hηL : η * L ≤ ε' / 8 := by
        calc
          η * L ≤ η * (L + 2) := mul_le_mul_of_nonneg_left (by linarith) hηpos.le
          _ = ε' / 8 := hηL2
      have hstrict : L - ε' < (1 - η) * (L - ε' / 4) := by
        have hEq : (1 - η) * (L - ε' / 4) = L - ε' / 4 - η * L + η * (ε' / 4) := by ring
        rw [hEq]
        have hηε : 0 ≤ η * (ε' / 4) := by positivity
        linarith
      linarith [hdiv, hstrict]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem tendsto_slopeRight_of_rightDini {F : ℝ → ℝ} (hF : Monotone F) {r : ℝ}
    (h : rightUpper F r = rightLower F r) (hfin : rightUpper F r < ⊤) :
    Tendsto (fun q : ℝ => slopeRight F r q) (𝓝[>] (0 : ℝ)) (𝓝 (rightUpper F r).toReal) := by
  have ht : Tendsto (fun q : QPos => ENNReal.ofReal (slopeRight F r (q.1 : ℝ)))
      qPosFilter (𝓝 (rightUpper F r)) := by
    have := tendsto_of_liminf_eq_limsup (f := qPosFilter)
      (u := fun q : QPos => ENNReal.ofReal (slopeRight F r (q.1 : ℝ)))
      (a := rightUpper F r) ?_ ?_
    · exact this
    · show rightLower F r = rightUpper F r
      rw [← h]
    · rfl
  have hreal : Tendsto (fun q : QPos => slopeRight F r (q.1 : ℝ)) qPosFilter
      (𝓝 (rightUpper F r).toReal) := by
    have hcont : ContinuousAt (fun x : ℝ≥0∞ => x.toReal) (rightUpper F r) :=
      ENNReal.continuousAt_toReal hfin.ne
    have := hcont.tendsto.comp ht
    refine this.congr' (Filter.Eventually.of_forall fun q => ?_)
    exact ENNReal.toReal_ofReal (slopeRight_nonneg hF r (le_of_lt (Rat.cast_pos.mpr q.2)))
  exact tendsto_slopeRight_of_tendsto_qPos hF hreal

end GrowthFragmentationArea.N13

namespace GrowthFragmentationArea.N13

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

/-- Reflection of a function, used to reduce left derivatives to right derivatives. -/
noncomputable def flipFun (F : ℝ → ℝ) : ℝ → ℝ := fun s => -F (-s)

theorem monotone_flipFun {F : ℝ → ℝ} (hF : Monotone F) : Monotone (flipFun F) := by
  intro a b hab
  have h := hF (neg_le_neg hab)
  dsimp [flipFun]
  linarith

theorem slopeLeft_eq_slopeRight_flipFun (F : ℝ → ℝ) (r q : ℝ) :
    slopeLeft F r q = slopeRight (flipFun F) (-r) q := by
  unfold slopeLeft slopeRight flipFun
  congr 1
  ring_nf

theorem leftUpper_eq_rightUpper_flipFun (F : ℝ → ℝ) (r : ℝ) :
    leftUpper F r = rightUpper (flipFun F) (-r) := by
  unfold leftUpper rightUpper
  congr 1
  funext q
  rw [slopeLeft_eq_slopeRight_flipFun]

theorem leftLower_eq_rightLower_flipFun (F : ℝ → ℝ) (r : ℝ) :
    leftLower F r = rightLower (flipFun F) (-r) := by
  unfold leftLower rightLower
  congr 1
  funext q
  rw [slopeLeft_eq_slopeRight_flipFun]

theorem slope_comp_sub_eq_slopeLeft (F : ℝ → ℝ) (r q : ℝ) :
    slope F r (r - q) = slopeLeft F r q := by
  rw [slope_fun_def_field]
  unfold slopeLeft
  change (F (r - q) - F r) / (r - q - r) = (F r - F (r - q)) / q
  by_cases hq : q = 0
  · simp [hq]
  · have hsub : r - q - r = -q := by ring
    rw [hsub]
    field_simp [hq]
    ring

theorem slope_comp_add_eq_slopeRight (F : ℝ → ℝ) (r q : ℝ) :
    slope F r (r + q) = slopeRight F r q := by
  rw [slope_fun_def_field]
  unfold slopeRight
  change (F (r + q) - F r) / (r + q - r) = (F (r + q) - F r) / q
  have hsub : r + q - r = q := by ring
  rw [hsub]

theorem tendsto_slopeLeft_of_hasDerivWithinAt_Iio {F : ℝ → ℝ} {r L : ℝ}
    (h : HasDerivWithinAt F L (Iio r) r) :
    Tendsto (fun q : ℝ => slopeLeft F r q) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hr : r ∉ Iio r := by simp
  have hsl : Tendsto (slope F r) (𝓝[<] r) (𝓝 L) := by
    rw [hasDerivWithinAt_iff_tendsto_slope'] at h
    · simpa using h
    · exact hr
  have hsub : Tendsto (fun q : ℝ => r - q) (𝓝[>] (0 : ℝ)) (𝓝[<] r) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun q : ℝ => r - q := by fun_prop
      have h0 : Tendsto (fun q : ℝ => r - q) (𝓝 (0 : ℝ)) (𝓝 (r - 0)) := hcont.tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have hq' : 0 < q := hq
      show r - q < r
      linarith
  have hcomp := hsl.comp hsub
  refine hcomp.congr' (Filter.Eventually.of_forall fun q => ?_)
  exact slope_comp_sub_eq_slopeLeft F r q

theorem leftUpper_eq_leftLower_of_tendsto_slopeLeft {F : ℝ → ℝ} {r L : ℝ}
    (h : Tendsto (fun q : ℝ => slopeLeft F r q) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    leftUpper F r = ENNReal.ofReal L ∧ leftLower F r = ENNReal.ofReal L := by
  have hcomp : Tendsto (fun q : QPos => slopeLeft F r (q.1 : ℝ)) qPosFilter (𝓝 L) := by
    rw [qPosFilter]
    exact h.comp tendsto_comap
  have hof : Tendsto (fun q : QPos => ENNReal.ofReal (slopeLeft F r (q.1 : ℝ)))
      qPosFilter (𝓝 (ENNReal.ofReal L)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcomp
  exact ⟨hof.limsup_eq, hof.liminf_eq⟩

theorem tendsto_slope_gt_of_slopeRight {F : ℝ → ℝ} {r L : ℝ}
    (h : Tendsto (fun q : ℝ => slopeRight F r q) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (slope F r) (𝓝[>] r) (𝓝 L) := by
  have hadd : Tendsto (fun q : ℝ => r + q) (𝓝[>] (0 : ℝ)) (𝓝[>] r) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun q : ℝ => r + q := by fun_prop
      have h0 : Tendsto (fun q : ℝ => r + q) (𝓝 (0 : ℝ)) (𝓝 (r + 0)) := hcont.tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have hq' : 0 < q := hq
      show r < r + q
      linarith
  have h2 : Tendsto (fun q : ℝ => slope F r (r + q)) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
    h.congr' (Filter.Eventually.of_forall fun q => (slope_comp_add_eq_slopeRight F r q).symm)
  have hsub : Tendsto (fun y : ℝ => y - r) (𝓝[>] r) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun y : ℝ => y - r := by fun_prop
      have h0 : Tendsto (fun y : ℝ => y - r) (𝓝 r) (𝓝 (r - r)) := hcont.tendsto r
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : r < y := hy
      show 0 < y - r
      linarith
  have h3 := h2.comp hsub
  refine h3.congr' (Filter.Eventually.of_forall fun y => ?_)
  change slope F r (r + (y - r)) = slope F r y
  congr 1
  ring

theorem tendsto_slope_lt_of_slopeLeft {F : ℝ → ℝ} {r L : ℝ}
    (h : Tendsto (fun q : ℝ => slopeLeft F r q) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    Tendsto (slope F r) (𝓝[<] r) (𝓝 L) := by
  have hsub : Tendsto (fun y : ℝ => r - y) (𝓝[<] r) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun y : ℝ => r - y := by fun_prop
      have h0 : Tendsto (fun y : ℝ => r - y) (𝓝 r) (𝓝 (r - r)) := hcont.tendsto r
      simpa using h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : y < r := hy
      show 0 < r - y
      linarith
  have h2 : Tendsto (fun q : ℝ => slope F r (r - q)) (𝓝[>] (0 : ℝ)) (𝓝 L) :=
    h.congr' (Filter.Eventually.of_forall fun q => (slope_comp_sub_eq_slopeLeft F r q).symm)
  have hcomp := h2.comp hsub
  refine hcomp.congr' (Filter.Eventually.of_forall fun y => ?_)
  change slope F r (r - (r - y)) = slope F r y
  congr 1
  ring

/-- The derivative of a monotone function, expressed through its four Dini derivatives. -/
noncomputable def diniDeriv (F : ℝ → ℝ) (r : ℝ) : ℝ :=
  if rightUpper F r = rightLower F r ∧ leftUpper F r = leftLower F r ∧
      rightUpper F r = leftUpper F r ∧ rightUpper F r < ⊤ then
    (rightUpper F r).toReal
  else 0

theorem deriv_eq_diniDeriv {F : ℝ → ℝ} (hF : Monotone F) (r : ℝ) :
    deriv F r = diniDeriv F r := by
  by_cases h : rightUpper F r = rightLower F r ∧ leftUpper F r = leftLower F r ∧
      rightUpper F r = leftUpper F r ∧ rightUpper F r < ⊤
  · rw [diniDeriv, ite_eq_left h]
    obtain ⟨hRU, hLU, hEq, hfin⟩ := h
    have hright : Tendsto (fun q : ℝ => slopeRight F r q) (𝓝[>] (0 : ℝ))
        (𝓝 (rightUpper F r).toReal) :=
      tendsto_slopeRight_of_rightDini hF hRU hfin
    have hleft : Tendsto (fun q : ℝ => slopeLeft F r q) (𝓝[>] (0 : ℝ))
        (𝓝 (rightUpper F r).toReal) := by
      have hflip : rightUpper (flipFun F) (-r) = rightLower (flipFun F) (-r) := by
        rw [← leftUpper_eq_rightUpper_flipFun, ← leftLower_eq_rightLower_flipFun]
        exact hLU
      have hflipfin : rightUpper (flipFun F) (-r) < ⊤ := by
        rwa [← leftUpper_eq_rightUpper_flipFun, ← hEq]
      have hflipUpper : rightUpper (flipFun F) (-r) = rightUpper F r := by
        rw [← leftUpper_eq_rightUpper_flipFun, ← hEq]
      have ht := tendsto_slopeRight_of_rightDini (monotone_flipFun hF) hflip hflipfin
      rw [hflipUpper] at ht
      refine ht.congr' (Filter.Eventually.of_forall fun q => ?_)
      exact (slopeLeft_eq_slopeRight_flipFun F r q).symm
    have hright' := tendsto_slope_gt_of_slopeRight hright
    have hleft' := tendsto_slope_lt_of_slopeLeft hleft
    have hd : HasDerivAt F (rightUpper F r).toReal r :=
      hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨hleft', hright'⟩
    exact hd.deriv
  · rw [diniDeriv, ite_eq_right h]
    by_cases hd : DifferentiableAt ℝ F r
    · exfalso
      apply h
      have hL : HasDerivAt F (deriv F r) r := hd.hasDerivAt
      have hR : HasDerivWithinAt F (deriv F r) (Ioi r) r :=
        hL.hasDerivWithinAt.mono (by intro x hx; exact hx)
      have hLft : HasDerivWithinAt F (deriv F r) (Iio r) r :=
        hL.hasDerivWithinAt.mono (by intro x hx; exact hx)
      have hRtend := tendsto_slopeRight_of_hasDerivWithinAt_Ioi hR
      have hLtend := tendsto_slopeLeft_of_hasDerivWithinAt_Iio hLft
      have hnonnegR : 0 ≤ deriv F r := hL.nonneg_of_monotone hF
      have hnonnegL : 0 ≤ deriv F r := hL.nonneg_of_monotone hF
      have hRU := (rightUpper_eq_rightLower_of_tendsto_slopeRight hRtend hnonnegR)
      have hLU := (leftUpper_eq_leftLower_of_tendsto_slopeLeft hLtend)
      refine ⟨hRU.1.trans hRU.2.symm, hLU.1.trans hLU.2.symm, ?_, ?_⟩
      · rw [hRU.1, hLU.1]
      · rw [hRU.1]
        exact ENNReal.ofReal_lt_top
    · exact deriv_zero_of_not_differentiableAt hd

theorem measurable_deriv_monotone_param {α : Type*} [MeasurableSpace α] {F : α → ℝ → ℝ}
    (hF : Measurable fun p : α × ℝ => F p.1 p.2) (hmono : ∀ x, Monotone (F x)) (r : ℝ) :
    Measurable fun x => deriv (F x) r := by
  have hRU := measurable_rightUpper hF r
  have hRL := measurable_rightLower hF r
  have hLU := measurable_leftUpper hF r
  have hLL := measurable_leftLower hF r
  have hEq : (fun x => deriv (F x) r) = fun x => diniDeriv (F x) r := by
    funext x
    exact deriv_eq_diniDeriv (hmono x) r
  rw [hEq]
  have hS : MeasurableSet {x : α | rightUpper (F x) r = rightLower (F x) r ∧
      leftUpper (F x) r = leftLower (F x) r ∧ rightUpper (F x) r = leftUpper (F x) r ∧
      rightUpper (F x) r < ⊤} := by
    refine (measurableSet_eq_fun hRU hRL).inter ?_
    refine (measurableSet_eq_fun hLU hLL).inter ?_
    refine (measurableSet_eq_fun hRU hLU).inter ?_
    exact measurableSet_lt hRU measurable_const
  have hpiece : Measurable fun x : α =>
      if rightUpper (F x) r = rightLower (F x) r ∧
          leftUpper (F x) r = leftLower (F x) r ∧
          rightUpper (F x) r = leftUpper (F x) r ∧ rightUpper (F x) r < ⊤ then
        (rightUpper (F x) r).toReal
      else 0 := by
    exact Measurable.ite hS (ENNReal.measurable_toReal.comp hRU) measurable_const
  simpa [diniDeriv] using hpiece

end GrowthFragmentationArea.N13
