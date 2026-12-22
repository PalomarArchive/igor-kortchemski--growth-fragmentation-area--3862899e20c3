/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N17.EntranceMarkov

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales
open PlanarMapsGrowthFragmentations.LampertiPath

namespace GrowthFragmentationArea.N17

/-- A countable evaluation test for a positive lower bound on a time interval. -/
def boundedAwayOnRationals (a b : ℝ≥0) (f : Path) : Prop :=
  ∃ n : ℕ, ∀ q : ℚ≥0, a ≤ (q : ℝ≥0) → (q : ℝ≥0) < b →
    (1 / (n + 1 : ℝ)) ≤ f q

theorem measurableSet_boundedAwayOnRationals (a b : ℝ≥0) :
    MeasurableSet {f | boundedAwayOnRationals a b f} := by
  unfold boundedAwayOnRationals
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro q
  by_cases h : a ≤ (q : ℝ≥0) ∧ (q : ℝ≥0) < b
  · simpa only [h.1, h.2, true_implies] using
      measurableSet_le (measurable_const (a := 1 / (n + 1 : ℝ))) (measurable_pi_apply (q : ℝ≥0))
  · have he : {f : Path | a ≤ (q : ℝ≥0) → (q : ℝ≥0) < b →
        (1 / (n + 1 : ℝ)) ≤ f q} = univ := by
      ext f
      exact iff_true_intro fun ha hb => (h ⟨ha, hb⟩).elim
    rw [he]
    exact MeasurableSet.univ

theorem boundedAwayOnRationals_of_bound {a b : ℝ≥0} {f : Path} {x : ℝ} (hx : 0 < x)
    (h : ∀ s ∈ Ico a b, x ≤ f s) :
    boundedAwayOnRationals a b f := by
  obtain ⟨n, hn⟩ := exists_nat_gt x⁻¹
  refine ⟨n, fun q hqa hqb => le_trans ?_ (h q ⟨hqa, hqb⟩)⟩
  have hn' : x⁻¹ ≤ (n + 1 : ℝ) := hn.le.trans (le_add_of_nonneg_right zero_le_one)
  have he : 1 ≤ x * (n + 1 : ℝ) := by
    simpa [hx.ne'] using mul_le_mul_of_nonneg_left hn' hx.le
  exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using he)

theorem bound_of_boundedAwayOnRationals {a b : ℝ≥0} {f : Path} (hf : IsCadlag f)
    (h : boundedAwayOnRationals a b f) :
    ∃ x : ℝ, 0 < x ∧ ∀ s ∈ Ico a b, x ≤ f s := by
  obtain ⟨n, hn⟩ := h
  let x := 1 / (n + 1 : ℝ)
  refine ⟨x, by positivity, fun s hs => ?_⟩
  by_contra hle
  have hnhds : f ⁻¹' Iio x ∈ 𝓝[>] s :=
    (hf.isRightContinuous s) (Iio_mem_nhds (lt_of_not_ge hle))
  obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset hs.2).mp hnhds
  obtain ⟨q, hq₁, hq₂⟩ := BGW.Probability.exists_nnrat_btwn hv.1
  exact (not_lt_of_ge (hn q (hs.1.trans hq₁.le) (hq₂.trans_le hv.2))) (hsub ⟨hq₁, hq₂⟩)

/-- An alive cell has a positive lower bound on its entire observed history. -/
theorem cellProcess_boundedAway {α x : ℝ} {y : Path} {l : ℝ≥0∞}
    (hy : IsCadlag y) {b : ℝ≥0} (hb : 0 < cellProcess α x y l b) :
    ∃ m : ℝ, 0 < m ∧ ∀ s ≤ b, m ≤ cellProcess α x y l s := by
  have hx : 0 < x := by
    by_contra hn
    simp [cellProcess, hn] at hb
  let a := N5.clockScale α x
  let r := inverseClock (-α) y (a * b)
  obtain ⟨M, hM⟩ := (isBounded_image_of_isCadlag_of_isCompact hy
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := r))).bddBelow
  refine ⟨x * Real.exp M, mul_pos hx (Real.exp_pos _), fun s hs => ?_⟩
  have hsb := (N5.cellProcess_pos_iff hy hx _).mp (N28.cellProcess_pos_of_le hy hs hb)
  have hbb := (N5.cellProcess_pos_iff hy hx _).mp hb
  have hτ : inverseClock (-α) y (a * s) ≤ r :=
    (strictMonoOn_inverseClock hy).monotoneOn
      (N5.inverseClock_lt_lifetime hy hsb) (N5.inverseClock_lt_lifetime hy hbb)
      (mul_le_mul_of_nonneg_left hs zero_le)
  rw [N5.cellProcess_eq_inverse hy hx, ite_eq_left hsb]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hM ⟨_, ⟨zero_le, hτ⟩, rfl⟩)) hx.le

variable {c cp : Characteristics} {ωm ωp α : ℝ}
variable {A : Type} [MeasurableSpace A] {μ : Measure A} {Z : A → Path}

theorem ae_entrance_boundedAway (h : IsStanding c ωm ωp) (hp : cp.IsShiftOf c ωp)
    (hα : α < 0) (hZ : IsEntranceLaw cp α Z μ) {a b : ℝ≥0} (ha : 0 < a) :
    ∀ᵐ z ∂μ, boundedAwayOnRationals a b (Z z) := by
  obtain ⟨P, mP, μp, ηp, lp, hηp⟩ := exists_driver cp
  let _ := mP
  let := hZ.1
  let := hηp.isProbabilityMeasure
  let Y (p : A × P) := concatAt (Z p.1) a
    (cellProcess α (Z p.1 a) (ηp p.2) (lp p.2))
  have hmZ : Measurable Z := measurable_pi_iff.mpr hZ.2.1
  have hmY : Measurable Y := measurable_concatAt (hmZ.comp measurable_fst)
    (measurable_pi_iff.mpr fun _ => N6.measurable_cellProcess_eval
      ((hZ.2.1 a).comp measurable_fst) ((N4.measurable_driverPath hηp).comp measurable_snd)
      (hηp.measurable_lifetime.comp measurable_snd) measurable_const α)
  have hB := measurableSet_boundedAwayOnRationals a b
  apply (ae_map_iff hmZ.aemeasurable hB).mp
  rw [← map_entrance_upper_splice h hp hα hηp hZ ha]
  apply (ae_map_iff hmY.aemeasurable hB).mpr
  filter_upwards [ae_prod_fst (ν := μp) (ae_pos_of_isEntranceLaw h hp hα hZ ha),
    ae_prod_snd (μ := μ) (ae_upper_clock h hp hα hηp)] with p hpos hclock
  have hlive : 0 < cellProcess α (Z p.1 a) (ηp p.2) (lp p.2) b :=
    (N5.cellProcess_pos_iff (hηp.cadlag _) hpos _).mpr (hclock.2 ▸ ENNReal.coe_lt_top)
  obtain ⟨x, hx, hbound⟩ := cellProcess_boundedAway (hηp.cadlag _) hlive
  apply boundedAwayOnRationals_of_bound hx
  intro s hs
  rw [show Y p s = cellProcess α (Z p.1 a) (ηp p.2) (lp p.2) (s - a) by
    simp [Y, concatAt, not_lt.mpr hs.1]]
  exact hbound _ ((tsub_le_self).trans hs.2.le)

/-- A positive evaluation certifies survival if every compact subinterval
away from the entrance also has a positive lower bound. -/
theorem lt_pathLifetime_iff_of_bounds {f : Path} (hf : IsCadlag f)
    {r : ℝ≥0} (hr : 0 < r) (hn : 0 ≤ f r)
    (hb : 0 < f r → ∀ a : ℚ≥0, 0 < a → boundedAwayOnRationals a r f) :
    (r : ℝ≥0∞) < pathLifetime f ↔ 0 < f r := by
  constructor
  · intro h
    apply lt_of_le_of_ne hn
    intro he
    exact h.not_ge (iInf_le_of_le r (iInf_le_of_le ⟨hr, he.symm⟩ le_rfl))
  · intro h
    have hright : f ⁻¹' Ioi 0 ∈ 𝓝[>] r :=
      (hf.isRightContinuous r) (Ioi_mem_nhds h)
    obtain ⟨b, hb', hbsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hright
    refine (ENNReal.coe_lt_coe.mpr hb').trans_le (le_iInf fun s => le_iInf fun hs => ?_)
    apply ENNReal.coe_le_coe.mpr
    by_contra! hsb
    have hpos : 0 < f s := by
      rcases lt_trichotomy s r with hsr | rfl | hrs
      · obtain ⟨a, ha, has⟩ := BGW.Probability.exists_nnrat_btwn hs.1
        obtain ⟨x, hx, hbound⟩ := bound_of_boundedAwayOnRationals hf
          (hb h a (by exact_mod_cast ha))
        exact hx.trans_le (hbound s ⟨has.le, hsr⟩)
      · exact h
      · exact hbsub ⟨hrs, hsb⟩
    exact hpos.ne' hs.2

/-- The measurable certificate used to identify a survival restriction. -/
def survivalCertificate (r : ℝ≥0) (f : Path) : Prop :=
  0 ≤ f r ∧ (0 < f r → ∀ a : ℚ≥0, 0 < a → boundedAwayOnRationals a r f)

theorem measurableSet_survivalCertificate (r : ℝ≥0) :
    MeasurableSet {f | survivalCertificate r f} := by
  have hn : MeasurableSet {f : Path | 0 ≤ f r} :=
    measurableSet_le measurable_const (measurable_pi_apply r)
  have he : MeasurableSet {f : Path | f r ≤ 0} :=
    measurableSet_le (measurable_pi_apply r) measurable_const
  have hB : MeasurableSet {f : Path | ∀ a : ℚ≥0, 0 < a → boundedAwayOnRationals a r f} := by
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    by_cases ha : 0 < a
    · simpa only [ha, true_implies] using measurableSet_boundedAwayOnRationals a r
    · simp [ha]
  convert hn.inter (he.union hB) using 1
  ext f
  simp only [survivalCertificate, mem_ofPred_eq, mem_inter_iff, mem_union, ← not_lt]
  tauto

theorem ae_splice_survivalCertificate
    {cm : Characteristics} (h : IsStanding c ωm ωp) (hp : cp.IsShiftOf c ωp)
    (hα : α < 0) (hZ : IsEntranceLaw cp α Z μ)
    {η : A → Path} {l : A → ℝ≥0∞} (hη : IsDriver cm η l μ)
    {t r : ℝ≥0} (hr : 0 < r) :
    ∀ᵐ z ∂μ, survivalCertificate r
      (concatAt (Z z) t (cellProcess α (Z z t) (η z) (l z))) := by
  have hB : ∀ᵐ z ∂μ, ∀ a : ℚ≥0, 0 < a → boundedAwayOnRationals a t (Z z) := by
    apply ae_all_iff.mpr
    intro a
    by_cases ha : 0 < a
    · exact (ae_entrance_boundedAway h hp hα hZ (b := t) (by exact_mod_cast ha)).mono
        fun z hz _ => hz
    · exact ae_of_all _ fun _ h' => (ha h').elim
  filter_upwards [hZ.2.2.1, hB, ae_pos_of_isEntranceLaw h hp hα hZ hr] with z hcad hz hrz
  let Y := cellProcess α (Z z t) (η z) (l z)
  let e := concatAt (Z z) t Y
  have hn : 0 ≤ e r := by
    by_cases hrt : r < t
    · simpa [e, concatAt, hrt] using hrz.le
    · simpa [e, concatAt, hrt, Y] using cellProcess_nonneg α (Z z t) (η z) (l z) (r - t)
  refine ⟨hn, fun her a ha => ?_⟩
  obtain ⟨x, hx, hX⟩ := bound_of_boundedAwayOnRationals hcad (hz a ha)
  by_cases hrt : r < t
  · apply boundedAwayOnRationals_of_bound hx
    intro s hs
    have hst := hs.2.trans hrt
    simpa [e, concatAt, hst] using hX s ⟨hs.1, hst⟩
  · have hY : 0 < Y (r - t) := by simpa [e, concatAt, hrt] using her
    obtain ⟨v, hv, hV⟩ := cellProcess_boundedAway (hη.cadlag z) hY
    apply boundedAwayOnRationals_of_bound (lt_min hx hv)
    intro s hs
    by_cases hst : s < t
    · simpa [e, concatAt, hst] using (min_le_left x v).trans (hX s ⟨hs.1, hst⟩)
    · simpa [e, concatAt, hst, Y] using
        (min_le_right x v).trans (hV (s - t) (tsub_le_tsub_right hs.2.le t))

end GrowthFragmentationArea.N17
