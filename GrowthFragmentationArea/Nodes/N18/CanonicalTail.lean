/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N18.LowerArea
public import GrowthFragmentationArea.Nodes.N18.TailLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales

namespace GrowthFragmentationArea.N18

private noncomputable def times (n : ℕ) : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹

private theorem times_pos (n : ℕ) : 0 < times n := by unfold times; positivity

private theorem times_antitone : Antitone times := by
  intro i j hij
  exact inv_anti₀ (by positivity : (0 : ℝ≥0) < ((i + 1 : ℕ) : ℝ≥0))
    (by exact_mod_cast Nat.succ_le_succ hij)

private theorem times_cofinal (s : ℝ≥0∞) (hs : 0 < s) : ∃ n, (times n : ℝ≥0∞) < s := by
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hs.ne'
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨k, ?_⟩
  simpa [times, ENNReal.coe_inv, show ((k + 1 : ℕ) : ℝ≥0) ≠ 0 by positivity] using hn

private theorem times_tendsto_zero : Tendsto times atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall times_pos⟩
  exact (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp (tendsto_add_atTop_nat 1)

private def survival (t : ℝ≥0) : Set CellSys := {X | (t : ℝ≥0∞) < pathLifetime (X []).1}

private theorem survival_antitone : Antitone survival :=
  fun _ _ ht _ hX => (ENNReal.coe_le_coe.mpr ht).trans_lt hX

private theorem ae_survival_iUnion {N : Measure CellSys}
    (hN₀ : N {X | pathLifetime (X []).1 = 0} = 0) :
    ∀ᵐ X ∂N, X ∈ ⋃ n, survival (times n) := by
  have he : (⋃ n, survival (times n)) = {X | pathLifetime (X []).1 ≠ 0} := by
    ext X
    simp only [mem_iUnion, survival, mem_ofPred_eq]
    exact ⟨fun ⟨_, hn⟩ => (zero_le.trans_lt hn).ne', fun hx => times_cofinal _ (pos_of_ne_zero hx)⟩
  rw [he]
  simpa [ae_iff] using hN₀

variable {c cm cp : Characteristics} {q p α : ℝ} {N : Measure CellSys}
  {A B D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
  {ν : Measure A} {ρ : Measure B} {μ : Measure D}
  {Z : A → Path} {η : B → Path} {l : B → ℝ≥0∞}
  {ξ : D → Ulam → Path} {ζ : D → Ulam → ℝ≥0∞}

private theorem ae_entrance_eq_zero (h : IsStanding c q p) (hp : cp.IsShiftOf c p)
    (hZ : IsEntranceLaw cp α Z ν) :
    ∀ᵐ z ∂ν, Z z 0 = 0 := by
  obtain ⟨Ω, mΩ, μ₀, y, l₀, hy⟩ := exists_driver cp
  let _ := mΩ
  let _ := hZ.1
  let _ := hy.isProbabilityMeasure
  let f (z : ℝ) := min |z| 1
  have hf : Continuous f := continuous_abs.min continuous_const
  have hfpos (z : ℝ) : 0 ≤ f z := le_min (abs_nonneg _) zero_le_one
  have hfabs (z : ℝ) : |f z| ≤ 1 := (abs_of_nonneg (hfpos z)).symm ▸ min_le_right _ _
  let g (v : Fin 1 → ℝ) := f (v 0)
  have hg : Continuous g := hf.comp (continuous_apply 0)
  have hlim := hZ.2.2.2 Ω μ₀ y l₀ hy 1 (fun _ => 0) g hg ⟨1, fun _ => hfabs _⟩
  have hl := DriverLLN.ae_lifetime_eq_top cp y l₀ μ₀ hy (N13.killing_eq_zero_of_shift h.kappa_upper hp)
  have he : (fun x : ℝ => ∫ w, g (fun _ => cellProcess α x (y w) (l₀ w) 0) ∂μ₀)
      =ᶠ[𝓝[>] (0 : ℝ)] f := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
    calc
      _ = ∫ _, f x ∂μ₀ := by
        apply integral_congr_ae
        filter_upwards [hl] with w hw
        change f (cellProcess α x (y w) (l₀ w) 0) = f x
        rw [hw, N17.cellProcess_zero_top (hy.cadlag w) (hy.zero w) hx]
      _ = _ := by simp
  have hlim' := hlim.congr' he
  have h0 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    simpa [f] using (hf.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hint : (∫ z, f (Z z 0) ∂ν) = 0 := tendsto_nhds_unique hlim' h0
  have hi : Integrable (fun z => f (Z z 0)) ν :=
    (integrable_const (1 : ℝ)).mono'
      (hf.measurable.comp (hZ.2.1 0)).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hfabs (Z z 0))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun z => hfpos (Z z 0)) hi).mp hint] with z hz
  change min |Z z 0| 1 = 0 at hz
  by_contra hn
  have hh : 0 < min |Z z 0| 1 := lt_min (abs_pos.mpr hn) zero_lt_one
  exact hh.ne' hz

private theorem canonical_area_eq_sum (h : IsStanding c q p) (hm : cm.IsShiftOf c q)
    (hp : cp.IsShiftOf c p) (hα : α < 0) (hN : IsCanonicalMeasure c cm cp α q p N)
    (hZ : IsEntranceLaw cp α Z ν) (hη : IsDriver cm η l ρ)
    (hξ : IsCellDriving c ξ ζ μ) :
    ∀ᵐ X ∂N, sysAreaE q X = ∑' j, daughterArea q j X := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_survival_iUnion hN.2.1),
    ae_restrict_iUnion_iff]
  intro n
  let t := times n
  let E := {X : CellSys | sysAreaE q X ≠ ∑' j, daughterArea q j X}
  have hE : MeasurableSet E := (measurableSet_eq_fun
    (measurable_sysAreaE q) (Measurable.tsum (measurable_daughterArea q))).compl
  rw [ae_iff]
  change N.restrict (survival t) E = 0
  rw [Measure.restrict_apply hE]
  change N (E ∩ {X | (t : ℝ≥0∞) < pathLifetime (X []).1}) = 0
  rw [canonical_restrict_apply_prod h hm hp hα hN hZ hη hξ (times_pos n) hE]
  apply lintegral_eq_zero_of_ae_eq_zero
  have hpast := N28.entranceJumpSummable_of_realization N28.entranceRealizationSummable_proof
    c cp p α h.isAdmissible hα h.spineNonLattice hp A ν Z hZ t q h.pos h.kappa_lower.le
  filter_upwards [hZ.2.2.1, N17.ae_pos_of_isEntranceLaw h hp hα hZ (times_pos n), hpast] with z hz hx hpre
  apply mul_eq_zero.mpr
  right
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [N17.ae_isCadlag_cellProcess_cm_all (α := α) h hm hη,
    N6.ae_eve_jumpPowers_ne_top (α := α) h hm hη] with w hw hfin
  let g := cellProcess α (Z z t) (η w) (l w)
  let e := concatAt (Z z) t g
  have hg : IsCadlag g := by dsimp [g]; rw [hw.1]; exact hw.2 _ hx
  have he : IsCadlag e := N17.isCadlag_concatAt hz hg t
  have hefin : jumpPowerSum e q ⊤ ≠ ⊤ := jumpPowerSum_concatAt_ne_top hz hg hpre
    (jumpPowerSum_cellProcess_ne_top_of_unit hx (hη.cadlag w) hfin.1)
  exact ae_iff.mp (ae_sysWithEve_area_eq_sum (α := α) h hξ he hefin)

theorem canonical_tail (h31 : Lemma3_1) (h : IsStanding c q p) (hm : cm.IsShiftOf c q)
    (hp : cp.IsShiftOf c p) (hα : α < 0) (hN : IsCanonicalMeasure c cm cp α q p N)
    (hZ : IsEntranceLaw cp α Z ν) (hη : IsDriver cm η l ρ) (hξ : IsCellDriving c ξ ζ μ)
    {C : ℝ} (hC : IsTailConstant α q p μ ξ ζ C) {r : ℝ} (hr : 0 < r) :
    N {X | ENNReal.ofReal r < sysAreaE q X} =
      ENNReal.ofReal (C * (p / (p - q)) * r ^ (-((p - q) / q))) := by
  let _ := hZ.1
  let _ := hη.isProbabilityMeasure
  let _ := (hξ.isDriver []).isProbabilityMeasure
  let τ := lowerTail ρ μ α q η l ξ ζ
  let E (n : ℕ) := {X | ENNReal.ofReal r < areaAfter q (times n) X} ∩ survival (times n)
  obtain ⟨hfin, htail⟩ := lowerArea_tail_and_finite (α := α) h31 h hm hη hξ hC
  have hE (n : ℕ) : N (E n) =
      ∫⁻ z, ENNReal.ofReal (Z z (times n) ^ (-(p - q))) *
        τ (r / Z z (times n) ^ q) ∂ν :=
    canonical_post_tail h hm hp hα hN hZ hη hξ hfin (times_pos n) hr
  have hEm : Monotone E := by
    intro i j hij X hX
    exact ⟨hX.1.trans_le (areaAfter_antitone q X (times_antitone hij)),
      survival_antitone (times_antitone hij) hX.2⟩
  have hU : (⋃ n, E n) =ᵐ[N] {X | ENNReal.ofReal r < sysAreaE q X} := by
    filter_upwards [canonical_area_eq_sum h hm hp hα hN hZ hη hξ, ae_survival_iUnion hN.2.1]
      with X hX hS
    apply propext
    simp only [mem_iUnion, mem_ofPred_eq, E, mem_inter_iff]
    rw [hX, ← iSup_areaAfter q X times times_cofinal times_antitone, lt_iSup_iff]
    constructor
    · rintro ⟨n, hn, _⟩
      exact ⟨n, hn⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hS
      exact ⟨max i j, hi.trans_le (areaAfter_antitone q X (times_antitone (le_max_left _ _))),
        survival_antitone (times_antitone (le_max_right _ _)) hj⟩
  have hpos : ∀ᵐ z ∂ν, ∀ n, 0 < Z z (times n) := ae_all_iff.mpr fun n =>
    N17.ae_pos_of_isEntranceLaw h hp hα hZ (times_pos n)
  have hzero : ∀ᵐ z ∂ν, Tendsto (fun n => Z z (times n)) atTop (𝓝 0) := by
    filter_upwards [ae_entrance_eq_zero h hp hZ, hZ.2.2.1] with z hz hc
    exact hz ▸ (hc.isRightContinuous 0).tendsto.comp times_tendsto_zero
  have h1 := tendsto_measure_iUnion_atTop (μ := N) hEm
  have h2 := tendsto_weighted_entrance_tail (μ := ν) (x := fun n z => Z z (times n))
    (fun n => hZ.2.1 (times n)) hpos hzero
    (measurable_lowerTail (ρ := ρ) (μ := μ) (α := α) (q := q) (η := η) (l := l) (ξ := ξ) (ζ := ζ))
    (fun _ => (measure_mono (subset_univ _)).trans_eq measure_univ) h.pos (sub_pos.mpr h.lt) hr htail
  rw [← measure_congr hU]
  exact tendsto_nhds_unique h1 (h2.congr' (Eventually.of_forall fun n => (hE n).symm))

end GrowthFragmentationArea.N18
