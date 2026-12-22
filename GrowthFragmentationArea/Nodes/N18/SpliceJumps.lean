/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N18.Scaling
public import GrowthFragmentationArea.Nodes.N6.FiniteWeights
public import GrowthFragmentationMartingales.Proofs.S42.EntranceSummability

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales

namespace GrowthFragmentationArea.N18

theorem negJump_concatAt_before {f g : Path} (hf : IsCadlag f) {s t : ℝ≥0} (hs : s < t) :
    negJump (concatAt f t g) s = negJump f s := by
  by_cases hs0 : s = 0
  · rw [hs0, GrowthFragmentationMartingales.N6.negJump_zero,
      GrowthFragmentationMartingales.N6.negJump_zero]
  let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_of_ne_zero hs0⟩
  have he : Function.leftLim (concatAt f t g) s = Function.leftLim f s := by
    apply leftLim_eq_of_tendsto
    refine (hf.tendsto_nhdsLT_leftLim s).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Iio s)] with u hu
    exact (ite_eq_left ((show u < s from hu).trans hs)).symm
  simp only [negJump, concatAt, hs, ite_true, he]

theorem negJump_concatAt_after {f g : Path} (hg : IsCadlag g) {s t : ℝ≥0} (hs : t < s) :
    negJump (concatAt f t g) s = negJump g (s - t) := by
  let _ : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, hs⟩
  have hd : Tendsto (fun u : ℝ≥0 => u - t) (𝓝[<] s) (𝓝[<] (s - t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Iio s), nhdsWithin_le_nhds (lt_mem_nhds hs)] with u hu hut
    exact (tsub_lt_tsub_iff_right (show t ≤ u from hut.le)).mpr hu
  have he : Function.leftLim (concatAt f t g) s = Function.leftLim g (s - t) := by
    apply leftLim_eq_of_tendsto
    refine ((hg.tendsto_nhdsLT_leftLim _).comp hd).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds hs)] with u hu
    exact (ite_eq_right (not_lt_of_ge (show t ≤ u from hu.le))).symm
  simp only [negJump, concatAt, not_lt_of_ge hs.le, ite_false, he]

theorem jumpPowerSum_concatAt_ne_top {f g : Path} (hf : IsCadlag f) (hg : IsCadlag g)
    {t : ℝ≥0} {q : ℝ} (hpre : jumpPowerSum f q t ≠ ⊤)
    (hpost : jumpPowerSum g q ⊤ ≠ ⊤) :
    jumpPowerSum (concatAt f t g) q ⊤ ≠ ⊤ := by
  classical
  let W (e : Path) (v : ℝ≥0∞) (s : ℝ≥0) :=
    if 0 < s ∧ (s : ℝ≥0∞) ≤ v ∧ 0 < negJump e s then ENNReal.ofReal (negJump e s ^ q) else 0
  let H := ENNReal.ofReal (negJump (concatAt f t g) t ^ q)
  have ha (s : ℝ≥0) : W (concatAt f t g) ⊤ s ≤
      W f t s + (if t < s then W g ⊤ (s - t) else 0) + (if s = t then H else 0) := by
    rcases lt_trichotomy s t with hst | rfl | hts
    · simp [W, negJump_concatAt_before hf hst, hst.le, not_lt_of_ge hst.le, hst.ne]
    · have hle : W (concatAt f s g) ⊤ s ≤ H := by unfold W H; split_ifs <;> simp
      simpa only [lt_irrefl, ite_false, ite_true, add_zero] using hle.trans (le_add_left le_rfl :
        H ≤ W f s s + H)
    · have hsp : 0 < s := zero_le.trans_lt hts
      have hsub : 0 < s - t := tsub_pos_of_lt hts
      simp [W, negJump_concatAt_after hg hts, hts, hts.ne.symm, hsp, hsub, hts.not_ge]
  have hs : (∑' s : ℝ≥0, (if t < s then W g ⊤ (s - t) else 0)) ≤ jumpPowerSum g q ⊤ := by
    change (∑' s : ℝ≥0, (Ioi t).indicator (fun u => W g ⊤ (u - t)) s) ≤ _
    rw [← tsum_subtype (Ioi t) (fun s => W g ⊤ (s - t))]
    exact ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun s : Ioi t => s.1 - t) (fun i j he => Subtype.ext (by
        have hi : t + (i.1 - t) = i.1 := add_tsub_cancel_of_le i.2.le
        have hj : t + (j.1 - t) = j.1 := add_tsub_cancel_of_le j.2.le
        change i.1 - t = j.1 - t at he
        rw [← hi, ← hj, he])) (W g ⊤)
  have hH : H ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hpre, hpost⟩, hH⟩) ?_
  calc
    _ ≤ ∑' s : ℝ≥0, (W f t s + (if t < s then W g ⊤ (s - t) else 0) +
      (if s = t then H else 0)) := ENNReal.tsum_le_tsum ha
    _ ≤ jumpPowerSum f q t + jumpPowerSum g q ⊤ + H := by
      rw [ENNReal.tsum_add, ENNReal.tsum_add, tsum_ite_eq]
      exact add_le_add_left (add_le_add_right hs _) _

theorem jumpPowerSum_cellProcess_ne_top_of_unit {α x q : ℝ} (hx : 0 < x)
    {y : Path} (hy : IsCadlag y) {l : ℝ≥0∞}
    (h : jumpPowerSum (cellProcess α 1 y l) q ⊤ ≠ ⊤) :
    jumpPowerSum (cellProcess α x y l) q ⊤ ≠ ⊤ := by
  rw [N5.jumpPowerSum_top_eq_driver hy hx]
  rw [N5.jumpPowerSum_top_eq_driver hy one_pos] at h
  simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h

theorem ae_splice_jumpPowerSum_ne_top {c cm cp : Characteristics} {q p α : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Z η : Ω → Path} {l : Ω → ℝ≥0∞}
    (h : IsStanding c q p) (hm : cm.IsShiftOf c q) (hp : cp.IsShiftOf c p)
    (hα : α < 0) (hZ : IsEntranceLaw cp α Z μ) (hη : IsDriver cm η l μ)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ w ∂μ, jumpPowerSum (concatAt (Z w) t (cellProcess α (Z w t) (η w) (l w))) q ⊤ ≠ ⊤ := by
  have hpast := N28.entranceJumpSummable_of_realization N28.entranceRealizationSummable_proof
    c cp p α h.isAdmissible hα h.spineNonLattice hp Ω μ Z hZ t q h.pos h.kappa_lower.le
  filter_upwards [hpast, hZ.2.2.1, N17.ae_pos_of_isEntranceLaw h hp hα hZ ht,
    N17.ae_isCadlag_cellProcess_cm_all (α := α) h hm hη,
    N6.ae_eve_jumpPowers_ne_top (α := α) h hm hη] with w hpre hcad hpos hc hlower
  have hc' : IsCadlag (cellProcess α (Z w t) (η w) (l w)) := hc.1.symm ▸ hc.2 _ hpos
  exact jumpPowerSum_concatAt_ne_top hcad hc' hpre
    (jumpPowerSum_cellProcess_ne_top_of_unit hpos (hη.cadlag w) hlower.1)

end GrowthFragmentationArea.N18
