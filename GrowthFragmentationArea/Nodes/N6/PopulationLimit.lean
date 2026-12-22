/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N6.LowerPopulation
public import GrowthFragmentationArea.Nodes.N6.WeightedLimit
public import GrowthFragmentationArea.Nodes.N6.FiniteWeights
public import GrowthFragmentationArea.Nodes.N6.Reindex

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationArea.N6

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 (DrivingArray drivingArray measurable_drivingArray)
open GrowthFragmentationMartingales.N20 (birthWeight)
open GrowthFragmentationMartingales.N28

noncomputable def populationMass (q : ℝ) (M : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ s, birthWeight q s ∂M

theorem measurable_populationMass (q : ℝ) : Measurable (populationMass q) :=
  Measure.measurable_lintegral (N20.measurable_birthWeight q)

theorem populationMass_pop (α x q : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (t : ℝ≥0) :
    populationMass q (pop α x y l t) = popSum α x y l q t := by
  classical
  unfold populationMass pop popSum enrichedPop
  rw [lintegral_map (N20.measurable_birthWeight q) measurable_fst, lintegral_sum_measure]
  apply tsum_congr fun u => ?_
  by_cases hu : 0 < cellAt α x y l u t
  · rw [ite_eq_left hu, ite_eq_left hu, lintegral_dirac]
    simp [birthWeight, hu]
  · simp [hu]

private theorem popSum_homogeneous_scale {z : ℝ} (hz : 0 ≤ z)
    (y : Ulam → Path) (l : Ulam → ℝ≥0∞) {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    popSum 0 z y l q t = ENNReal.ofReal (z ^ q) * popSum 0 1 y l q t := by
  rcases hz.eq_or_lt with he | hp
  · rw [N26.popSum_eq_zero_of_nonpos he.ge]
    simp [← he, Real.zero_rpow hq.ne']
  unfold popSum
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr fun u => ?_
  have hcell := cellAt_scale 0 hp 1 y l u t
  rw [mul_one, Real.rpow_zero, Real.toNNReal_one, one_mul] at hcell
  rw [hcell, birthWeight_mul_mass hz, ite_eq_left hp]

/-- At fixed Eve path the limiting population mass is the weighted sum of the
intrinsic areas of the families born at its jumps. -/
theorem ae_eveSide_liminf {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {q p : ℝ}
    (h : IsStanding c q p) (hξ : IsCellDriving c ξ ζ μ) (e : DLoc)
    (he : Tendsto e.1 atTop (𝓝 0)) (hW : (∑' j, ENNReal.ofReal (eveDaughterSize e.1 j ^ q)) ≠ ⊤)
    (hpop : ∀ᵐ w ∂μ, Tendsto (popSum 0 1 (ξ w) (ζ w) q) atTop
      (𝓝 (genLimit 0 1 (ξ w) (ζ w) q))) :
    ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => μ),
      (liminf (fun n : ℕ => populationMass q (eveSidePopulation e.1
        (fun j z d => pop 0 z (ξ (w j)) (ζ (w j)) d) n)) atTop).toReal =
      weightedSum q (eveDaughterSize e.1) (fun j => area 0 1 q (ξ (w j)) (ζ (w j))) := by
  classical
  let := (hξ.isDriver []).isProbabilityMeasure
  let Q : Measure (ℕ → Ω) := Measure.infinitePi fun _ => μ
  let W (j : ℕ) := ENNReal.ofReal (eveDaughterSize e.1 j ^ q)
  let B (j : ℕ) := eveJumpTime e.1 j
  let F (j n : ℕ) (w : ℕ → Ω) :=
    if B j ≠ ⊤ ∧ (n : ℝ≥0∞) < B j then 0
    else popSum 0 1 (ξ (w j)) (ζ (w j)) q ((n : ℝ≥0) - (B j).toNNReal)
  let G (j : ℕ) (w : ℕ → Ω) := genLimit 0 1 (ξ (w j)) (ζ (w j)) q
  have hb (j : ℕ) : B j = ⊤ → eveDaughterSize e.1 j = 0 := by
    intro ht
    exact eveDaughterSize_of_not_rank (fun h => (eveJumpTime_ne_top_iff.mpr h) ht)
  have hz (j : ℕ) : 0 ≤ eveDaughterSize e.1 j := by
    by_cases hj : B j = ⊤
    · simp [hb j hj]
    · obtain ⟨s, hs⟩ := eveJumpTime_ne_top_iff.mp hj
      rw [eveDaughterSize_of_rank hs]
      exact ((discountedJump_pos_iff _ _).mp hs.1).le
  have hB (j : ℕ) : ∀ᶠ n : ℕ in atTop, ¬ (B j ≠ ⊤ ∧ (n : ℝ≥0∞) < B j) := by
    by_cases hj : B j = ⊤
    · simp [hj]
    · obtain ⟨n, hn⟩ := exists_nat_ge (B j).toNNReal
      filter_upwards [eventually_ge_atTop n] with k hk
      refine fun hh => hh.2.not_ge ?_
      rw [← ENNReal.coe_toNNReal hj, ← ENNReal.coe_natCast]
      exact ENNReal.coe_le_coe.mpr (hn.trans (by exact_mod_cast hk))
  have hdelay (j : ℕ) : Tendsto (fun n : ℕ => (n : ℝ≥0) - (B j).toNNReal) atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (a + (B j).toNNReal)
    filter_upwards [eventually_ge_atTop n] with k hk
    exact le_tsub_of_add_le_right (hn.trans (by exact_mod_cast hk))
  have hQ (j : ℕ) : Q.map (fun w => w j) = μ := Measure.infinitePi_map_eval _ _
  have hpop' (j : ℕ) : ∀ᵐ w ∂Q, Tendsto (popSum 0 1 (ξ (w j)) (ζ (w j)) q) atTop (𝓝 (G j w)) := by
    have hp : ∀ᵐ w ∂Q.map (fun d => d j), Tendsto (popSum 0 1 (ξ w) (ζ w) q) atTop
        (𝓝 (genLimit 0 1 (ξ w) (ζ w) q)) := by rwa [hQ]
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable hp
  have hconv : ∀ᵐ w ∂Q, ∀ j, Tendsto (fun n => F j n w) atTop (𝓝 (G j w)) := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [hpop' j] with w hw
    exact (hw.comp (hdelay j)).congr' ((hB j).mono fun n hn => by simp [F, hn])
  have hm (j : ℕ) : Measurable (fun w => genLimit 0 1 (ξ w) (ζ w) q) := measurable_genLimit_one hξ
  have hf (j n : ℕ) : Measurable (F j n) := by
    unfold F
    split_ifs
    · exact measurable_const
    · exact (N26.measurable_popSum hξ 0 1 q _).comp (measurable_pi_apply j)
  have hlam := ae_liminf_weighted_sum (μ := Q) hW hf
      (fun j => (hm j).comp (measurable_pi_apply j)) hconv
      (fun j n => by
        unfold F
        split_ifs
        · simp
        · rw [← lintegral_map (N26.measurable_popSum hξ 0 1 q _) (measurable_pi_apply j), hQ,
            N26.lintegral_popSum_lower_eq hξ h.isAdmissible h.isLowerRoot one_pos le_rfl]
          simp)
      (fun j => by
        change (∫⁻ w, genLimit 0 1 (ξ (w j)) (ζ (w j)) q ∂Q) = 1
        rw [← lintegral_map (hm j) (measurable_pi_apply j), hQ, h.lintegral_genLimit hξ])
  have hfin (j : ℕ) : ∀ᵐ w ∂Q, G j w ≠ ⊤ := by
    have hp : ∀ᵐ w ∂Q.map (fun d => d j), genLimit 0 1 (ξ w) (ζ w) q ≠ ⊤ := by
      rw [hQ]
      exact (h.ae_genLimit_lt_top hξ).mono fun _ hw => hw.ne
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable hp
  filter_upwards [hlam, ae_all_iff.mpr hfin] with w hw hwfin
  have hmass (n : ℕ) : populationMass q (eveSidePopulation e.1
      (fun j z d => pop 0 z (ξ (w j)) (ζ (w j)) d) n) =
      birthWeight q (e.1 n) + ∑' j, W j * F j n w := by
    unfold eveSidePopulation populationMass
    rw [lintegral_add_measure, lintegral_sum_measure]
    congr 1
    · unfold liveAtom
      split_ifs with hh
      · rw [lintegral_dirac]
      · simp [birthWeight, hh]
    · apply tsum_congr fun j => ?_
      by_cases hj : B j ≤ (n : ℝ≥0∞)
      · have hj' : B j ≤ ((n : ℝ≥0) : ℝ≥0∞) := by simpa using hj
        have hn : ¬ (B j ≠ ⊤ ∧ (n : ℝ≥0∞) < B j) := fun hx => hx.2.not_ge hj
        rw [ite_eq_left hj', ← populationMass, populationMass_pop,
          popSum_homogeneous_scale (hz j) _ _ h.pos]
        simp [F, W, B, hn]
      · have hj' : ¬ B j ≤ ((n : ℝ≥0) : ℝ≥0∞) := by simpa using hj
        rw [ite_eq_right hj', lintegral_zero_measure]
        by_cases ht : B j = ⊤
        · simp [W, hb j ht, Real.zero_rpow h.pos.ne']
        · simp [F, B, ht, lt_of_not_ge hj]
  have hzero : Tendsto (fun n : ℕ => birthWeight q (e.1 n)) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => ENNReal.ofReal ((max 0 x) ^ q)) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.max continuousAt_id).rpow_const (Or.inr h.pos.le))
    have ht := hc.tendsto.comp (he.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0)))
    simp only [Function.comp_def, max_self, Real.zero_rpow h.pos.ne', ENNReal.ofReal_zero] at ht
    refine ht.congr fun n => ?_
    by_cases hn : 0 < e.1 n
    · simp [birthWeight, hn, max_eq_right hn.le]
    · simp [birthWeight, hn, max_eq_left (le_of_not_gt hn), Real.zero_rpow h.pos.ne']
  simp_rw [hmass]
  change (liminf ((fun n : ℕ => birthWeight q (e.1 n)) + (fun n => ∑' j, W j * F j n w))
    atTop).toReal = _
  rw [ENNReal.liminf_add_of_left_tendsto_zero hzero, hw]
  unfold weightedSum
  congr 1
  apply tsum_congr fun j => ?_
  rw [show ENNReal.ofReal (area 0 1 q (ξ (w j)) (ζ (w j))) = G j w from ENNReal.ofReal_toReal (hwfin j)]
  rfl

end GrowthFragmentationArea.N6
