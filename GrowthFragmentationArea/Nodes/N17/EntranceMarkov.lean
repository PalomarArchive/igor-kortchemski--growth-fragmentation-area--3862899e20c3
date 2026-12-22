/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N17.EveMarginal
public import GrowthFragmentationMartingales.Proofs.T33.BirthClock
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales
open PlanarMapsGrowthFragmentations (lifetime)
open BGW.StableTrees (lebNN sigmaFinite_lebNN)
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.CellMeasurable (measurable_clock measurable_inverseClock)
open PlanarMapsGrowthFragmentations.LampertiPath
open PlanarMapsGrowthFragmentations.Xi (jumpTimes signedJump)

namespace GrowthFragmentationArea.N17

variable {c cp : Characteristics} {ωm ωp α : ℝ}
variable {D : Type} [MeasurableSpace D] {ρ : Measure D} {y : D → Path} {l : D → ℝ≥0∞}

/-- The upper-shift cell has no killing or finite Lamperti lifetime. -/
theorem ae_upper_clock (h : IsStanding c ωm ωp) (hs : cp.IsShiftOf c ωp)
    (hα : α < 0) (hy : IsDriver cp y l ρ) :
    ∀ᵐ w ∂ρ, l w = ⊤ ∧ lampertiTotal α (y w) (l w) = ⊤ := by
  filter_upwards [GrowthFragmentationMartingales.N17.shifted_driver_tendsto_atTop
    h.isAdmissible hs hy] with w hw
  refine ⟨hw.1, ?_⟩
  rw [hw.1]
  simpa only [neg_neg] using GrowthFragmentationMartingales.N17.lampertiTotal_eq_top_of_tendsto
    (y := y w) (neg_nonneg.mpr hα.le) hw.2

private theorem continuousAt_of_leftLim {f : Path} (hf : IsCadlag f) (s : ℝ≥0)
    (he : Function.leftLim f s = f s) : ContinuousAt f s := by
  rw [ContinuousAt, ← nhdsLT_sup_nhdsGE s, tendsto_sup]
  constructor
  · rw [← he]
    exact hf.tendsto_nhdsLT_leftLim s
  · rw [← nhdsGT_sup_nhdsWithin_singleton s, tendsto_sup]
    refine ⟨hf.isRightContinuous s, ?_⟩
    rw [nhdsWithin_singleton]
    exact tendsto_pure_nhds f s

-- Expanding the compensation integral and its measurable tests uses a larger budget.
set_option maxHeartbeats 600000 in
private theorem ae_no_jump_at_inverseClock (hy : IsDriver cp y l ρ)
    {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    ∀ᵐ w ∂ρ, ((N5.clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lifetime (-α) (y w) →
      inverseClock (-α) (y w) (N5.clockScale α x * t) ∉ jumpTimes (y w) := by
  let := hy.isProbabilityMeasure
  let : SigmaFinite lebNN := sigmaFinite_lebNN
  obtain ⟨B, hB, heB⟩ := N13.exists_measurable_eventTime_history α x
  let Q (p : (ℝ≥0 × Path) × ℝ) : ℝ≥0∞ := if B p.1 = t then 1 else 0
  have hQ : Measurable Q := measurable_const.ite
    (measurableSet_eq_fun (hB.comp measurable_fst) measurable_const) measurable_const
  have hB' (w : D) (s : ℝ≥0) : B (s, N4.preJumpPath (y w) s) =
      N5.eventTime α x (y w) s := heB (N4.driverPath hy w) s
  have h := N4.compensation_preJumpPath hy hQ
  change (∫⁻ w, ∑' s : jumpTimes (y w),
      (if B (s.1, N4.preJumpPath (y w) s.1) = t then (1 : ℝ≥0∞) else 0) ∂ρ) =
    ∫⁻ s in Ioi (0 : ℝ≥0), ∫⁻ w, ∫⁻ _ : ℝ,
      (if B (s, N4.preJumpPath (y w) s) = t then (1 : ℝ≥0∞) else 0) ∂cp.levy ∂ρ ∂lebNN at h
  simp_rw [hB', lintegral_const] at h
  have hm : Measurable (fun p : D × ℝ≥0 => N5.eventTime α x (y p.1) p.2) :=
    (measurable_clock hy.cadlag hy.measurable (-α)).ennreal_toNNReal.div_const _
  have htest : Measurable (fun p : ℝ≥0 × D =>
      (if N5.eventTime α x (y p.2) p.1 = t then (1 : ℝ≥0∞) else 0) * cp.levy univ) :=
    (measurable_const.ite (measurableSet_eq_fun (hm.comp measurable_swap) measurable_const)
      measurable_const).mul_const _
  rw [lintegral_lintegral_swap htest.aemeasurable] at h
  have hzero (w : D) : (∫⁻ s in Ioi (0 : ℝ≥0),
      (if N5.eventTime α x (y w) s = t then (1 : ℝ≥0∞) else 0) * cp.levy univ ∂lebNN) = 0 := by
    apply (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    let A : Set ℝ≥0 := {s | N5.eventTime α x (y w) s = t}
    have hA : A.Subsingleton := fun _ ha _ hb =>
      (N5.eventTime_strictMono (hy.cadlag w) hx).injective (ha.trans hb.symm)
    have hnull : (lebNN.restrict (Ioi (0 : ℝ≥0))) A = 0 := by
      by_cases hne : A.Nonempty
      · obtain ⟨s, hs⟩ := hne
        exact measure_mono_null (fun r hr => show r ∈ {s} from hA hr hs)
          (by
            have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
              MeasurableEmbedding.subtype_coe measurableSet_Ici
            rw [Measure.restrict_apply (measurableSet_singleton s)]
            apply measure_mono_null inter_subset_left
            rw [lebNN, BGW.Probability.lebNN, he.comap_apply]
            simp)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with s hs
    change N5.eventTime α x (y w) s ≠ t at hs
    rw [ite_eq_right hs, zero_mul]
  simp_rw [hzero, lintegral_zero] at h
  let u := N5.clockScale α x * t
  let q (w : D) := inverseClock (-α) (y w) u
  have hq : Measurable q :=
    (measurable_inverseClock (fun z : DLoc => z.2) DLoc.measurable_eval _).comp
      ((N4.measurable_driverPath hy).prodMk measurable_const)
  have hleft : Measurable (fun w => Function.leftLim (y w) (q w)) :=
    (BGW.StableTrees.measurable_leftLim_of_cadlag DLoc.measurable_eval₂ fun z => z.2).comp
      ((N4.measurable_driverPath hy).prodMk hq)
  have hv : Measurable (fun w => y w (q w)) :=
    DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hy).prodMk hq)
  let A := {w : D | q w ∈ jumpTimes (y w) ∧ N5.eventTime α x (y w) (q w) = t}
  have hA : MeasurableSet A := by
    change MeasurableSet {w : D | (0 < q w ∧ y w (q w) - Function.leftLim (y w) (q w) ≠ 0) ∧
      N5.eventTime α x (y w) (q w) = t}
    let O (p : D × ℝ≥0) := N5.eventTime α x (y p.1) p.2
    have hp : Measurable (fun w : D => (w, q w)) := measurable_id.prodMk hq
    have hE : Measurable (O ∘ fun w : D => (w, q w)) :=
      Measurable.comp (f := fun w : D => (w, q w)) (g := O) hm hp
    have hpos : MeasurableSet {w : D | (0 : ℝ≥0) < q w} :=
      measurableSet_lt measurable_const hq
    have hjump : MeasurableSet {w : D | y w (q w) - Function.leftLim (y w) (q w) ≠ 0} :=
      (measurableSet_eq_fun (hv.sub hleft) (measurable_const (a := (0 : ℝ)))).compl
    have htime : MeasurableSet {w : D | N5.eventTime α x (y w) (q w) = t} :=
      measurableSet_eq_fun hE measurable_const
    exact (hpos.inter hjump).inter htime
  have hnull : ρ A = 0 := by
    rw [← lintegral_indicator_one hA]
    apply le_antisymm ((lintegral_mono fun w => ?_).trans_eq h) bot_le
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      exact (ite_eq_left hw.2).symm.le.trans (ENNReal.le_tsum (f := fun s : jumpTimes (y w) =>
        if N5.eventTime α x (y w) s.1 = t then 1 else 0) ⟨q w, hw.1⟩)
    · rw [indicator_of_notMem hw]
      exact bot_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with w hw hclock hj
  apply hw
  refine ⟨hj, ?_⟩
  rw [N5.eventTime, clock_inverseClock (hy.cadlag w) hclock, ENNReal.toNNReal_coe]
  exact mul_div_cancel_left₀ t (N5.clockScale_pos hx).ne'

/-- At each positive starting size, deterministic evaluation of the upper cell is
almost surely continuous in the starting size. -/
theorem ae_continuousAt_upper_cell (h : IsStanding c ωm ωp) (hs : cp.IsShiftOf c ωp)
    (hα : α < 0) (hy : IsDriver cp y l ρ) {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    ∀ᵐ w ∂ρ, ContinuousAt (fun m => cellProcess α m (y w) (l w) t) x := by
  filter_upwards [ae_upper_clock h hs hα hy,
    ae_no_jump_at_inverseClock (α := α) hy hx t] with w hw hj
  let a (m : ℝ) := N5.clockScale α m * t
  let s := inverseClock (-α) (y w) (a x)
  have hc : ContinuousAt a x := by
    exact (continuous_real_toNNReal.continuousAt.comp (Real.continuousAt_rpow_const
      _ _ (Or.inl hx.ne'))).mul continuousAt_const
  have ha (m : ℝ) : ((a m : ℝ≥0) : ℝ≥0∞) < lampertiTotal α (y w) (l w) := by
    rw [hw.2]
    exact ENNReal.coe_lt_top
  have hq : ContinuousAt (inverseClock (-α) (y w)) (a x) := by
    have hq' := N5.inverseClock_lt_lifetime (hy.cadlag w) (ha x)
    exact ((continuousOn_inverseClock (hy.cadlag w)) (a x) hq').continuousAt
      (isOpen_lt ENNReal.continuous_coe continuous_const |>.mem_nhds hq')
  have he : Function.leftLim (y w) s = y w s := by
    by_cases h0 : s = 0
    · rw [h0]
      exact leftLim_eq_of_eq_bot _ (by simp)
    · by_contra hn
      have hm : s ∈ jumpTimes (y w) :=
        ⟨pos_of_ne_zero h0, sub_ne_zero.mpr (Ne.symm hn)⟩
      exact hj (N5.inverseClock_lt_lifetime (hy.cadlag w) (ha x)) hm
  have hcont : ContinuousAt
      (fun m : ℝ => m * Real.exp (y w (inverseClock (-α) (y w) (a m)))) x :=
    continuousAt_id.mul (Real.continuous_exp.continuousAt.comp
      ((continuousAt_of_leftLim (hy.cadlag w) s he).comp (hq.comp hc)))
  apply hcont.congr
  filter_upwards [eventually_gt_nhds hx] with m hm
  rw [N5.cellProcess_eq_inverse (hy.cadlag w) hm, ite_eq_left (ha m)]

private theorem measurable_cell_family (hy : IsDriver cp y l ρ) (α : ℝ) :
    Measurable (fun p : ℝ × D => cellProcess α p.1 (y p.2) (l p.2)) :=
  measurable_pi_iff.mpr fun _ => N6.measurable_cellProcess_eval measurable_fst
    ((N4.measurable_driverPath hy).comp measurable_snd)
    (hy.measurable_lifetime.comp measurable_snd) measurable_const α

/-- The restarted positive-start upper cell has the same path law. -/
theorem map_upper_positive_splice (h : IsStanding c ωm ωp) (hs : cp.IsShiftOf c ωp)
    (hα : α < 0) (hy : IsDriver cp y l ρ) {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    let X (w : D) := cellProcess α x (y w) (l w)
    (ρ.prod ρ).map (fun p => concatAt (X p.1) t
      (cellProcess α (X p.1 t) (y p.2) (l p.2))) = ρ.map X := by
  intro X
  let := hy.isProbabilityMeasure
  have hmX : Measurable X := measurable_cellProcess_driver hy α x
  have hmY : Measurable (fun p : D × D =>
      cellProcess α (X p.1 t) (y p.2) (l p.2)) :=
    (measurable_cell_family hy α).comp
      (((measurable_pi_apply t).comp (hmX.comp measurable_fst)).prodMk measurable_snd)
  have hmS := measurable_concatAt (t := t) (hmX.comp measurable_fst) hmY
  have hfull : ρ.restrict {w | 0 < X w t} = ρ :=
    Measure.restrict_eq_self_of_ae_mem ((ae_upper_clock h hs hα hy).mono fun w hw =>
      (N5.cellProcess_pos_iff (hy.cadlag w) hx t).mpr (hw.2 ▸ ENNReal.coe_lt_top))
  ext B hB
  let G := B.indicator (fun _ : Path => (1 : ℝ≥0∞))
  have hG : Measurable G := measurable_const.indicator hB
  have hr := N6.lintegral_cellProcess_restart_with_past (α := α) hy hx t
    (B := univ) MeasurableSet.univ (hG.comp (measurable_splicePrefix t))
  simp only [preimage_univ, univ_inter, Function.comp_apply] at hr
  have he (w : D) :
      splicePrefix t (fun s : Iic t => X w s) (fun s => X w (t + s)) = X w := by
    funext s
    by_cases hst : s < t
    · rw [splicePrefix_apply_lt hst]
    · rw [splicePrefix_apply_ge (le_of_not_gt hst), add_tsub_cancel_of_le (le_of_not_gt hst)]
  change (∫⁻ w in {w | 0 < X w t}, G (splicePrefix t (fun s : Iic t => X w s)
    (fun s => X w (t + s))) ∂ρ) = ∫⁻ w in {w | 0 < X w t}, ∫⁻ w',
    G (splicePrefix t (fun s : Iic t => X w s)
      (cellProcess α (X w t) (y w') (l w'))) ∂ρ ∂ρ at hr
  simp_rw [hfull, he, ← concatAt_eq_splicePrefix] at hr
  rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB]
  change (∫⁻ f, G f ∂((ρ.prod ρ).map _)) = ∫⁻ f, G f ∂(ρ.map X)
  exact (lintegral_map hG hmS).trans ((lintegral_prod _ (hG.comp hmS).aemeasurable).trans
    (hr.symm.trans (lintegral_map hG hmX).symm))

private def restartWeight (x : ℝ) : ℝ := min 1 (max 0 x)

private theorem restartWeight_continuous : Continuous restartWeight :=
  continuous_const.min (continuous_const.max continuous_id)

private theorem restartWeight_nonneg (x : ℝ) : 0 ≤ restartWeight x :=
  le_min zero_le_one (le_max_left _ _)

private theorem restartWeight_le_one (x : ℝ) : restartWeight x ≤ 1 := min_le_left _ _

private theorem restartWeight_pos {x : ℝ} (hx : 0 < x) : 0 < restartWeight x :=
  lt_min zero_lt_one (hx.trans_le (le_max_right _ _))

/-- The finite-dimensional restart identities pass to the entrance law.
The continuous factor vanishing at zero allows the transition test to be
extended through starting size zero. -/
private theorem integral_entrance_splice_weighted
    (h : IsStanding c ωm ωp) (hs : cp.IsShiftOf c ωp) (hα : α < 0)
    (hy : IsDriver cp y l ρ)
    {A : Type} [MeasurableSpace A] {μ : Measure A} {Z : A → Path}
    (hZ : IsEntranceLaw cp α Z μ) (t : ℝ≥0)
    {k : ℕ} (s : Fin k → ℝ≥0) (g : (Fin k → ℝ) → ℝ) (hg : Continuous g)
    {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    (∫ w, restartWeight (Z w t) * g (fun i => Z w (s i)) ∂μ) =
      ∫ p : A × D, restartWeight (Z p.1 t) *
        g (fun i => concatAt (Z p.1) t
          (cellProcess α (Z p.1 t) (y p.2) (l p.2)) (s i)) ∂(μ.prod ρ) := by
  classical
  let := hZ.1
  let := hy.isProbabilityMeasure
  let obs (v : Fin (k + 1) → ℝ) (w : D) (i : Fin k) :=
    if s i < t then v i.succ else cellProcess α (v 0) (y w) (l w) (s i - t)
  let F (v : Fin (k + 1) → ℝ) (w : D) := restartWeight (v 0) * g (obs v w)
  let H (v : Fin (k + 1) → ℝ) := ∫ w, F v w ∂ρ
  let K (v : Fin (k + 1) → ℝ) := restartWeight (v 0) * g (Fin.tail v)
  have hbound (v) (w) : ‖F v w‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (restartWeight_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (restartWeight_le_one _)).trans (hC _)
  have hFm : Measurable (Function.uncurry F) := by
    refine ((restartWeight_continuous.measurable.comp
      ((measurable_pi_apply 0).comp measurable_fst))).mul (hg.measurable.comp ?_)
    apply measurable_pi_iff.mpr
    intro i
    change Measurable (fun p : (Fin (k + 1) → ℝ) × D => obs p.1 p.2 i)
    by_cases hi : s i < t
    · simp only [obs, hi, ite_true]
      exact (measurable_pi_apply i.succ).comp measurable_fst
    · have hpar : Measurable (fun p : (Fin (k + 1) → ℝ) × D => (p.1 0, p.2)) :=
        ((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd
      simp only [obs, hi, ite_false]
      exact (measurable_pi_apply (s i - t)).comp ((measurable_cell_family hy α).comp hpar)
  have hHb (v) : |H v| ≤ C := by
    simpa [H, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := ρ) (ae_of_all ρ (hbound v))
  have hH : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro v
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun v' => (hFm.comp measurable_prodMk_left).aestronglyMeasurable)
      (Eventually.of_forall fun v' => ae_of_all ρ (hbound v')) (integrable_const _) ?_
    by_cases hv : 0 < v 0
    · have hcont : ∀ᵐ w ∂ρ, ∀ i : Fin k, ContinuousAt (fun m =>
          cellProcess α m (y w) (l w) (s i - t)) (v 0) :=
        ae_all_iff.mpr fun i => ae_continuousAt_upper_cell h hs hα hy hv (s i - t)
      filter_upwards [hcont] with w hw
      apply ContinuousAt.tendsto
      refine (restartWeight_continuous.comp (continuous_apply 0)).continuousAt.mul (hg.continuousAt.comp ?_)
      apply continuousAt_pi.mpr
      intro i
      by_cases hi : s i < t
      · simpa [obs, hi] using (continuous_apply i.succ).continuousAt (x := v)
      · simp only [obs, hi, ite_false]
        exact (hw i).comp (f := fun z : Fin (k + 1) → ℝ => z 0) (continuous_apply 0).continuousAt
    · have hzero : restartWeight (v 0) = 0 := by
        simp [restartWeight, max_eq_left (le_of_not_gt hv)]
      apply ae_of_all
      intro w
      rw [show F v w = 0 by simp [F, hzero]]
      apply squeeze_zero_norm' (a := fun z : Fin (k + 1) → ℝ => restartWeight (z 0) * C)
      · exact Eventually.of_forall fun z => by
          simp only [F, norm_mul, Real.norm_eq_abs (restartWeight (z 0)),
            abs_of_nonneg (restartWeight_nonneg _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hC _) (restartWeight_nonneg _)
      · have hc : Continuous (fun z : Fin (k + 1) → ℝ => restartWeight (z 0) * C) :=
          (restartWeight_continuous.comp (continuous_apply 0)).mul continuous_const
        simpa only [hzero, zero_mul] using hc.continuousAt (x := v).tendsto
  have hK : Continuous K := (restartWeight_continuous.comp (continuous_apply 0)).mul
    (hg.comp (continuous_pi fun i => continuous_apply i.succ))
  have hKb (v) : |K v| ≤ C := by
    simp only [K, abs_mul, abs_of_nonneg (restartWeight_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (restartWeight_le_one _)).trans (hC _)
  let times : Fin (k + 1) → ℝ≥0 := Fin.cons (α := fun _ => ℝ≥0) t s
  have hk := hZ.2.2.2 D ρ y l hy (k + 1) times K hK ⟨C, hKb⟩
  have hh := hZ.2.2.2 D ρ y l hy (k + 1) times H hH ⟨C, hHb⟩
  have hEq : (fun x => ∫ w, K (fun i => cellProcess α x (y w) (l w) (times i)) ∂ρ)
      =ᶠ[𝓝[>] (0 : ℝ)] (fun x => ∫ w, H (fun i => cellProcess α x (y w) (l w) (times i)) ∂ρ) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    let X (w : D) := cellProcess α x (y w) (l w)
    let Y (p : D × D) := concatAt (X p.1) t
      (cellProcess α (X p.1 t) (y p.2) (l p.2))
    have hmX := measurable_cellProcess_driver hy α x
    have hmY : Measurable Y := measurable_concatAt (hmX.comp measurable_fst)
      ((measurable_cell_family hy α).comp
        (((measurable_pi_apply t).comp (hmX.comp measurable_fst)).prodMk measurable_snd))
    let J (f : Path) := K (fun i => f (times i))
    have hmJ : Measurable J := by
      change Measurable (K ∘ (fun f : Path => fun i => f (times i)))
      exact hK.measurable.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (times i))
    have hmap := map_upper_positive_splice h hs hα hy hx t
    have hcompare := congrArg (fun M : Measure Path => ∫ f, J f ∂M) hmap
    change (∫ f, J f ∂((ρ.prod ρ).map Y)) = ∫ f, J f ∂(ρ.map X) at hcompare
    rw [integral_map hmY.aemeasurable hmJ.aestronglyMeasurable,
      integral_map hmX.aemeasurable hmJ.aestronglyMeasurable] at hcompare
    change (∫ w, J (X w) ∂ρ) = ∫ w, H (fun i => X w (times i)) ∂ρ
    rw [← hcompare]
    have hM : Measurable (fun p : D × D => F (fun i => X p.1 (times i)) p.2) :=
      hFm.comp ((measurable_pi_iff.mpr fun i => (measurable_pi_apply (times i)).comp
        (hmX.comp measurable_fst)).prodMk measurable_snd)
    have hI := (integrable_const (μ := ρ.prod ρ) C).mono' hM.aestronglyMeasurable (ae_of_all _ fun p => hbound (fun i => X p.1 (times i)) p.2)
    rw [← integral_prod _ hI]
    apply integral_congr_ae
    filter_upwards [ae_prod_snd (μ := ρ) (ae_upper_clock h hs hα hy),
      ae_prod_fst (ν := ρ) (ae_upper_clock h hs hα hy)] with p hp h₁
    have hxpos : 0 < X p.1 t := (N5.cellProcess_pos_iff (hy.cadlag _) hx t).mpr
      (h₁.2 ▸ ENNReal.coe_lt_top)
    have hYt : Y p t = X p.1 t := by
      simp only [Y, concatAt, lt_irrefl, ite_false, tsub_self, hp.1]
      exact cellProcess_zero_top (hy.cadlag _) (hy.zero _) hxpos
    simp only [J, K, F, times, Fin.cons_zero, Fin.tail_def, Fin.cons_succ, hYt]
    congr 2
  have hE := tendsto_nhds_unique (hk.congr' hEq) hh
  have hM : Measurable (fun p : A × D => F (fun i => Z p.1 (times i)) p.2) :=
    hFm.comp ((measurable_pi_iff.mpr fun i => (hZ.2.1 (times i)).comp measurable_fst).prodMk
      measurable_snd)
  have hI := (integrable_const (μ := μ.prod ρ) C).mono' hM.aestronglyMeasurable (ae_of_all _ fun p => hbound (fun i => Z p.1 (times i)) p.2)
  rw [← integral_prod _ hI] at hE
  simpa only [K, F, obs, times, Fin.cons_zero, Fin.tail_def, Fin.cons_succ, concatAt] using hE

/-- The upper entrance law has the positive-start Markov transition at each
strictly positive deterministic time. -/
theorem map_entrance_upper_splice
    (h : IsStanding c ωm ωp) (hs : cp.IsShiftOf c ωp) (hα : α < 0)
    (hy : IsDriver cp y l ρ)
    {A : Type} [MeasurableSpace A] {μ : Measure A} {Z : A → Path}
    (hZ : IsEntranceLaw cp α Z μ) {t : ℝ≥0} (ht : 0 < t) :
    (μ.prod ρ).map (fun p => concatAt (Z p.1) t
      (cellProcess α (Z p.1 t) (y p.2) (l p.2))) = μ.map Z := by
  let := hZ.1
  let := hy.isProbabilityMeasure
  let Y (p : A × D) := concatAt (Z p.1) t
    (cellProcess α (Z p.1 t) (y p.2) (l p.2))
  have hmZ : Measurable Z := measurable_pi_iff.mpr hZ.2.1
  have hmY : Measurable Y := measurable_concatAt (hmZ.comp measurable_fst)
    ((measurable_cell_family hy α).comp
      (((hZ.2.1 t).comp measurable_fst).prodMk measurable_snd))
  have hpos := ae_pos_of_isEntranceLaw h hs hα hZ ht
  have htime : ∀ᵐ p ∂(μ.prod ρ), Y p t = Z p.1 t := by
    filter_upwards [ae_prod_fst (ν := ρ) hpos,
      ae_prod_snd (μ := μ) (ae_upper_clock h hs hα hy)] with p hp hclock
    simp only [Y, concatAt, lt_irrefl, ite_false, tsub_self, hclock.1]
    exact cellProcess_zero_top (hy.cadlag _) (hy.zero _) hp
  apply N28.map_path_eq_of_fdd hmY hmZ
  intro k s
  let times : Fin (k + 1) → ℝ≥0 := Fin.cons (α := fun _ => ℝ≥0) t s
  let project (f : Path) (i : Fin (k + 1)) := f (times i)
  have hproject : Measurable project := measurable_pi_iff.mpr fun i => measurable_pi_apply (times i)
  let a := μ.map (project ∘ Z)
  let b := (μ.prod ρ).map (project ∘ Y)
  let w (v : Fin (k + 1) → ℝ) := ENNReal.ofReal (restartWeight (v 0))
  have hw : Measurable w := (restartWeight_continuous.measurable.comp
    (measurable_pi_apply 0)).ennreal_ofReal
  have ha : IsProbabilityMeasure a := (Measure.isProbabilityMeasure_map_iff (hproject.comp hmZ).aemeasurable).mpr inferInstance
  have hb : IsProbabilityMeasure b := (Measure.isProbabilityMeasure_map_iff (hproject.comp hmY).aemeasurable).mpr inferInstance
  have hfinite (M : Measure (Fin (k + 1) → ℝ)) [IsProbabilityMeasure M] :
      IsFiniteMeasure (M.withDensity w) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) fun v =>
      (ENNReal.ofReal_le_ofReal (restartWeight_le_one _)).trans_eq ENNReal.ofReal_one) (by simp)
  have ha' := hfinite a
  have hb' := hfinite b
  have hab : a.withDensity w = b.withDensity w := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    simp only [integral_withDensity_eq_integral_toReal_smul hw (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top), smul_eq_mul, w, ENNReal.toReal_ofReal (restartWeight_nonneg _)]
    let J (v : Fin (k + 1) → ℝ) := restartWeight (v 0) * g v
    have hJ : Measurable J :=
      (restartWeight_continuous.measurable.comp (measurable_pi_apply 0)).mul g.continuous.measurable
    change (∫ v, J v ∂a) = ∫ v, J v ∂b
    unfold a b
    rw [integral_map (hproject.comp hmZ).aemeasurable hJ.aestronglyMeasurable,
      integral_map (hproject.comp hmY).aemeasurable hJ.aestronglyMeasurable]
    calc
      _ = ∫ p : A × D, restartWeight (Z p.1 t) * g (project (Y p)) ∂(μ.prod ρ) :=
        integral_entrance_splice_weighted h hs hα hy hZ t times g g.continuous
          (fun v => by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm v)
      _ = _ := integral_congr_ae (htime.mono fun p hp => by simp [J, project, times, hp])
  have hwa : ∀ᵐ v ∂a, w v ≠ 0 :=
    (ae_map_iff (hproject.comp hmZ).aemeasurable (hw (measurableSet_singleton 0)).compl).mpr
      (hpos.mono fun z hz => (ENNReal.ofReal_pos.mpr (restartWeight_pos hz)).ne')
  have hwb : ∀ᵐ v ∂b, w v ≠ 0 :=
    (ae_map_iff (hproject.comp hmY).aemeasurable (hw (measurableSet_singleton 0)).compl).mpr
      ((htime.and (ae_prod_fst (ν := ρ) hpos)).mono fun p hp => by
        have hpp : 0 < Y p t := hp.1.symm ▸ hp.2
        change ENNReal.ofReal (restartWeight (Y p (times 0))) ≠ 0
        rw [show times 0 = t from Fin.cons_zero _ _]
        exact (ENNReal.ofReal_pos.mpr (restartWeight_pos hpp)).ne')
  have hcancel (M : Measure (Fin (k + 1) → ℝ)) (hM : ∀ᵐ v ∂M, w v ≠ 0) :
      (M.withDensity w).withDensity (fun v => (w v)⁻¹) = M := by
    change (M.withDensity w).withDensity w⁻¹ = M
    rw [← withDensity_mul M hw hw.inv]
    exact (withDensity_congr_ae (hM.mono fun v hv =>
      ENNReal.mul_inv_cancel hv ENNReal.ofReal_ne_top)).trans withDensity_one
  have heq : a = b := by rw [← hcancel a hwa, hab, hcancel b hwb]
  have htail : Measurable (fun v : Fin (k + 1) → ℝ => Fin.tail v) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.succ
  have hh := congrArg (Measure.map (fun v : Fin (k + 1) → ℝ => Fin.tail v)) heq.symm
  dsimp only [a, b] at hh
  rw [Measure.map_map htail (hproject.comp hmY), Measure.map_map htail (hproject.comp hmZ)] at hh
  simpa only [Function.comp_def, project, times, Fin.tail_def, Fin.cons_succ] using hh

end GrowthFragmentationArea.N17
