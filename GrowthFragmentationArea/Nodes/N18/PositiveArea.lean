/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N18.SpliceJumps
public import GrowthFragmentationArea.Nodes.N18.AreaConditioning
public import GrowthFragmentationArea.Nodes.N3MomB
public import GrowthFragmentationArea.Nodes.N6.EveSystem

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales BGW.Skorokhod
open PlanarMapsGrowthFragmentations.Xi (signedJump jumpTimes)
open GrowthFragmentationMartingales.N5 GrowthFragmentationMartingales.N13

namespace GrowthFragmentationArea.N18

private theorem ae_driver_has_negJump {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : Characteristics} {η : Ω → Path} {l : Ω → ℝ≥0∞}
    (hη : IsDriver d η l μ) (hk : d.killing = 0)
    (hneg : d.levy (Ioi 0) = 0) (hnz : d.levy (Iio 0) ≠ 0) :
    ∀ᵐ w ∂μ, ∃ s : ℝ≥0, 0 < s ∧ signedJump (η w) s < 0 := by
  have hex : ∃ y : ℝ, y < 0 ∧ d.levy (Iio y) ≠ 0 := by
    by_contra! hnone
    have hcover : Iio (0 : ℝ) = ⋃ n : ℕ, Iio (-(1 / (n + 1 : ℝ))) := by
      ext x
      simp only [mem_Iio, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < -x by linarith)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        exact hn.trans (neg_lt_zero.mpr (by positivity))
    apply hnz
    rw [hcover, measure_iUnion_null_iff]
    exact fun n => hnone _ (neg_lt_zero.mpr (by positivity))
  obtain ⟨y, hy, hmass⟩ := hex
  let d₀ := truncatedCharacteristics d y
  have hk₀ : d₀.killing = 0 := hk
  have hneg₀ : d₀.levy (Ioi 0) = 0 := truncatedCharacteristics_levy_Ioi hy hneg
  let r := (d.levy (Iio y)).toReal
  have hr : 0 < r := ENNReal.toReal_pos hmass (levy_Iio_lt_top d hy).ne
  let M := levyBelowProb d y hy hmass
  have hM : ∀ᵐ z ∂(M : Measure ℝ), z < 0 := N3.levyBelowProb_ae_lt_zero hy hmass
  obtain ⟨E, mE, ν, z, lz, hz⟩ := exists_driver d₀
  let _ := mE
  let _ : IsProbabilityMeasure ν := hz.isProbabilityMeasure
  let p := ν.prod (markedSwitchLaw M)
  let Y : E × ((ℕ → ℝ) × (ℕ → ℝ)) → Path := markedSpinePath z r
  have hY : IsDriver d Y (fun _ => ⊤) p :=
    C67.isDriver_add_marked_negative hz hk₀ hk hr M hM (fun q hq => psi_eq_truncated_add_prob hy hmass hq)
  have he : ∀ᵐ w ∂p, ∃ s : ℝ≥0, 0 < s ∧ signedJump (Y w) s < 0 :=
    (N3.ae_infinite_neg_jumps_markedSpine hz hneg₀ hr M hM).mono fun _ hw => hw.nonempty
  let V := {f : DLoc | ∃ s : ℝ≥0, 0 < s ∧ signedJump f.1 s < 0}
  have hV : MeasurableSet V := by
    have hm := N5.measurable_driverJumpPowerSum 1 ⊤
    have hme : Measurable (fun f : DLoc => driverJumpPowerSum 1 f.1 ⊤ ⊤) :=
      hm.comp (measurable_const.prodMk measurable_id)
    convert measurableSet_lt measurable_const hme using 1
    ext f
    change (∃ s : ℝ≥0, 0 < s ∧ signedJump f.1 s < 0) ↔
      0 < driverJumpPowerSum 1 f.1 ⊤ ⊤
    unfold driverJumpPowerSum
    simp only [ENNReal.coe_lt_top, le_top, and_self, ite_true]
    constructor
    · rintro ⟨s, hs, hj⟩
      let i : jumpTimes f.1 := ⟨s, hs, ne_of_lt hj⟩
      refine lt_of_lt_of_le ?_ (ENNReal.le_tsum i)
      change 0 < ENNReal.ofReal (Real.exp (1 * Function.leftLim f.1 s)) *
        negativeMarkPower 1 (signedJump f.1 s)
      rw [negativeMarkPower, ite_eq_left hj]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr hj)) _)).ne'
    · intro hsum
      by_contra! hnone
      have hz (s : jumpTimes f.1) : negativeMarkPower 1 (signedJump f.1 s) = 0 :=
        ite_eq_right (not_lt_of_ge (hnone s.1 s.2.1))
      simp [hz] at hsum
  have hae : ∀ᵐ f ∂p.map (N4.driverPath hY), f ∈ V :=
    (ae_map_iff (N4.measurable_driverPath hY).aemeasurable hV).mpr he
  rw [← GrowthFragmentationMartingales.N17.map_driverPath_eq hη hY] at hae
  exact ae_of_ae_map (N4.measurable_driverPath hη).aemeasurable hae

theorem ae_lower_driver_has_negJump {c cm : Characteristics} {q p : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {η : Ω → Path} {l : Ω → ℝ≥0∞}
    (h : IsStanding c q p) (hm : cm.IsShiftOf c q) (hη : IsDriver cm η l μ) :
    ∀ᵐ w ∂μ, ∃ s : ℝ≥0, 0 < s ∧ signedJump (η w) s < 0 := by
  obtain ⟨d, hkill, _, hlevy, hshift⟩ := exists_shift_tilted c q h.pos h.kappa_lower
    ⟨1, zero_lt_one, fun _ hu => N1.kappa_ne_top_of_le h hu.1⟩
  have he (r : ℝ) (hr : 0 ≤ r) : d.Psi r = cm.Psi r := (hshift r hr).trans (hm r hr).symm
  have hk : cm.killing = 0 := N13.killing_eq_zero_of_shift h.kappa_lower hm
  have hd : IsDriver d η l μ := { hη with
    laplace := fun s t hst r hr hf => by
      rw [he r hr, hkill, ← hk]
      exact hη.laplace s t hst r hr ((he r hr) ▸ hf)
    lifetime_gt := fun t => by rw [hkill, ← hk]; exact hη.lifetime_gt t }
  have hdp : d.levy (Ioi 0) = 0 := by
    rw [hlevy, tiltedLevy, withDensity_apply _ measurableSet_Ioi, Measure.restrict_add,
      lintegral_add_measure]
    have h₁ : c.levy.restrict (Ioi 0) = 0 :=
      Measure.restrict_eq_zero.mpr h.levy_Ioi
    have h₂ : ((c.levy.restrict (Iio 0)).map (fun y => Real.log (1 - Real.exp y))).restrict (Ioi 0) = 0 := by
      apply Measure.restrict_eq_zero.mpr
      rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, Measure.restrict_apply (by
        exact (show Measurable (fun y : ℝ => Real.log (1 - Real.exp y)) by fun_prop) measurableSet_Ioi)]
      have he : (fun y : ℝ => Real.log (1 - Real.exp y)) ⁻¹' Ioi 0 ∩ Iio 0 = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio, mem_empty_iff_false, iff_false]
        rintro ⟨hlog, hy⟩
        have hy' : Real.exp y < 1 := Real.exp_lt_one_iff.mpr hy
        exact (not_lt_of_ge (Real.log_nonpos (sub_pos.mpr hy').le (by linarith [Real.exp_pos y]))) hlog
      rw [he, measure_empty]
    simp [h₁, h₂]
  have hdn : d.levy (Iio 0) ≠ 0 := by
    rw [hlevy, tiltedLevy, withDensity_apply _ measurableSet_Iio, Measure.restrict_add,
      lintegral_add_measure]
    have hpositive : (∫⁻ y in Iio 0, ENNReal.ofReal (Real.exp (q * y)) ∂c.levy) ≠ 0 := by
      intro hz
      have hf : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (q * y))) := by fun_prop
      have heq := (lintegral_eq_zero_iff hf).mp hz
      have hfalse : ∀ᵐ _ ∂c.levy.restrict (Iio 0), False :=
        heq.mono fun y hy => ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos (q * y)) hy
      have hzero : (c.levy.restrict (Iio 0)) univ = 0 := by
        have hh := ae_iff.mp hfalse
        simpa only [not_false_eq_true, ofPred_true] using hh
      rw [Measure.restrict_apply_univ, h.levy_Iio] at hzero
      exact ENNReal.top_ne_zero hzero
    exact fun hz => hpositive (add_eq_zero.mp hz).1
  exact ae_driver_has_negJump hd hkill hdp hdn

theorem ae_splice_area_pos {c cm cp : Characteristics} {q p α : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Z η : Ω → Path} {l : Ω → ℝ≥0∞}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsStanding c q p) (hm : cm.IsShiftOf c q) (hp : cp.IsShiftOf c p)
    (hα : α < 0) (hZ : IsEntranceLaw cp α Z μ) (hη : IsDriver cm η l μ)
    (hξ : IsCellDriving c ξ ζ μ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ w ∂μ, 0 < sysAreaE q (N17.spliceSystem α t Z η l ξ ζ w) := by
  have hchildren : ∀ᵐ w ∂μ, ∀ j : ℕ,
      let Y := fun v => ξ w (v ++ [j])
      let L := fun v => ζ w (v ++ [j])
      0 < genLimit α 1 Y L q ∧
        Tendsto (fun n => N19.genBirthSum (ξ := fun (_ : Unit) => Y) (ζ := fun _ => L) α 1 q n ())
          atTop (𝓝 (genLimit α 1 Y L q)) := by
    refine ae_all_iff.mpr fun j => ?_
    let ht := GrowthFragmentationMartingales.N6.isCellDriving_subtree hξ [j]
    filter_upwards [h.ae_genLimit_pos ht,
      N19.ae_tendsto_genSum_genLimit ht ⟨h.pos.le, h.kappa_lower⟩ h.isAdmissible.1 α one_pos,
      ae_all_iff.mpr (N19.ae_genSum_eq_genBirthSum ht α 1 q)] with w hw hc he
    exact ⟨hw, hc.2.congr he⟩
  have hζ : ∀ᵐ w ∂μ, ∀ u, ζ w u = ⊤ := ae_all_iff.mpr fun u =>
    DriverLLN.ae_lifetime_eq_top c _ _ μ (hξ.isDriver u) h.killing_eq
  filter_upwards [ae_splice_jumpPowerSum_ne_top h hm hp hα hZ hη ht,
    N17.ae_pos_of_isEntranceLaw h hp hα hZ ht, N17.ae_splice_cadlag h hm hp hα hZ hη ht,
    N17.ae_isCadlag_cellProcess_cm_all (α := α) h hm hη, N17.ae_sysWithEve_cadlag h hξ α,
    ae_lower_driver_has_negJump h hm hη, hchildren, hζ] with w hfin hx he hcell hc hneg hd hl
  obtain ⟨s, hs, hsj⟩ := hneg
  let u := eventTime α (Z w t) (η w) s
  have hu : 0 < u := by
    have hm := (N5.eventTime_strictMono (α := α) (hη.cadlag w) hx) hs
    simpa [u] using hm
  let e := concatAt (Z w) t (cellProcess α (Z w t) (η w) (l w))
  have hs' : 0 < negJump e (t + u) := by
    have hh : t < t + u := lt_add_of_pos_right _ hu
    change 0 < negJump (concatAt _ t _) (t + u)
    rw [negJump_concatAt_after (hcell.1.symm ▸ hcell.2 _ hx) hh, add_tsub_cancel_left]
    exact (N5.negJump_eventTime_pos_iff (hη.cadlag w) hx hs (by rw [hcell.1]; exact ENNReal.coe_lt_top)).mpr hsj
  have hfin' : jumpPowerSum e q ⊤ ≠ ⊤ := hfin
  obtain ⟨j, hj⟩ := GrowthFragmentationMartingales.N6.exists_rank_of_jumpPowerSum_ne_top h.pos.le hfin' hs'
  let a := ENNReal.ofReal (negJumpSize e j ^ q)
  have ha : 0 < a := by
    rw [show a = ENNReal.ofReal (negJump e (t + u) ^ q) by
      exact congrArg (fun z : ℝ => ENNReal.ofReal (z ^ q))
        (GrowthFragmentationMartingales.N6.negJumpSize_of_rank hj)]
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs' _)
  let Y := fun v => ξ w (v ++ [j])
  let L := fun v => ζ w (v ++ [j])
  have hdj := hd j
  change 0 < genLimit α 1 Y L q ∧ _ at hdj
  have hlim := (ENNReal.continuous_const_mul (a := a) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hdj.2
  change 0 < liminf (fun n => sysGenSum q (n + 1) (sysWithEve α e (ξ w) (ζ w))) atTop
  refine (ENNReal.mul_pos ha.ne' hdj.1.ne').trans_le ?_
  rw [← hlim.liminf_eq]
  refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_)
  rw [N6.sysGenSum_succ_eq_subtrees h.pos e (ξ w) (ζ w) (fun v => (hξ.isDriver v).cadlag w)
    (fun v => (hξ.isDriver v).zero w) (fun v => by rw [hl]; exact ENNReal.zero_lt_top)
    (fun v _ => hc e he v)]
  exact ENNReal.le_tsum (f := fun k => ENNReal.ofReal (negJumpSize e k ^ q) *
    N19.genBirthSum (ξ := fun (_ : Unit) u => ξ w (u ++ [k]))
      (ζ := fun _ u => ζ w (u ++ [k])) α 1 q n ()) j

theorem canonical_area_zero {c cm cp : Characteristics} {q p α : ℝ} {N : Measure CellSys}
    (h : IsStanding c q p) (hm : cm.IsShiftOf c q) (hp : cp.IsShiftOf c p)
    (hα : α < 0) (hN : IsCanonicalMeasure c cm cp α q p N) :
    N {X | sysAreaE q X = 0} = 0 := by
  obtain ⟨Ω, mΩ, μ, Z, η, l, ξ, ζ, hZ, hη, hξ, hI₁, hI₂⟩ :=
    N17.exists_canonical_data h hm hp hα
  let _ := mΩ
  let S (n : ℕ) := {X : CellSys |
    ((((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) < pathLifetime (X []).1}
  let B := {X : CellSys | sysAreaE q X = 0}
  have hB : MeasurableSet B := measurable_sysAreaE q (measurableSet_singleton 0)
  have he (n : ℕ) : N (B ∩ S n) = 0 := by
    let t : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹
    have ht : 0 < t := by dsimp [t]; positivity
    let G := B.indicator (fun _ : CellSys => (1 : ℝ≥0∞))
    have hG : Measurable G := measurable_const.indicator hB
    rw [← Measure.restrict_apply hB, ← lintegral_indicator_one hB]
    change (∫⁻ X in S n, G X ∂N) = 0
    rw [hN.2.2 Ω μ Z η l ξ ζ hZ hη hξ hI₁ hI₂ t ht G hG]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_splice_area_pos h hm hp hα hZ hη hξ ht] with w hw
    change ENNReal.ofReal (Z w t ^ (-(p - q))) * G (N17.spliceSystem α t Z η l ξ ζ w) = 0
    simp [G, B, hw.ne']
  have hcover : (⋃ n, S n) = {X : CellSys | pathLifetime (X []).1 ≠ 0} := by
    ext X
    simp only [mem_iUnion, mem_ofPred_eq, S]
    constructor
    · rintro ⟨n, hn⟩
      exact (lt_of_le_of_lt zero_le hn).ne'
    · intro hx
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
      have hn0 : n ≠ 0 := by rintro rfl; simp at hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      refine ⟨k, ?_⟩
      simpa [ENNReal.coe_inv, show ((k + 1 : ℕ) : ℝ≥0) ≠ 0 by positivity] using hn
  have hmem : ∀ᵐ X ∂N, X ∈ ⋃ n, S n := by
    rw [hcover]
    simpa [ae_iff] using hN.2.1
  change N B = 0
  rw [← Measure.restrict_eq_self_of_ae_mem hmem, Measure.restrict_apply hB, inter_iUnion,
    measure_iUnion_null_iff]
  exact he

end GrowthFragmentationArea.N18
