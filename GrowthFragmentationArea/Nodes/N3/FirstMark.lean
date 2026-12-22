/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N3.Helpers
public import GrowthFragmentationMartingales.Proofs.P22.CellJumps

/-! The first marked jump and the exponential moment at its arrival time. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod BGW.Probability

namespace GrowthFragmentationArea.N3

open GrowthFragmentationMartingales N4 N5 N13
open PlanarMapsGrowthFragmentations.Xi (signedJump)

private theorem map_marked_firstSwitch {r : ℝ} (hr : 0 < r) (M : ProbabilityMeasure ℝ) :
    (markedSwitchLaw M).map (fun p => firstSwitch r p.1) = switchTimeLaw (-r) := by
  let G : Measure (ℕ → ℝ) := ↑gapLaw
  let A (g : ℕ → ℝ) := (firstSwitch r g, RealWalk.shift 1 g)
  have hA : Measurable A := (measurable_firstSwitch r).prodMk (RealWalk.measurable_shift 1)
  have hmap : G.map (firstSwitch r) = switchTimeLaw (-r) := by
    change G.map (Prod.fst ∘ A) = _
    let _ := isProbabilityMeasure_switchTimeLaw (neg_lt_zero.mpr hr)
    rw [← Measure.map_map measurable_fst hA, map_firstSwitch_head_tail hr,
      Measure.map_fst_prod, measure_univ, one_smul]
  change (G.prod (↑(RealWalk.iidLaw M) : Measure (ℕ → ℝ))).map
    (firstSwitch r ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_firstSwitch r) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, hmap]

private theorem lintegral_switch_exp {r a : ℝ} (ha : a < r) :
    (∫⁻ s, ENNReal.ofReal (Real.exp ((s : ℝ) * a)) ∂switchTimeLaw (-r)) =
      ENNReal.ofReal r * ENNReal.ofReal (-Real.exp ((a - r) * 0) / (a - r)) := by
  have hneg : a - r < 0 := sub_neg.mpr ha
  have himage : ((↑) : ℝ≥0 → ℝ) '' Ioi 0 = Ioi (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact NNReal.coe_pos.mpr hs
    · intro hx
      exact ⟨⟨x, hx.le⟩, hx, rfl⟩
  rw [switchTimeLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  simp only [neg_neg]
  have hmul (s : ℝ≥0) :
      (ENNReal.ofReal r * ENNReal.ofReal (Real.exp (s * -r))) *
        ENNReal.ofReal (Real.exp (s * a)) =
      ENNReal.ofReal r * ENNReal.ofReal (Real.exp (s * (a - r))) := by
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos ((s : ℝ) * -r)).le, ← Real.exp_add]
    rw [sub_eq_add_neg, mul_add, add_comm ((s : ℝ) * a) ((s : ℝ) * -r)]
  change (∫⁻ s in Ioi 0, (ENNReal.ofReal r * ENNReal.ofReal (Real.exp (s * -r))) *
    ENNReal.ofReal (Real.exp (s * a)) ∂lebNN) = _
  simp_rw [hmul]
  rw [lintegral_const_mul _ (by fun_prop)]
  congr 1
  rw [show (∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp ((s : ℝ) * (a - r))) ∂lebNN) =
      ∫⁻ s in ((↑) : ℝ≥0 → ℝ) '' Ioi 0, ENNReal.ofReal (Real.exp (s * (a - r))) from
        setLIntegral_subtype (measurableSet_Ici (a := (0 : ℝ))) (Ioi (0 : ℝ≥0)) (fun s : ℝ =>
          ENNReal.ofReal (Real.exp (s * (a - r)))),
    himage, ← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  · simp only [mul_comm _ (a - r), integral_exp_mul_Ioi hneg]
  · simpa only [IntegrableOn, mul_comm _ (a - r)] using integrableOn_exp_mul_Ioi hneg (0 : ℝ)

/-- Integrate a fixed-time exponential moment against the independent first mark time. -/
theorem lintegral_exp_at_firstSwitch_lt_top {c : Characteristics} {y : ℝ}
    (hy : y < 0) (hpos : c.levy (Ioi 0) = 0) (hk : c.killing = 0)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {η : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hη : IsDriver (truncatedCharacteristics c y) η ζ ν) {r q : ℝ} (hr : 0 < r)
    (hqr : ((truncatedCharacteristics c y).Psi q).toReal < r) (M : ProbabilityMeasure ℝ) :
    (∫⁻ p : Ω × ((ℕ → ℝ) × (ℕ → ℝ)),
      ENNReal.ofReal (Real.exp (q * η p.1 (firstSwitch r p.2.1)))
        ∂(ν.prod (markedSwitchLaw M))) < ⊤ := by
  let _ := hη.isProbabilityMeasure
  let a := ((truncatedCharacteristics c y).Psi q).toReal
  let F (p : Ω × ℝ≥0) := ENNReal.ofReal (Real.exp (q * η p.1 p.2))
  have hF : Measurable F :=
    ((DLoc.measurable_eval₂.comp (((measurable_driverPath hη).comp measurable_fst).prodMk
      measurable_snd)).const_mul q).exp.ennreal_ofReal
  let T (p : (ℕ → ℝ) × (ℕ → ℝ)) := firstSwitch r p.1
  have hT : Measurable T := (measurable_firstSwitch r).comp measurable_fst
  have hm := Measure.map_prod_map ν (markedSwitchLaw M) measurable_id hT
  rw [Measure.map_id, map_marked_firstSwitch hr M] at hm
  have hS := isProbabilityMeasure_switchTimeLaw (neg_lt_zero.mpr hr)
  change (∫⁻ p, F (Prod.map id T p) ∂(ν.prod (markedSwitchLaw M))) < ⊤
  rw [← lintegral_map hF (measurable_id.prodMap hT), ← hm, lintegral_prod_symm' F hF]
  have hinner (s : ℝ≥0) :
      (∫⁻ v, F (v, s) ∂ν) = ENNReal.ofReal (Real.exp ((s : ℝ) * a)) := by
    have he := mgf_truncated_driver hy hpos hk hη s q
    change (∫ v, Real.exp (q * η v s) ∂ν) = Real.exp ((s : ℝ) * a) at he
    have hint : Integrable (fun v => Real.exp (q * η v s)) ν :=
      Integrable.of_integral_ne_zero (he.trans_ne (Real.exp_ne_zero _))
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm.trans (congrArg ENNReal.ofReal he)
  simp_rw [hinner]
  exact (lintegral_switch_exp hqr).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- The first mark produces a cell jump bounded below by the cutoff fraction of the
residual size. A simultaneous nonpositive residual jump can only improve the bound. -/
theorem ae_firstSwitch_jump_lower {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {η : Ω → Path} {ζ : Ω → ℝ≥0∞} {c : Characteristics}
    (hη : IsDriver c η ζ ν) (hpos : c.levy (Ioi 0) = 0)
    {r y : ℝ} (hr : 0 < r) (hy : y < 0) (M : ProbabilityMeasure ℝ)
    (hM : ∀ᵐ z ∂(M : Measure ℝ), z < y) (α : ℝ) :
    ∀ᵐ p : Ω × ((ℕ → ℝ) × (ℕ → ℝ)) ∂(ν.prod (markedSwitchLaw M)),
      let t := firstSwitch r p.2.1
      (1 - Real.exp y) * Real.exp (η p.1 t) ≤
        negJump (cellProcess α 1 (markedSpinePath η r p) ⊤)
          (eventTime α 1 (markedSpinePath η r p) t) := by
  let _ := hη.isProbabilityMeasure
  let P := ν.prod (markedSwitchLaw M)
  have hS := measurePreserving_snd (μ := ν) (ν := markedSwitchLaw M)
  have hg : ∀ᵐ p ∂P, (∀ i, 0 < p.2.1 i) ∧ Tendsto (RealWalk.partialSum p.2.1) atTop atTop := by
    have hmp : MeasurePreserving (fun p : Ω × ((ℕ → ℝ) × (ℕ → ℝ)) => p.2.1) P
        (gapLaw : Measure (ℕ → ℝ)) :=
      (measurePreserving_fst (μ := (gapLaw : Measure (ℕ → ℝ)))
        (ν := (RealWalk.iidLaw M : Measure (ℕ → ℝ)))).comp hS
    exact hmp.quasiMeasurePreserving.ae ae_gapLaw_good
  have hm : ∀ᵐ p ∂P, p.2.2 0 < y := by
    have hmp : MeasurePreserving (fun p : Ω × ((ℕ → ℝ) × (ℕ → ℝ)) => p.2.2) P
        (RealWalk.iidLaw M : Measure (ℕ → ℝ)) :=
      (measurePreserving_snd (μ := (gapLaw : Measure (ℕ → ℝ)))
        (ν := (RealWalk.iidLaw M : Measure (ℕ → ℝ)))).comp hS
    have hm₀ : ∀ᵐ m ∂(RealWalk.iidLaw M : Measure (ℕ → ℝ)), m 0 < y :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => (M : Measure ℝ)) 0).quasiMeasurePreserving.ae hM
    exact hmp.quasiMeasurePreserving.ae hm₀
  have hn := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := markedSwitchLaw M)).ae
    (N28.ae_signedJump_nonpos hη hpos)
  filter_upwards [hg, hm, hn] with p hg hm hn
  dsimp only
  let t := firstSwitch r p.2.1
  let J : Path := fun s => (markedSwitchPath r p.2 s).1
  have ht : 0 < t := Real.toNNReal_pos.mpr (div_pos (hg.1 0) hr)
  have hJ : IsCadlag J := isCadlag_switchCount_comp hr p.2.1 (RealWalk.partialSum p.2.2)
  have hJleft : Function.leftLim J t = 0 := by
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [J, markedSwitchPath, switchCount_before_first hr hg hs, RealWalk.partialSum]
  have hJjump : signedJump J t = p.2.2 0 := by
    simpa [J, t, firstSwitch, RealWalk.partialSum] using
      signedJump_markedSwitchPath_fst hr hg 0
  have hleft : Function.leftLim (markedSpinePath η r p) t = Function.leftLim (η p.1) t := by
    unfold markedSpinePath
    rw [leftLim_add_of_cadlag (hη.cadlag p.1) hJ ht, hJleft, add_zero]
  have hjump : signedJump (markedSpinePath η r p) t < y := by
    unfold markedSpinePath
    rw [signedJump_add_of_cadlag (hη.cadlag p.1) hJ ht, hJjump]
    exact (add_le_of_nonpos_left (hn t ht)).trans_lt hm
  have hηleft : η p.1 t ≤ Function.leftLim (η p.1) t := sub_nonpos.mp (hn t ht)
  change _ ≤ negJump (cellProcess α 1 (markedSpinePath η r p) ⊤)
    (eventTime α 1 (markedSpinePath η r p) t)
  rw [negJump_eventTime (isCadlag_markedSpinePath hη.cadlag hr p) one_pos ht ENNReal.coe_lt_top,
    ite_eq_left (hjump.trans hy), one_mul, hleft, mul_comm (1 - Real.exp y)]
  exact mul_le_mul (Real.exp_le_exp.mpr hηleft)
    (sub_le_sub_left (Real.exp_le_exp.mpr hjump.le) _)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hy.le)) (Real.exp_pos _).le

end GrowthFragmentationArea.N3
