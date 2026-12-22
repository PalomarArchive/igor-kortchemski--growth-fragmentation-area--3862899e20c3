/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N1Bridges
public import GrowthFragmentationArea.Nodes.N4.Esscher

/-!
# Node N4: first passage of the spectrally negative drivers `η^±`

Let `cm`, `cp` be the shifted characteristics at `ω₋`, `ω₊` (`Φ^± = κ(ω_± + ·)`), and `η^±`
drivers of them. With `t^±(x) = passageAbove η^± x` and `ω_Δ = ω₊ - ω₋` (source, Section 3.2,
`E:relphi`, `E:tempspass` and the lines before Lemma 3.2; Kyprianou, Section 8.1):
* passage is continuous: `η(t(x)) = x` when `t(x) < ∞`;
* `P(t⁻(x) < ∞) = e^{-x ω_Δ}` (`Φ⁻(ω_Δ) = 0`), and `t⁺(x) < ∞` almost surely;
* `t⁺(x)` has an exponential moment `E(e^{θ t⁺(x)}) = e^{x ϱ(θ)}` for some `θ > 0`;
* strong Markov at `t⁻(x)`: given `t⁻(x) < ∞`, the restarted path `η⁻(t⁻(x) + ·) - x` is
  independent of the pre-passage path and has the law of `η⁻`;
* the pre-passage path of `η⁺` has the law of that of `η⁻` conditioned on `t⁻(x) < ∞`
  (`Φ⁺(q) = Φ⁻(ω_Δ + q)`, an Esscher transform by `e^{ω_Δ η⁻}`, at the stopping time).

The pre-passage path is `prePassage η x`: `η` before `t(x)`, then frozen at `x`.

Route: the dependency's stopping tools (`map_driverRestart_stopped` in `Proofs/L32/DriverStopping.lean`,
`upperPassage` and its lemmas in `Proofs/Entrance/`, `eq_at_upperPassage_of_noPosJump`,
`ae_signedJump_nonpos_of_shift`), and the exponential martingale `e^{q η(t) - t Φ(q)}` stopped at
`t(x)` (optional stopping, with `Φ^-(ω_Δ) = 0` for the first identity and `Φ⁺(-ϱ) = -θ` for the
exponential moment).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)
open BGW.Skorokhod (DLoc)
open GrowthFragmentationMartingales.N17 (measurable_upperPassage)

/-- The path `η` before its first passage above `x`, then frozen at `x`. -/
noncomputable def prePassage (η : Path) (x : ℝ) : Path := fun t =>
  open Classical in if (t : ℝ≥0∞) < passageAbove η x then η t else x

variable {c cm cp : Characteristics} {ωm ωp : ℝ} {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {η : Ω → Path} {ζη : Ω → ℝ≥0∞}

theorem IsStanding.ae_eq_at_passageAbove_lower (h : IsStanding c ωm ωp) (hcm : cm.IsShiftOf c ωm)
    (hη : IsDriver cm η ζη ν) {x : ℝ} (hx : 0 < x) :
    ∀ᵐ w ∂ν, passageAbove (η w) x < ⊤ → η w (passageAbove (η w) x).toNNReal = x := by
  have hfin : ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Icc ωm (ωm + r), c.kappa q ≠ ⊤ := by
    obtain ⟨ε, hε, hκ⟩ := h.kappa_ne_top_Icc
    refine ⟨ωp - ωm + ε, by linarith [h.lt], fun q hq => ?_⟩
    exact hκ q ⟨hq.1, by linarith [hq.2]⟩
  have hjump := ae_signedJump_nonpos_of_shift_of_root h.pos h.kappa_lower h.levy_Ioi hfin hcm hη
  filter_upwards [hjump] with w hw hpass
  have heq := passageAbove_eq_upperPassage (hη.zero w) hx
  rw [heq] at hpass ⊢
  exact N28.eq_at_upperPassage_of_noPosJump (hη.cadlag w) (hη.zero w) hw hx hpass

theorem IsStanding.ae_eq_at_passageAbove_upper (h : IsStanding c ωm ωp) (hcp : cp.IsShiftOf c ωp)
    (hη : IsDriver cp η ζη ν) {x : ℝ} (hx : 0 < x) :
    ∀ᵐ w ∂ν, passageAbove (η w) x < ⊤ ∧ η w (passageAbove (η w) x).toNNReal = x := by
  have hadm := h.isAdmissible
  have hjump := N28.ae_signedJump_nonpos_of_shift hadm h.levy_Ioi hcp hη
  have hdrift := shifted_driver_tendsto_atTop_local hadm hcp hη
  filter_upwards [hjump, hdrift] with w hw hd
  have heq := passageAbove_eq_upperPassage (hη.zero w) hx
  have hfin : passageAbove (η w) x < ⊤ := by
    rw [heq]; exact N17.upperPassage_lt_top hd.2
  refine ⟨hfin, ?_⟩
  rw [heq]
  exact N28.eq_at_upperPassage_of_noPosJump (hη.cadlag w) (hη.zero w) hw hx
    (N17.upperPassage_lt_top hd.2)

theorem IsStanding.measure_passageAbove_lt_top (h : IsStanding c ωm ωp) (hcm : cm.IsShiftOf c ωm)
    (hη : IsDriver cm η ζη ν) {x : ℝ} (hx : 0 < x) :
    ν {w | passageAbove (η w) x < ⊤} = ENNReal.ofReal (Real.exp (-(x * (ωp - ωm)))) := by
  obtain ⟨cp, hcp⟩ := h.exists_shift_upper
  obtain ⟨A, mA, μ, Y, l, hy⟩ := exists_driver cp
  let _ := hy.isProbabilityMeasure
  have hh := N4.lintegral_mark_esscher h hcm hcp hη hy
    ((h.ae_eq_at_passageAbove_lower hcm hη hx).mono fun v hv => by
      simpa only [passageAbove_eq_upperPassage (hη.zero v) hx] using hv)
    ((h.ae_eq_at_passageAbove_upper hcp hy hx).mono fun v hv => by
      simpa only [passageAbove_eq_upperPassage (hy.zero v) hx] using hv.1)
    (G := fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one, Measure.restrict_apply_univ, one_mul] at hh
  have hscale : ENNReal.ofReal (Real.exp (-(x * (ωp - ωm)))) *
      ENNReal.ofReal (Real.exp ((ωp - ωm) * x)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm (ωp - ωm) x,
      neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  simp_rw [passageAbove_eq_upperPassage (hη.zero _) hx]
  rw [← one_mul (ν _), ← hscale, mul_assoc, ← hh, mul_one]

theorem IsStanding.exists_lintegral_exp_passageAbove (h : IsStanding c ωm ωp)
    (hcp : cp.IsShiftOf c ωp) (hη : IsDriver cp η ζη ν) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ ϱ : ℝ, ∀ x : ℝ, 0 < x →
      ∫⁻ w, ENNReal.ofReal (Real.exp (θ * (passageAbove (η w) x).toReal)) ∂ν =
        ENNReal.ofReal (Real.exp (x * ϱ)) := by
  obtain ⟨cm, hcm⟩ := h.exists_shift_lower
  obtain ⟨A, mA, μ, Y, l, hy⟩ := exists_driver cm
  let z := (ωm + ωp) / 2
  have hz : z ∈ Ioo ωm ωp := ⟨by dsimp [z]; linarith [h.lt], by dsimp [z]; linarith [h.lt]⟩
  obtain ⟨_, _, hd⟩ := h.isUpperRoot.2.2.2
  have hc : ContinuousAt c.kappaReal ωp := hd.continuousAt
  have hzero : c.kappaReal ωp = 0 := by simp [Characteristics.kappaReal, h.kappa_upper]
  have hev : ∀ᶠ u in 𝓝[<] ωp, c.kappaReal z < c.kappaReal u :=
    (hc.tendsto.eventually (lt_mem_nhds (hzero.symm ▸ N1.kappaReal_neg h hz))).filter_mono nhdsWithin_le_nhds
  have hi : ∀ᶠ u in 𝓝[<] ωp, u ∈ Ioo z ωp := Ioo_mem_nhdsLT hz.2
  obtain ⟨u, hu, hgap⟩ := (hi.and hev).exists
  let q := u - ωm
  let r := z - ωm
  have hr : 0 ≤ r := sub_nonneg.mpr hz.1.le
  have hrq : r ≤ q := sub_le_sub_right hu.1.le _
  have hu' : u ∈ Ioo ωm ωp := ⟨hz.1.trans hu.1, hu.2⟩
  have hq : cm.Psi q = c.kappa u := by rw [hcm _ (hr.trans hrq), sub_add_cancel]
  have hpsir : cm.Psi r = c.kappa z := by rw [hcm _ hr, sub_add_cancel]
  have hqf : cm.Psi q ≠ ⊤ := hq ▸ ne_top_of_lt ((h.kappa_neg u hu').trans_le le_top)
  have hrf : cm.Psi r ≠ ⊤ := hpsir ▸ ne_top_of_lt ((h.kappa_neg z hz).trans_le le_top)
  have hψ : (cm.Psi r).toReal < (cm.Psi q).toReal := by
    rw [hpsir, hq]
    exact hgap
  let θ := -(cm.Psi q).toReal
  have hθ : 0 < θ := by
    rw [show θ = -(cm.Psi q).toReal from rfl, hq]
    exact neg_pos.mpr (N1.kappaReal_neg h hu')
  refine ⟨θ, hθ, ωp - ωm - q, fun x hx => ?_⟩
  have hh : ∀ᵐ v ∂μ, N17.upperPassage x (Y v) < ⊤ →
      Y v (N17.upperPassage x (Y v)).toNNReal = x :=
    (h.ae_eq_at_passageAbove_lower hcm hy hx).mono fun v hv => by
      simpa only [passageAbove_eq_upperPassage (hy.zero v) hx] using hv
  have hf : ∀ᵐ v ∂ν, N17.upperPassage x (η v) < ⊤ :=
    (h.ae_eq_at_passageAbove_upper hcp hη hx).mono fun v hv => by
      simpa only [passageAbove_eq_upperPassage (hη.zero v) hx] using hv.1
  let G (p : ℝ × ℝ≥0∞ × Path) := ENNReal.ofReal (Real.exp (θ * p.2.1.toReal))
  have hG : Measurable G :=
    ((measurable_fst.comp measurable_snd).ennreal_toReal.const_mul θ).exp.ennreal_ofReal
  have he := N4.lintegral_mark_esscher h hcm hcp hy hη hh hf hG
  let E := {v | N17.upperPassage x (Y v) < ⊤}
  let I := ∫⁻ v in E, G (N17.passageMark x (Y v)) ∂μ
  have hi : ENNReal.ofReal (Real.exp (q * x)) * I = 1 := by
    have hn' := N4.lintegral_normalized_passage hy
      (N13.killing_eq_zero_of_shift h.kappa_lower hcm) hr hrq hqf hrf hψ hh
    rw [← hn']
    change (_ * ∫⁻ v in E, G (N17.passageMark x (Y v)) ∂μ) = _
    have hgm : Measurable (fun v => G (N17.passageMark x (Y v))) :=
      hG.comp (N17.measurable_passageMark hy measurable_const)
    rw [← lintegral_const_mul _ hgm]
    apply lintegral_congr
    intro v
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    dsimp [G, N17.passageMark, θ]
    ring
  have hI : I = ENNReal.ofReal (Real.exp (-(q * x))) := by
    have ha : ENNReal.ofReal (Real.exp (-(q * x))) * ENNReal.ofReal (Real.exp (q * x)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one]
    rw [← one_mul I, ← ha, mul_assoc, hi, mul_one]
  simp_rw [passageAbove_eq_upperPassage (hη.zero _) hx]
  change (∫⁻ v, G (N17.passageMark x (η v)) ∂ν) = _
  rw [he, show (∫⁻ v in {v | N17.upperPassage x (Y v) < ⊤}, G (N17.passageMark x (Y v)) ∂μ) = I
    from rfl, hI, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

theorem IsStanding.map_prePassage_restart (h : IsStanding c ωm ωp) (hcm : cm.IsShiftOf c ωm)
    (hη : IsDriver cm η ζη ν) {x : ℝ} (hx : 0 < x) :
    let E := {w | passageAbove (η w) x < ⊤}
    (ν.restrict E).map (fun w => (prePassage (η w) x,
        fun t : ℝ≥0 => η w ((passageAbove (η w) x).toNNReal + t) - x)) =
      ((ν.restrict E).map fun w => prePassage (η w) x).prod (ν.map η) := by
  intro E
  classical
  let _ : IsProbabilityMeasure ν := hη.isProbabilityMeasure
  let P (w : Ω) : Path := prePassage (η w) x
  let Q (w : Ω) : Path := fun t => η w (min t (passageAbove (η w) x).toNNReal)
  let F (w : Ω) : Path := futurePath (η w) (passageAbove (η w) x).toNNReal
  let R (w : Ω) : Path := fun t : ℝ≥0 => η w ((passageAbove (η w) x).toNNReal + t) - x
  have hEm : MeasurableSet E := by
    have he : E = {w | N17.upperPassage x (η w) < ⊤} := by
      ext w; simp only [E, mem_ofPred_eq, passageAbove_eq_upperPassage (hη.zero w) hx]
    rw [he]
    exact measurableSet_lt (measurable_upperPassage measurable_const hη.measurable hη.cadlag)
      measurable_const
  have h1 : ∀ᵐ w ∂ν.restrict E,
      passageAbove (η w) x < ⊤ → η w (passageAbove (η w) x).toNNReal = x :=
    (h.ae_eq_at_passageAbove_lower hcm hη hx).filter_mono (ae_mono Measure.restrict_le_self)
  have hP : P =ᵐ[ν.restrict E] Q := by
    filter_upwards [ae_restrict_mem hEm, h1] with w hwE hwEq
    have hwEq' : η w (passageAbove (η w) x).toNNReal = x := hwEq hwE
    have hτ : passageAbove (η w) x ≠ ⊤ := hwE.ne
    funext t
    simp only [P, Q, prePassage]
    split_ifs with ht
    · have hle : t ≤ (passageAbove (η w) x).toNNReal := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hτ]; exact ht.le
      rw [min_eq_left hle]
    · have hge : (passageAbove (η w) x).toNNReal ≤ t := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hτ]; exact le_of_not_gt ht
      rw [min_eq_right hge, hwEq']
  have hR : R =ᵐ[ν.restrict E] F := by
    filter_upwards [ae_restrict_mem hEm, h1] with w hwE hwEq
    have hwEq' : η w (passageAbove (η w) x).toNNReal = x := hwEq hwE
    funext t
    simp only [R, F, futurePath, hwEq']
  have hpair : (fun w => (P w, R w)) =ᵐ[ν.restrict E] (fun w => (Q w, F w)) := by
    filter_upwards [hP, hR] with w hw1 hw2
    simp only [hw1, hw2]
  rw [Measure.map_congr hpair, Measure.map_congr hP]
  have hQm : Measurable Q := by
    have hQeq : Q = fun w t => η w (min t ((N17.upperPassage x (η w))).toNNReal) := by
      funext w t; simp only [Q, passageAbove_eq_upperPassage (hη.zero w) hx]
    rw [hQeq]
    apply measurable_pi_iff.mpr
    intro t
    exact DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hη).prodMk
      ((measurable_const : Measurable fun _ : Ω => t).min
        (ENNReal.measurable_toNNReal.comp
          (measurable_upperPassage (a := fun _ : Ω => x) measurable_const
            hη.measurable hη.cadlag))))
  have hFm : Measurable F := by
    have hFeq : F = fun w => futurePath (η w) (N17.upperPassage x (η w)).toNNReal := by
      funext w; simp only [F, passageAbove_eq_upperPassage (hη.zero w) hx]
    rw [hFeq]
    apply measurable_pi_iff.mpr
    intro s
    have hT := ENNReal.measurable_toNNReal.comp
      (measurable_upperPassage (a := fun _ : Ω => x) measurable_const hη.measurable hη.cadlag)
    exact (DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hη).prodMk
        (hT.add_const s))).sub
      (DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hη).prodMk hT))
  have hkill : cm.killing = 0 := N13.killing_eq_zero_of_shift h.kappa_lower hcm
  apply Measure.ext_prod
  intro U V hU hV
  have hAss := measure_passagePath_inter_future hη hkill hx hU hV
  rw [Measure.map_apply (hQm.prodMk hFm) (hU.prod hV),
    Measure.restrict_apply ((hQm.prodMk hFm) (hU.prod hV)),
    Measure.prod_prod, Measure.map_apply hQm hU, Measure.restrict_apply (hQm hU),
    Measure.map_apply (measurable_pi_iff.mpr hη.measurable) hV]
  rw [Set.mk_preimage_prod]
  rw [show ν (Q ⁻¹' U ∩ F ⁻¹' V ∩ E) = ν (E ∩ Q ⁻¹' U ∩ F ⁻¹' V) by
    congr 1; ext w; simp only [mem_inter_iff]; tauto]
  rw [show ν (Q ⁻¹' U ∩ E) = ν (E ∩ Q ⁻¹' U) by
    congr 1; ext w; simp only [mem_inter_iff]; tauto]
  exact hAss

theorem IsStanding.map_prePassage_upper (h : IsStanding c ωm ωp) (hcm : cm.IsShiftOf c ωm)
    (hcp : cp.IsShiftOf c ωp) {Ω' : Type*} [MeasurableSpace Ω'] {ν' : Measure Ω'}
    {η' : Ω' → Path} {ζη' : Ω' → ℝ≥0∞} (hη : IsDriver cm η ζη ν) (hη' : IsDriver cp η' ζη' ν')
    {x : ℝ} (hx : 0 < x) :
    ν'.map (fun w => prePassage (η' w) x) =
      ENNReal.ofReal (Real.exp (x * (ωp - ωm))) •
        (ν.restrict {w | passageAbove (η w) x < ⊤}).map (fun w => prePassage (η w) x) := by
  classical
  let M := N17.passageMark x
  let E := {v | N17.upperPassage x (η v) < ⊤}
  let P (p : ℝ × ℝ≥0∞ × Path) : Path := fun t =>
    if (t : ℝ≥0∞) < p.2.1 then p.2.2 t else x
  have hP : Measurable P := measurable_pi_iff.mpr fun t =>
    ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)).ite
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)) measurable_const
  have he (y : Path) (hy : y 0 = 0) (hv : N17.upperPassage x y < ⊤) :
      P (M y) = prePassage y x := by
    funext t
    change (if (t : ℝ≥0∞) < N17.upperPassage x y then
      y (min t (N17.upperPassage x y).toNNReal) else x) = _
    rw [prePassage, passageAbove_eq_upperPassage hy hx]
    split_ifs with ht
    · rw [min_eq_left (ENNReal.coe_le_coe.mp
        (ht.le.trans_eq (ENNReal.coe_toNNReal hv.ne).symm))]
    · rfl
  have hhit := (h.ae_eq_at_passageAbove_lower hcm hη hx).mono fun v hv => by
    simpa only [passageAbove_eq_upperPassage (hη.zero v) hx] using hv
  have hfinite := (h.ae_eq_at_passageAbove_upper hcp hη' hx).mono fun v hv => by
    simpa only [passageAbove_eq_upperPassage (hη'.zero v) hx] using hv.1
  have hEm : MeasurableSet E := measurableSet_lt
    (measurable_upperPassage (a := fun _ : Ω => x) measurable_const hη.measurable hη.cadlag)
      measurable_const
  have hE : E = {v | passageAbove (η v) x < ⊤} := by
    ext v
    change N17.upperPassage x (η v) < ⊤ ↔ passageAbove (η v) x < ⊤
    rw [passageAbove_eq_upperPassage (hη.zero v) hx]
  rw [← hE, Measure.map_congr ((ae_restrict_mem hEm).mono fun v hv => (he (η v) (hη.zero v) hv).symm),
    Measure.map_congr (hfinite.mono fun v hv => (he (η' v) (hη'.zero v) hv).symm)]
  ext U hU
  have hm : Measurable (fun v => M (η v)) := N17.measurable_passageMark hη measurable_const
  have hm' : Measurable (fun v => M (η' v)) := N17.measurable_passageMark hη' measurable_const
  have hh := N4.lintegral_mark_esscher h hcm hcp hη hη' hhit hfinite
    (G := (P ⁻¹' U).indicator (fun _ => 1)) (measurable_const.indicator (hP hU))
  change (∫⁻ v, ((fun w => P (M (η' w))) ⁻¹' U).indicator 1 v ∂ν') =
    _ * ∫⁻ v in E, ((fun w => P (M (η w))) ⁻¹' U).indicator 1 v ∂ν at hh
  have hp : Measurable (fun v => P (M (η v))) := hP.comp hm
  have hp' : Measurable (fun v => P (M (η' v))) := hP.comp hm'
  rw [lintegral_indicator_one (hp hU), lintegral_indicator_one (hp' hU)] at hh
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hp' hU,
    Measure.map_apply hp hU, mul_comm x (ωp - ωm)]
  exact hh

end GrowthFragmentationArea
