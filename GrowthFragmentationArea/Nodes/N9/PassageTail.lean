/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N9.RestartLaw
public import GrowthFragmentationArea.Statements.Sections13

/-! # The finite-level tail probability from the stopped law -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N9

open GrowthFragmentationMartingales GrowthFragmentationArea.N7
open GrowthFragmentationMartingales.N17 (upperPassage)

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {c cm cp : Characteristics} {q p α : ℝ} {μ : Measure Ω} {ν : Measure X} {νp : Measure Y}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
  {η : X → Path} {ηp : Y → Path} {ζm : X → ℝ≥0∞} {ζp : Y → ℝ≥0∞}
  {Z : X → Marks} {Zp : Y → Marks}

theorem measurable_totalMarked {x : ℝ} (hx : 0 < x)
    {A : Ω → ℝ} (hm : IsAreaMarked cm μ A η ζm Z ν) :
    Measurable (fun w => (markedSum (expPath (η w)) x (Z w) univ).toReal) := by
  let D := GrowthFragmentationMartingales.N4.driverPath hm.isDriver
  have he (w : X) := driverMarked_eq_markedSum x hx (D w) (Z w)
  convert ((measurable_driverMarked x).comp
    ((GrowthFragmentationMartingales.N4.measurable_driverPath hm.isDriver).prodMk
      hm.measurable_marks)).ennreal_toReal using 1
  funext w
  exact congrArg ENNReal.toReal (he w).symm

theorem aemeasurable_prefixMarked (h : IsStanding c q p) (hcp : cp.IsShiftOf c p)
    {A : Ω → ℝ} (hp : IsAreaMarked cp μ A ηp ζp Zp νp) {x : ℝ} (hx : 0 < x) :
    AEMeasurable (fun w => (markedSum (expPath (ηp w)) q (Zp w)
        (Iio (passageAbove (ηp w) x))).toReal) νp := by
  have hM := ((measurable_driverMarked q).comp
    ((measurable_stoppedDriver.comp (measurable_driverCut hp.isDriver hx)).prodMk
      hp.measurable_marks)).ennreal_toReal
  refine hM.aemeasurable.congr ?_
  filter_upwards [h.ae_eq_at_passageAbove_upper hcp hp.isDriver hx] with w hw
  change (driverMarked q (stoppedDriver (driverCut hp.isDriver x w), Zp w)).toReal = _
  rw [driverMarked_eq_markedSum q h.pos,
    markedSum_before_eq_stopped hp.isDriver hx hw.1 hw.2 (Zp w)]

theorem passage_tail_probability (h32 : Lemma3_2) (h : IsStanding c q p)
    (hcm : cm.IsShiftOf c q) (hcp : cp.IsShiftOf c p) (hξ : IsCellDriving c ξ ζ μ)
    (hm : IsAreaMarked cm μ (fun w => area α 1 q (ξ w) (ζ w)) η ζm Z ν)
    (hp : IsAreaMarked cp μ (fun w => area α 1 q (ξ w) (ζ w)) ηp ζp Zp νp)
    {x : ℝ} (hx : 0 < x) (r : ℝ) :
    let Am (w : X) := (markedSum (expPath (η w)) q (Z w) univ).toReal
    let Ap (w : Y) := (markedSum (expPath (ηp w)) q (Zp w)
      (Iio (passageAbove (ηp w) x))).toReal
    let S (w : X) := pathSup (η w)
    (ν {w | r < Am w}).toReal =
      (ν {w | S w ≤ x}).toReal *
        ((ν {w | r < Am w ∧ S w ≤ x}).toReal / (ν {w | S w ≤ x}).toReal) +
      Real.exp (-(x * (p - q))) *
        ((ν {w | r * Real.exp (-(x * q)) < Am w}).toReal +
          ((νp.prod ν) {v | r - Real.exp (x * q) * Am v.2 < Ap v.1 ∧
            0 ≤ r - Real.exp (x * q) * Am v.2}).toReal) := by
  intro Am Ap S
  let : IsProbabilityMeasure ν := hm.isDriver.isProbabilityMeasure
  let : IsProbabilityMeasure νp := hp.isDriver.isProbabilityMeasure
  let E : Set X := {w | passageAbove (η w) x < ⊤}
  let B : Set X := {w | r < Am w}
  let H : Set X := {w | S w ≤ x}
  let b := Real.exp (x * q)
  have hb : 0 < b := Real.exp_pos _
  let M := νp.prod ν
  let C : Set (Y × X) := {v | r < Ap v.1 + b * Am v.2}
  let Ct : Set (Y × X) := {v | r < b * Am v.2}
  let Ce : Set (Y × X) := {v | r - b * Am v.2 < Ap v.1 ∧ 0 ≤ r - b * Am v.2}
  have hAm : Measurable Am := measurable_totalMarked h.pos hm
  have hAp : AEMeasurable Ap νp := aemeasurable_prefixMarked h hcp hp hx
  have hB : MeasurableSet B := measurableSet_lt measurable_const hAm
  have hH : MeasurableSet H := measurableSet_le
    (measurable_pathSup hm.isDriver.cadlag hm.isDriver.measurable) measurable_const
  have hE : MeasurableSet E := measurableSet_lt (measurable_passageAbove hm.isDriver hx) measurable_const
  have he : E =ᵐ[ν] Hᶜ := by
    filter_upwards [ae_lower_path h hcm hm.isDriver] with w hw
    simp [E, H, S, passageAbove_eq_upperPassage (hm.isDriver.zero w) hx,
      upperPassage_lt_top_iff_lt_sup hw.1]
  have hBE : ν (B ∩ E) = ν E * M C := by
    have hh := h32 c cm cp q p α h hcm hcp Ω μ ξ ζ hξ X ν η ζm Z hm Y νp ηp ζp Zp hp x hx
    change (ν.restrict E).map Am = ν E • M.map (fun v => Ap v.1 + b * Am v.2) at hh
    have hAEM : AEMeasurable (fun v : Y × X => Ap v.1 + b * Am v.2) M :=
      (hAp.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).add
        (hAm.comp measurable_snd |>.const_mul b).aemeasurable
    have heq := congrArg (fun m : Measure ℝ => m (Ioi r)) hh
    rw [Measure.map_apply hAm measurableSet_Ioi, show Am ⁻¹' Ioi r = B from rfl,
      Measure.restrict_apply hB, Measure.smul_apply,
      smul_eq_mul, Measure.map_apply_of_aemeasurable hAEM measurableSet_Ioi] at heq
    exact heq
  have hsplit : ν B = ν (B ∩ H) + ν (B ∩ E) := by
    have hh := measure_inter_add_sdiff (μ := ν) B hH
    have hc : B ∩ E =ᵐ[ν] B \ H := by
      filter_upwards [he] with w hw
      change (w ∈ B ∧ w ∈ E) = (w ∈ B ∧ w ∉ H)
      rw [hw]
      rfl
    rw [measure_congr hc, hh]
  have hCT : MeasurableSet Ct := measurableSet_lt measurable_const
    ((hAm.comp measurable_snd).const_mul b)
  have hCu : C = Ce ∪ Ct := by
    ext v
    change r < Ap v.1 + b * Am v.2 ↔
      (r - b * Am v.2 < Ap v.1 ∧ 0 ≤ r - b * Am v.2) ∨ r < b * Am v.2
    have hAp₀ : 0 ≤ Ap v.1 := ENNReal.toReal_nonneg
    constructor
    · intro hc
      by_cases ht : r < b * Am v.2
      · exact Or.inr ht
      · exact Or.inl ⟨by linarith, by linarith⟩
    · rintro (⟨he', _⟩ | ht) <;> linarith
  have hd : Disjoint Ce Ct := disjoint_left.mpr fun _ he' ht =>
    (sub_nonneg.mp he'.2).not_gt ht
  have hCt : M Ct = ν {w | r * Real.exp (-(x * q)) < Am w} := by
    have heq : Ct = Prod.snd ⁻¹' {w | r * Real.exp (-(x * q)) < Am w} := by
      ext v
      change r < b * Am v.2 ↔ r * Real.exp (-(x * q)) < Am v.2
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hb, mul_comm b]
    rw [heq]
    rw [show Prod.snd ⁻¹' {w | r * Real.exp (-(x * q)) < Am w} =
      (univ : Set Y) ×ˢ {w | r * Real.exp (-(x * q)) < Am w} by ext; simp,
      show M = νp.prod ν from rfl, Measure.prod_prod, measure_univ, one_mul]
  have hEprob := h.measure_passageAbove_lt_top hcm hm.isDriver hx
  have hHpos : 0 < (ν H).toReal := by
    have hlt : Real.exp (-(x * (p - q))) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hx (sub_pos.mpr h.lt)))
    rw [show ν H = _ from measure_le_pathSup h hcm hm.isDriver hx,
      ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hlt.le) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    exact sub_pos.mpr hlt
  change (ν B).toReal = (ν H).toReal * ((ν (B ∩ H)).toReal / (ν H).toReal) + _
  rw [mul_div_cancel₀ _ hHpos.ne', hsplit,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hBE, ENNReal.toReal_mul,
    hCu, measure_union hd hCT, hCt,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    show ν E = ENNReal.ofReal (Real.exp (-(x * (p - q)))) from hEprob,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  ring

end GrowthFragmentationArea.N9
