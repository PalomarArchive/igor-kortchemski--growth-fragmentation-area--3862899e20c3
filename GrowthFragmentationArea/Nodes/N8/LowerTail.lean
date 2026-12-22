/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N5bDecay
public import GrowthFragmentationArea.Nodes.N6SizeBias
public import GrowthFragmentationArea.Nodes.N8.UpperMoments
public import GrowthFragmentationArea.Nodes.N8.TailWindows

/-! The size-biased lower area has the tail moments needed for short-window
estimates. The affine law supplies the scaling inequality for that tail. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N8

open GrowthFragmentationMartingales

theorem lower_area_moment_ne_top {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    {μ : Measure Ω} {c cm : Characteristics} {q r α : ℝ}
    (hc : IsStanding c q r) (hcm : cm.IsShiftOf c q)
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving c ξ ζ μ)
    {ν : Measure S} {f : S → Path} {l : S → ℝ≥0∞} {Z : S → ℕ → ℝ}
    (hf : IsAreaMarked cm μ (fun w => area α 1 q (ξ w) (ζ w)) f l Z ν)
    {s : ℝ} (hs : 0 ≤ s) (hsr : s + 1 < r / q) :
    (∫⁻ w, ENNReal.ofReal ((markedSum (expPath (f w)) q (Z w) univ).toReal) ^ s ∂ν) ≠ ⊤ := by
  let _ := (hξ.isDriver []).isProbabilityMeasure
  let A (w : Ω) := area 0 1 q (ξ w) (ζ w)
  let V (w : S) := (markedSum (expPath (f w)) q (Z w) univ).toReal
  have he : (fun w => area α 1 q (ξ w) (ζ w)) =ᵐ[μ] A :=
    (C67.ae_genLimit_index_eq hξ α 0 1 q).mono fun _ hw => congrArg ENNReal.toReal hw
  have hz : (Measure.infinitePi fun _ : ℕ => μ).map
      (fun w j => area α 1 q (ξ (w j)) (ζ (w j))) =
      (Measure.infinitePi fun _ : ℕ => μ).map (fun w j => A (w j)) := by
    apply Measure.map_congr
    have hc' (j : ℕ) : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => μ),
        area α 1 q (ξ (w j)) (ζ (w j)) = A (w j) := by
      have hh := Measure.infinitePi_map_eval (fun _ : ℕ => μ) j
      exact ae_of_ae_map (measurable_pi_apply j).aemeasurable (by rwa [hh])
    exact (ae_all_iff.mpr hc').mono fun _ h => funext h
  let hf₀ : IsAreaMarked cm μ A f l Z ν := { hf with law_marks := hf.law_marks.trans hz }
  have hV : Measurable V :=
    (measurable_terminal_marks hf.isDriver hf.measurable_marks hc.pos).ennreal_toReal
  have hA : Measurable A := measurable_area hξ
  have hlaw : ν.map V = (μ.withDensity fun w => ENNReal.ofReal (A w)).map A :=
    (N6.map_markedSum_eq_biased_zero theorem1_1_proof hc hcm hξ hf₀).trans
      (N6.biased_eq_map_withDensity_area theorem1_1_proof hc hξ)
  have hF : Measurable (fun z : ℝ => ENNReal.ofReal z ^ s) :=
    ENNReal.measurable_ofReal.pow_const _
  change (∫⁻ w, ENNReal.ofReal (V w) ^ s ∂ν) ≠ ⊤
  rw [← lintegral_map hF hV, hlaw, lintegral_map hF hA,
    lintegral_withDensity_eq_lintegral_mul _ hA.ennreal_ofReal
      (g := fun w => ENNReal.ofReal (A w) ^ s) (hA.ennreal_ofReal.pow_const _)]
  have hprod (w : Ω) : ENNReal.ofReal (A w) * ENNReal.ofReal (A w) ^ s =
      ENNReal.ofReal (A w) ^ (s + 1) := by
    rw [add_comm, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hs, ENNReal.rpow_one]
  simp_rw [Pi.mul_apply, hprod]
  exact area_moment_ne_top hc hξ (by positivity) hsr

/-- The passage identity bounds the tail of the unscaled area by the tail at a
larger argument multiplied by the power of their ratio. -/
theorem lower_area_tail_scale (h32 : Lemma3_2)
    {Ω S W : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W]
    {μ : Measure Ω} {c cm cp : Characteristics} {q r α : ℝ}
    (hc : IsStanding c q r) (hcm : cm.IsShiftOf c q) (hcp : cp.IsShiftOf c r)
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving c ξ ζ μ)
    {νm : Measure S} {fm : S → Path} {lm : S → ℝ≥0∞} {Zm : S → ℕ → ℝ}
    (hm : IsAreaMarked cm μ (fun w => area α 1 q (ξ w) (ζ w)) fm lm Zm νm)
    {νp : Measure W} {fp : W → Path} {lp : W → ℝ≥0∞} {Zp : W → ℕ → ℝ}
    (hp : IsAreaMarked cp μ (fun w => area α 1 q (ξ w) (ζ w)) fp lp Zp νp) :
    let V (w : S) := (markedSum (expPath (fm w)) q (Zm w) univ).toReal
    let ρ := νm.map V
    ∀ a b : ℝ, 0 < a → a < b → ρ (Ioi a) ≤ ENNReal.ofReal ((b / a) ^ ((r - q) / q)) * ρ (Ioi b) := by
  intro V ρ a b ha hab
  let d := (r - q) / q
  let x := Real.log (b / a) / q
  have hrat : 1 < b / a := (lt_div_iff₀ ha).mpr (by simpa using hab)
  have hxp : 0 < x := div_pos (Real.log_pos hrat) hc.pos
  have hscale : Real.exp (x * q) = b / a := by
    rw [show x * q = Real.log (b / a) from div_mul_cancel₀ _ hc.pos.ne',
      Real.exp_log (zero_lt_one.trans hrat)]
  let U (w : W) := (markedSum (expPath (fp w)) q (Zp w) (Iio (passageAbove (fp w) x))).toReal
  let E : Set S := {w | passageAbove (fm w) x < ⊤}
  let F (z : W × S) := U z.1 + Real.exp (x * q) * V z.2
  let _ := hm.isDriver.isProbabilityMeasure
  let _ := hp.isDriver.isProbabilityMeasure
  have hV : Measurable V :=
    (measurable_terminal_marks hm.isDriver hm.measurable_marks hc.pos).ennreal_toReal
  have hU : AEMeasurable U νp :=
    (measurable_stopped_marks hp.isDriver hp.measurable_marks hc.pos hxp
      (hc.ae_eq_at_passageAbove_upper hcp hp.isDriver hxp)).ennreal_toReal
  have hF : AEMeasurable F (νp.prod νm) :=
    (hU.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).add
      ((hV.comp measurable_snd).aemeasurable.const_mul _)
  have haρ : ρ (Ioi a) = νm (V ⁻¹' Ioi a) := Measure.map_apply hV measurableSet_Ioi
  have hprod : ρ (Ioi a) ≤ (νp.prod νm).map F (Ioi b) := by
    rw [haρ, Measure.map_apply_of_aemeasurable hF measurableSet_Ioi,
      ← show (νp.prod νm) (univ ×ˢ (V ⁻¹' Ioi a)) = νm (V ⁻¹' Ioi a) by simp]
    apply measure_mono
    intro z hz
    have hv : a < V z.2 := hz.2
    have hmul := mul_lt_mul_of_pos_left hv (Real.exp_pos (x * q))
    rw [show Real.exp (x * q) * a = b by rw [hscale, div_mul_cancel₀ b ha.ne']] at hmul
    exact hmul.trans_le (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  have h32x : (νm.restrict E).map V = νm E • (νp.prod νm).map F :=
    h32 c cm cp q r α hc hcm hcp Ω μ ξ ζ hξ S νm fm lm Zm hm W νp fp lp Zp hp x hxp
  have hrate : νm E = (ENNReal.ofReal ((b / a) ^ d))⁻¹ := by
    change νm {w | passageAbove (fm w) x < ⊤} = _
    rw [hc.measure_passageAbove_lt_top hcm hm.isDriver hxp,
      Real.rpow_def_of_pos (zero_lt_one.trans hrat), ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
      ← Real.exp_neg]
    congr 2
    dsimp [x, d]
    ring
  have hcond : νm E * ρ (Ioi a) ≤ ρ (Ioi b) := by
    refine (mul_le_mul' le_rfl hprod).trans ?_
    change (νm E • (νp.prod νm).map F) (Ioi b) ≤ ρ (Ioi b)
    rw [← h32x]
    exact (Measure.map_mono Measure.restrict_le_self hV) (Ioi b)
  rw [hrate] at hcond
  have hmul := mul_le_mul' (show ENNReal.ofReal ((b / a) ^ d) ≤ _ from le_rfl) hcond
  rwa [ENNReal.mul_inv_cancel_left (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos (zero_lt_one.trans hrat) d)).ne' ENNReal.ofReal_ne_top] at hmul

end GrowthFragmentationArea.N8
