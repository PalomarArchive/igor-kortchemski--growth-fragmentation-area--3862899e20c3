/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N6.Basic
public import GrowthFragmentationArea.Nodes.N6.EveSystem
public import GrowthFragmentationMartingales.Proofs.Area.Subcritical
public import GrowthFragmentationMartingales.Proofs.DriverLLN.Basic
public import GrowthFragmentationMartingales.Proofs.T68R.CellPaths

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N6

open GrowthFragmentationMartingales

private def addDrift (c : Characteristics) (b : ℝ) : Characteristics :=
  { c with drift := c.drift + b }

private theorem psi_addDrift (c : Characteristics) (b r : ℝ) :
    (addDrift c b).Psi r = c.Psi r + ((b * r : ℝ) : EReal) := by
  unfold Characteristics.Psi addDrift
  rw [add_right_comm (b := ((∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (r * y) - 1) ∂c.levy : ℝ≥0∞) : EReal)),
    ← EReal.coe_add]
  congr 2
  ring

private theorem isDriver_addDrift {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (h : IsDriver c ξ ζ μ) (b : ℝ) : IsDriver (addDrift c b) (fun w t => ξ w t + b * t) ζ μ := by
  refine ⟨h.isProbabilityMeasure, fun t => (h.measurable t).add_const _, h.measurable_lifetime,
    ?_, fun w => by simp [h.zero], ?_, ?_, ?_, h.lifetime_gt⟩
  · intro w
    have hc : Continuous (fun t : ℝ≥0 => b * (t : ℝ)) := continuous_const.mul NNReal.continuous_coe
    exact (h.cadlag w).add hc.isCadlag
  · intro n t ht
    let d (i : Fin n) : ℝ := b * ((t i.succ : ℝ) - t i.castSucc)
    convert (h.indep n t ht).comp (fun i (z : ℝ) => z + d i) (fun i => measurable_id.add_const (d i)) using 1
    funext i w
    dsimp [d]
    ring
  · intro s t hst r hr hfin
    have he := psi_addDrift c b r
    have hc : c.Psi r ≠ ⊤ := by
      intro hh
      rw [he, hh, EReal.top_add_coe] at hfin
      exact hfin rfl
    simp only [he, EReal.toReal_add hc (N2Shift.psi_ne_bot _ _) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe]
    have hinc (w : Ω) : ξ w t + b * (t : ℝ) - (ξ w s + b * (s : ℝ)) =
        ξ w t - ξ w s + b * ((t : ℝ) - s) := by ring
    simp_rw [hinc, mgf_add_const, h.laplace s t hst r hr hc, ← Real.exp_add]
    change Real.exp _ = Real.exp (((t : ℝ) - s) * ((c.Psi r).toReal + b * r + c.killing))
    congr 1
    ring
  · exact h.indepFun_lifetime.comp measurable_id (measurable_pi_iff.mpr fun t =>
      (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) t).add_const (b * (t : ℝ)))

/-- A strictly negative Laplace exponent separates the path from an affine
upper bound of negative slope, by the maximal inequality after adding drift. -/
theorem ae_driver_linear_decay {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (h : IsDriver c ξ ζ μ) (hk : c.killing = 0) {r : ℝ} (hr : 0 < r) (hneg : c.Psi r < 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᵐ w ∂μ, ζ w = ⊤ ∧ ∃ C : ℝ, ∀ t : ℝ≥0, ξ w t ≤ C - b * t := by
  let b := -(c.Psi r).toReal / (2 * r)
  have hn : (c.Psi r).toReal < 0 := by
    rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal (ne_top_of_lt hneg) (N2Shift.psi_ne_bot _ _),
      EReal.coe_zero]
    exact hneg
  have hb : 0 < b := div_pos (neg_pos.mpr hn) (by positivity)
  have he : (addDrift c b).Psi r = (((c.Psi r).toReal + b * r : ℝ) : EReal) := by
    conv_rhs => rw [EReal.coe_add, EReal.coe_toReal (ne_top_of_lt hneg) (N2Shift.psi_ne_bot _ _)]
    exact psi_addDrift c b r
  have hψ : ((addDrift c b).Psi r).toReal ≤ 0 := by
    rw [he, EReal.toReal_coe]
    have hbr : b * r = -(c.Psi r).toReal / 2 := by dsimp [b]; field_simp
    linarith
  let h' := isDriver_addDrift h b
  let S (w : Ω) := N26.killedExpSup r (fun t => ξ w t + b * t) (ζ w)
  have hs : Measurable S := (N26.measurable_killedExpSup r).comp
    ((N4.measurable_driverPath h').prodMk h'.measurable_lifetime)
  have hi := N26.lintegral_killedExpSup_rpow_le h' hr.le
    (he ▸ EReal.coe_ne_top _) hψ (θ := 1 / 2) (by norm_num)
  have hfin : ∀ᵐ w ∂μ, S w ≠ ⊤ := by
    filter_upwards [ae_lt_top ((hs.pow_const (1 / 2 : ℝ)))
      (hi.trans_lt (lt_top_iff_ne_top.mpr (N26.weakConst_ne_top (by norm_num)))).ne] with w hw
    intro ht
    simp [ht] at hw
  refine ⟨b, hb, ?_⟩
  filter_upwards [hfin, DriverLLN.ae_lifetime_eq_top c ξ ζ μ h hk] with w hw hz
  refine ⟨hz, Real.log (S w).toReal / r, fun t => ?_⟩
  have hle := N26.killedExp_le_killedExpSup (r := t) (q := r) (h'.cadlag w) (ζ w)
  change N26.killedExp r (fun t => ξ w t + b * t) (ζ w) t ≤ S w at hle
  rw [N26.killedExp, hz, ite_eq_left ENNReal.coe_lt_top] at hle
  have hle' := ENNReal.toReal_mono hw hle
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle'
  have hS : 0 < (S w).toReal := (Real.exp_pos _).trans_le hle'
  have hl := Real.strictMonoOn_log.monotoneOn (Set.mem_Ioi.mpr (Real.exp_pos _))
    (Set.mem_Ioi.mpr hS) hle'
  rw [Real.log_exp] at hl
  have := (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hl)
  linarith

theorem ae_driver_tendsto_bot {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (h : IsDriver c ξ ζ μ) (hk : c.killing = 0) {r : ℝ} (hr : 0 < r) (hneg : c.Psi r < 0) :
    ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (ξ w) atTop atBot := by
  obtain ⟨b, hb, hd⟩ := ae_driver_linear_decay h hk hr hneg
  filter_upwards [hd] with w hw
  obtain ⟨hz, C, hC⟩ := hw
  refine ⟨hz, tendsto_atBot_mono hC ?_⟩
  apply tendsto_atBot.2
  intro x
  filter_upwards [eventually_ge_atTop (Real.toNNReal ((C - x) / b))] with t ht
  have he : (C - x) / b ≤ (t : ℝ) := (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr ht)
  have := (div_le_iff₀ hb).mp he
  linarith

/-- The non-Eve paths are càdlàg simultaneously, for any choice of Eve's path. -/
theorem ae_cellWithEve_cadlag {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c : Characteristics} {q p α : ℝ} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsStanding c q p) (hξ : IsCellDriving c ξ ζ μ) :
    ∀ᵐ w ∂μ, ∀ (e : Path) (u : Ulam), u ≠ [] → IsCadlag (cellWithEve α e (ξ w) (ζ w) u) := by
  obtain ⟨r, hr, hneg⟩ := N26.exists_subcritical_power h.isAdmissible.2 h.lt
  have hr₀ : 0 < r := (le_max_left 0 q).trans_lt hr.1
  have hPsi : c.Psi r < 0 := (le_add_of_nonneg_right (a := c.Psi r)
    (EReal.coe_ennreal_nonneg _)).trans_lt hneg
  have hbot := ae_all_iff.mpr fun u => ae_driver_tendsto_bot (hξ.isDriver u) h.killing_eq hr₀ hPsi
  filter_upwards [hbot] with w hw
  intro e u hu
  obtain ⟨j, v, rfl⟩ := List.exists_cons_of_ne_nil hu
  rw [cellWithEve]
  apply T68R.isCadlag_cellProcess_of_unit ((hξ.isDriver (j :: v)).cadlag w) _
    (negJumpSize_nonneg _ _)
  rw [(hw (j :: v)).1]
  have he : SelfSimilarMarkovChains.lamperti (-α) (ξ w (j :: v)) =
      cellProcess α 1 (ξ w (j :: v)) ⊤ := by
    funext t
    simpa only [neg_neg] using P66.lamperti_eq_cellProcess_top (-α) (ξ w (j :: v)) t
  rw [← he]
  exact SelfSimilarMarkovChains.isCadlag_lamperti ((hξ.isDriver (j :: v)).cadlag w) (-α)
    (Or.inl (hw (j :: v)).2)

end GrowthFragmentationArea.N6
