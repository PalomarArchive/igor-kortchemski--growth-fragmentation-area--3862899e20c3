/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N18.Scaling

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
open GrowthFragmentationMartingales

namespace GrowthFragmentationArea.N18

theorem scaleSys_mul (α : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (X : CellSys) :
    scaleSys α a (scaleSys α b X) = scaleSys α (a * b) X := by
  have ha' : 0 < (a ^ α).toNNReal := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos ha α)
  have hb' : 0 < (b ^ α).toNNReal := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hb α)
  have hab' : 0 < ((a * b) ^ α).toNNReal :=
    Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (mul_pos ha hb) α)
  funext u
  apply Subtype.ext
  change (toCPath (fun s => a * (scaleSys α b X u).1 ((a ^ α).toNNReal * s))).1 = _
  rw [toCPath_val_of_cadlag (isCadlag_mul_comp (scaleSys α b X u).2 ha')]
  change (fun s => a * (toCPath (fun t => b * (X u).1 ((b ^ α).toNNReal * t))).1
    ((a ^ α).toNNReal * s)) =
      (toCPath (fun s => (a * b) * (X u).1 (((a * b) ^ α).toNNReal * s))).1
  rw [toCPath_val_of_cadlag (isCadlag_mul_comp (X u).2 hb'),
    toCPath_val_of_cadlag (isCadlag_mul_comp (X u).2 hab')]
  funext s
  rw [Real.mul_rpow ha.le hb.le, Real.toNNReal_mul (Real.rpow_nonneg ha.le _),
    mul_assoc]
  simp only
  congr 3
  ac_rfl

theorem scaleSys_one (α : ℝ) (X : CellSys) : scaleSys α 1 X = X := by
  funext u
  apply Subtype.ext
  simpa only [scaleSys, Real.one_rpow, Real.toNNReal_one, one_mul] using
    toCPath_val_of_cadlag (X u).2

noncomputable def scaleEquiv (α : ℝ) {b : ℝ} (hb : 0 < b) : CellSys ≃ᵐ CellSys where
  toFun := scaleSys α b
  invFun := scaleSys α b⁻¹
  left_inv X := by rw [scaleSys_mul α (inv_pos.mpr hb) hb, inv_mul_cancel₀ hb.ne', scaleSys_one]
  right_inv X := by rw [scaleSys_mul α hb (inv_pos.mpr hb), mul_inv_cancel₀ hb.ne', scaleSys_one]
  measurable_toFun := measurable_scaleSys α b
  measurable_invFun := measurable_scaleSys α b⁻¹

variable {c cm cp : Characteristics} {ωm ωp α : ℝ}

theorem canonical_map_scaleSys
    (h : IsStanding c ωm ωp) (hm : cm.IsShiftOf c ωm) (hp : cp.IsShiftOf c ωp)
    (hα : α < 0) {N : Measure CellSys} (hN : IsCanonicalMeasure c cm cp α ωm ωp N)
    {b : ℝ} (hb : 0 < b) :
    N.map (scaleSys α b) = ENNReal.ofReal (b ^ (ωp - ωm)) • N := by
  obtain ⟨Ω, mΩ, μ, Z, η, l, ξ, ζ, hZ, hη, hξ, hI₁, hI₂⟩ :=
    N17.exists_canonical_data h hm hp hα
  let _ := mΩ
  let e := scaleEquiv α hb
  let d := (b ^ α).toNNReal
  let q := ENNReal.ofReal (b ^ (ωp - ωm))
  let S (t : ℝ≥0) := {X : CellSys | (t : ℝ≥0∞) < pathLifetime (X []).1}
  have hd : 0 < d := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hb α)
  have hdinv : ENNReal.ofReal (b ^ (-α)) = (↑d⁻¹ : ℝ≥0∞) := by
    dsimp [d]
    rw [Real.rpow_neg hb.le, ← Real.toNNReal_inv, ENNReal.ofNNReal_toNNReal]
  have hpre (t : ℝ≥0) : e ⁻¹' S t = S (d * t) := by
    ext X
    change (↑t < pathLifetime (scaleSys α b X []).1) ↔ ((d * t : ℝ≥0) : ℝ≥0∞) < pathLifetime (X []).1
    rw [pathLifetime_scaleSys α hb, hdinv, ENNReal.coe_inv hd.ne', ENNReal.coe_mul]
    rw [← ENNReal.mul_lt_mul_iff_right (ENNReal.coe_ne_zero.mpr hd.ne') ENNReal.coe_ne_top
      (b := (t : ℝ≥0∞)) (c := (↑d)⁻¹ * pathLifetime (X []).1), ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hd.ne') ENNReal.coe_ne_top, one_mul]
  let Zb (w : Ω) := N28.dilatePath d b (Z w)
  have hZb : IsEntranceLaw cp α Zb μ := N28.isEntranceLaw_dilatePath hZ hb
  have hmDil : Measurable (N28.dilatePath d b) :=
    measurable_pi_iff.mpr fun _ => measurable_const.mul (measurable_pi_apply _)
  have hIb : IndepFun Zb (fun w => ((η w, l w), (ξ w, ζ w))) μ := hI₁.comp hmDil measurable_id
  have hrest (t : ℝ≥0) (ht : 0 < t) :
      (N.map e).restrict (S t) = (q • N).restrict (S t) := by
    ext B hB
    let G := B.indicator (fun _ : CellSys => (1 : ℝ≥0∞))
    have hG : Measurable G := measurable_const.indicator hB
    have hdt : 0 < d * t := mul_pos hd ht
    rw [e.restrict_map, hpre, Measure.restrict_smul, Measure.smul_apply,
      ← lintegral_indicator_one hB, ← lintegral_indicator_one hB]
    change (∫⁻ X, G X ∂(N.restrict (S (d * t))).map e) = q * ∫⁻ X in S t, G X ∂N
    rw [lintegral_map hG e.measurable]
    change (∫⁻ X in S (d * t), (G ∘ e) X ∂N) = _
    unfold S
    rw [
      hN.2.2 Ω μ Z η l ξ ζ hZ hη hξ hI₁ hI₂ (d * t) hdt (G ∘ e)
        (hG.comp e.measurable),
      hN.2.2 Ω μ Zb η l ξ ζ hZb hη hξ hIb hI₂ t ht G hG]
    have heq : d * t * d⁻¹ = t := by rw [mul_comm d t, mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
    rw [← lintegral_const_mul' q _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    filter_upwards [spliceSystem_scale_ae h hm hp hα hZ hη hξ hdt hb,
      N17.ae_pos_of_isEntranceLaw h hp hα hZ hdt] with w hw hwpos
    change _ = q * (ENNReal.ofReal ((b * Z w (d * t)) ^ (-(ωp - ωm))) * _)
    change scaleSys α b (N17.spliceSystem α (d * t) Z η l ξ ζ w) =
      N17.spliceSystem α (d * t * d⁻¹) Zb η l ξ ζ w at hw
    rw [heq] at hw
    change ENNReal.ofReal (Z w (d * t) ^ (-(ωp - ωm))) *
      G (scaleSys α b (N17.spliceSystem α (d * t) Z η l ξ ζ w)) = _
    rw [hw]
    rw [← mul_assoc, Real.mul_rpow hb.le hwpos.le, ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _),
      ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _), ← Real.rpow_add hb]
    simp [N17.spliceSystem]
  let T (n : ℕ) : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹
  have hT (n : ℕ) : 0 < T n := by dsimp [T]; positivity
  have hsurv : (N.map e).restrict (⋃ n, S (T n)) =
      (q • N).restrict (⋃ n, S (T n)) :=
    Measure.restrict_iUnion_congr.mpr fun n => hrest (T n) (hT n)
  have hUnion : (⋃ n, S (T n)) = {X : CellSys | pathLifetime (X []).1 ≠ 0} := by
    ext X
    simp only [mem_iUnion, mem_ofPred_eq, S]
    constructor
    · rintro ⟨n, ht⟩
      exact (lt_of_le_of_lt zero_le ht).ne'
    · intro hX
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hX
      have hn0 : n ≠ 0 := by
        rintro rfl
        simp at hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      refine ⟨k, ?_⟩
      simpa [T, ENNReal.coe_inv, show ((k + 1 : ℕ) : ℝ≥0) ≠ 0 by positivity] using hn
  have hzero : ∀ᵐ X ∂N, pathLifetime (X []).1 ≠ 0 := by
    simpa [ae_iff] using hN.2.1
  rw [hUnion, Measure.restrict_eq_self_of_ae_mem, Measure.restrict_eq_self_of_ae_mem] at hsurv
  · exact hsurv
  · exact (Measure.smul_absolutelyContinuous (c := q) (μ := N)).ae_le hzero
  · refine e.measurableEmbedding.ae_map_iff.mpr ?_
    filter_upwards [hzero] with X hX
    change pathLifetime (scaleSys α b X []).1 ≠ 0
    rw [pathLifetime_scaleSys α hb]
    exact mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hb _)) hX

end GrowthFragmentationArea.N18
