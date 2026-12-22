/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N15.Scaling
public import Mathlib.Order.Filter.ENNReal
public import GrowthFragmentationArea.Nodes.N17Canonical
public import GrowthFragmentationMartingales.Proofs.S42.EntranceRestart

/-!
# Node N18: scaling helpers for the canonical measure

Pathwise self-similarity of cell systems with a given Eve path, of the splice systems, of the
intrinsic area, and self-similarity of the canonical measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

namespace N18

variable {c cm cp : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {Z η : Ω → Path} {l : Ω → ℝ≥0∞}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Scaling the birth masses at generation `n`. -/
theorem sysGenSum_scaleSys (α : ℝ) {b : ℝ} (hb : 0 < b) (q : ℝ) (n : ℕ) (𝒳 : CellSys) :
    sysGenSum q n (scaleSys α b 𝒳) =
      ENNReal.ofReal (b ^ q) * sysGenSum q n 𝒳 := by
  classical
  unfold sysGenSum
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro u
  have hu : (scaleSys α b 𝒳 u).1 0 = b * (𝒳 u).1 0 := by
    change (toCPath fun s : ℝ≥0 => b * (𝒳 u).1 ((b ^ α).toNNReal * s)).1 0 = _
    have hc : 0 < (b ^ α).toNNReal := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hb α)
    have hmul : IsCadlag fun s : ℝ≥0 => b * (𝒳 u).1 ((b ^ α).toNNReal * s) :=
      isCadlag_mul_comp (𝒳 u).2 hc
    rw [toCPath_val_of_cadlag hmul]
    simp
  rw [hu]
  by_cases hx : 0 < (𝒳 u).1 0
  · have hbx : 0 < b * (𝒳 u).1 0 := mul_pos hb hx
    simp only [hbx, hx, ite_true]
    rw [Real.mul_rpow hb.le hx.le, ENNReal.ofReal_mul (Real.rpow_nonneg hb.le q)]
  · have hbx : ¬ 0 < b * (𝒳 u).1 0 := by
      intro h
      exact hx (pos_of_mul_pos_left (by rwa [mul_comm] at h) hb.le)
    simp [hbx, hx]

/-- Scaling the intrinsic area `sysAreaE`. -/
theorem sysAreaE_scaleSys (α : ℝ) {b : ℝ} (hb : 0 < b) (q : ℝ) (𝒳 : CellSys) :
    sysAreaE q (scaleSys α b 𝒳) =
      ENNReal.ofReal (b ^ q) * sysAreaE q 𝒳 := by
  unfold sysAreaE
  rw [show (fun n => sysGenSum q (n + 1) (scaleSys α b 𝒳)) =
      fun n => ENNReal.ofReal (b ^ q) * sysGenSum q (n + 1) 𝒳 from funext fun n =>
        sysGenSum_scaleSys α hb q (n + 1) 𝒳]
  exact ENNReal.liminf_const_mul_of_ne_zero_of_ne_top
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hb q)) ENNReal.ofReal_ne_top

/-- Scaling the lifetime of the Eve path. -/
theorem pathLifetime_scaleSys (α : ℝ) {b : ℝ} (hb : 0 < b) (𝒳 : CellSys) :
    pathLifetime (scaleSys α b 𝒳 []).1 =
      ENNReal.ofReal (b ^ (-α)) * pathLifetime (𝒳 []).1 := by
  unfold pathLifetime
  have hc : 0 < (b ^ α).toNNReal := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hb α)
  have hval : (scaleSys α b 𝒳 []).1 = fun s : ℝ≥0 => b * (𝒳 []).1 ((b ^ α).toNNReal * s) := by
    unfold scaleSys
    exact toCPath_val_of_cadlag (isCadlag_mul_comp (𝒳 []).2 hc)
  rw [hval]
  let c : ℝ≥0 := (b ^ α).toNNReal
  have hC : ((c⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (b ^ (-α)) := by
    have hcinv : c⁻¹ = (b ^ (-α)).toNNReal := by
      dsimp [c]
      rw [← Real.toNNReal_inv, ← Real.rpow_neg hb.le]
    rw [hcinv]
    exact ENNReal.ofNNReal_toNNReal (b ^ (-α))
  have hCc : ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * (c : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_mul, inv_mul_cancel₀ hc.ne', ENNReal.coe_one]
  have hiff : ∀ t : ℝ≥0, (0 < t ∧ b * (𝒳 []).1 (c * t) = 0) ↔
      (0 < c * t ∧ (𝒳 []).1 (c * t) = 0) := by
    intro t
    constructor
    · rintro ⟨ht, h⟩
      have hf : (𝒳 []).1 (c * t) = 0 := by
        rcases mul_eq_zero.mp h with h | h
        · exact absurd h hb.ne'
        · exact h
      exact ⟨mul_pos hc ht, hf⟩
    · rintro ⟨ht, hf⟩
      exact ⟨pos_of_mul_pos_left (by rwa [mul_comm] at ht) hc.le, by simp [hf]⟩
  have hC0 : ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (inv_ne_zero hc.ne')
  have hCt : ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  -- factor out the constant
  have hfactor (g : ℝ≥0 → ℝ≥0∞) :
      ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * (⨅ (u : ℝ≥0) (_ : 0 < u ∧ (𝒳 []).1 u = 0), g u) =
        ⨅ (u : ℝ≥0) (_ : 0 < u ∧ (𝒳 []).1 u = 0), ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * g u := by
    rw [ENNReal.mul_iInf_of_ne hC0 hCt]
    refine iInf_congr fun u => ?_
    rw [ENNReal.mul_iInf_of_ne hC0 hCt]
  apply le_antisymm
  · -- bound by every `u` with `0 < u` and `f u = 0`
    have hle : (⨅ (t : ℝ≥0) (_ : 0 < t ∧ b * (𝒳 []).1 (c * t) = 0), (t : ℝ≥0∞)) ≤
        ⨅ (u : ℝ≥0) (_ : 0 < u ∧ (𝒳 []).1 u = 0), ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞) := by
      refine le_iInf fun u => le_iInf fun hu => ?_
      have ht : 0 < c⁻¹ * u := mul_pos (inv_pos.mpr hc) hu.1
      have hfu : (𝒳 []).1 (c * (c⁻¹ * u)) = 0 := by
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
        exact hu.2
      have hmem : 0 < c⁻¹ * u ∧ b * (𝒳 []).1 (c * (c⁻¹ * u)) = 0 :=
        ⟨ht, by simp [hfu]⟩
      refine (iInf_le_of_le (c⁻¹ * u) (iInf_le_of_le hmem le_rfl)).trans ?_
      rw [ENNReal.coe_mul]
    refine hle.trans ?_
    rw [← hC, hfactor (fun u => (u : ℝ≥0∞))]
  · -- lower bound: factor out the constant and bound by every `t`
    rw [← hC, hfactor (fun u => (u : ℝ≥0∞))]
    refine le_iInf fun t => le_iInf fun ht => ?_
    have hct : 0 < c * t := mul_pos hc ht.1
    have hf : (𝒳 []).1 (c * t) = 0 := by
      rcases mul_eq_zero.mp ht.2 with h | h
      · exact absurd h hb.ne'
      · exact h
    have hmem : 0 < c * t ∧ (𝒳 []).1 (c * t) = 0 := ⟨hct, hf⟩
    calc
      (⨅ (u : ℝ≥0) (_ : 0 < u ∧ (𝒳 []).1 u = 0), ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * (u : ℝ≥0∞))
          ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * ((c * t : ℝ≥0) : ℝ≥0∞) :=
            iInf_le_of_le (c * t) (iInf_le_of_le hmem le_rfl)
      _ = ((c⁻¹ * (c * t) : ℝ≥0) : ℝ≥0∞) := by simp only [ENNReal.coe_mul]
      _ = (t : ℝ≥0∞) := by
            have : c⁻¹ * (c * t) = t := by
              rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
            rw [this]


/-- Raw scaling of the cell system with an Eve path. -/
theorem cellWithEve_scale (α : ℝ) {b : ℝ} (hb : 0 < b) (e : Path) (y : Ulam → Path)
    (κ : Ulam → ℝ≥0∞) (u : Ulam) :
    cellWithEve α (fun s : ℝ≥0 => b * e ((b ^ α).toNNReal * s)) y κ u =
      fun s : ℝ≥0 => b * cellWithEve α e y κ u ((b ^ α).toNNReal * s) := by
  have hc : 0 < (b ^ α).toNNReal := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hb α)
  induction u with
  | nil => rfl
  | cons j u ih =>
    rw [cellWithEve, ih, (N28.negJumpTime_scale (cellWithEve α e y κ u) hb hc j).2]
    funext s
    exact N28.cellProcess_scale α hb _ _ _ s

/-- Scaling a cell system with a cadlag Eve path. -/
theorem sysWithEve_scale (α : ℝ) {b : ℝ} (hb : 0 < b) (e : Path) (y : Ulam → Path)
    (κ : Ulam → ℝ≥0∞)
    (hc : ∀ u, IsCadlag (cellWithEve α e y κ u)) :
    scaleSys α b (sysWithEve α e y κ) =
      sysWithEve α (fun s : ℝ≥0 => b * e ((b ^ α).toNNReal * s)) y κ := by
  have hcc : 0 < (b ^ α).toNNReal := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hb α)
  funext u
  apply Subtype.ext
  have hL : (scaleSys α b (sysWithEve α e y κ) u).1 =
      fun s : ℝ≥0 => b * cellWithEve α e y κ u ((b ^ α).toNNReal * s) := by
    unfold scaleSys sysWithEve
    rw [toCPath_val_of_cadlag (hc u)]
    exact toCPath_val_of_cadlag (isCadlag_mul_comp (hc u) hcc)
  have hR : (sysWithEve α (fun s : ℝ≥0 => b * e ((b ^ α).toNNReal * s)) y κ u).1 =
      cellWithEve α (fun s : ℝ≥0 => b * e ((b ^ α).toNNReal * s)) y κ u := by
    unfold sysWithEve
    apply toCPath_val_of_cadlag
    rw [cellWithEve_scale α hb]
    exact isCadlag_mul_comp (hc u) hcc
  rw [hL, hR, cellWithEve_scale α hb]

/-- Scaling of the concatenation of two paths. -/
theorem concatAt_scale (α : ℝ) {b : ℝ} (hb : 0 < b) (f g : Path) (t : ℝ≥0) :
    (fun s : ℝ≥0 => b * concatAt f t g ((b ^ α).toNNReal * s)) =
      concatAt (fun s : ℝ≥0 => b * f ((b ^ α).toNNReal * s))
        (t * ((b ^ α).toNNReal)⁻¹)
        (fun s : ℝ≥0 => b * g ((b ^ α).toNNReal * s)) := by
  have hc : 0 < (b ^ α).toNNReal := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hb α)
  funext s
  let c : ℝ≥0 := (b ^ α).toNNReal
  change b * (if c * s < t then f (c * s) else g (c * s - t)) =
    (if s < t * c⁻¹ then b * f (c * s) else b * g (c * (s - t * c⁻¹)))
  by_cases hs : s < t * c⁻¹
  · have hcs : c * s < t := by
      have : c * (t * c⁻¹) = t := by
        rw [← mul_assoc, mul_comm c t, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
      simpa [c] using (mul_lt_mul_of_pos_left hs hc).trans_eq this
    rw [ite_eq_left hs, ite_eq_left hcs]
  · have hcs : ¬ c * s < t := by
      intro h
      apply hs
      have hmul := mul_lt_mul_of_pos_left h (inv_pos.mpr hc)
      have h1 : c⁻¹ * (c * s) = s := by
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      have h2 : c⁻¹ * t = t * c⁻¹ := mul_comm _ _
      rwa [h1, h2] at hmul
    have hct : c * (t * c⁻¹) = t := by
      rw [← mul_assoc, mul_comm c t, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
    have hsub : c * (s - t * c⁻¹) = c * s - t := by
      rw [mul_tsub, hct]
    rw [ite_eq_right hs, ite_eq_right hcs, hsub]

/-- Scaling of the splice system at time `t`. -/
theorem spliceSystem_scale_ae
    (h : IsStanding c ωm ωp) (hm : cm.IsShiftOf c ωm) (hcp : cp.IsShiftOf c ωp) (hα : α < 0)
    (hZ : IsEntranceLaw cp α Z μ) (hη : IsDriver cm η l μ)
    (hξ : IsCellDriving c ξ ζ μ) {t : ℝ≥0} (ht : 0 < t) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ w ∂μ, scaleSys α b (N17.spliceSystem α t Z η l ξ ζ w) =
      N17.spliceSystem α (t * ((b ^ α).toNNReal)⁻¹)
        (fun (w : Ω) (s : ℝ≥0) => b * Z w ((b ^ α).toNNReal * s)) η l ξ ζ w := by
  have hcc : 0 < (b ^ α).toNNReal := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hb α)
  -- a.e. cadlag Eve path and cells for the splice
  have hcad := N17.ae_splice_cadlag h hm hcp hα hZ hη ht
  have hcellsall := N17.ae_sysWithEve_cadlag h hξ α
  filter_upwards [hcad, hcellsall] with w hw hwu
  have hcells : ∀ u, IsCadlag (cellWithEve α
      (concatAt (Z w) t (cellProcess α (Z w t) (η w) (l w))) (ξ w) (ζ w) u) :=
    fun u => hwu _ hw u
  let e := concatAt (Z w) t (cellProcess α (Z w t) (η w) (l w))
  have hsys := sysWithEve_scale α hb e (ξ w) (ζ w) hcells
  change scaleSys α b (sysWithEve α e (ξ w) (ζ w)) = _
  rw [hsys]
  congr 1
  funext s
  have hct : (b ^ α).toNNReal * (t * ((b ^ α).toNNReal)⁻¹) = t := by
    rw [← mul_assoc, mul_comm ((b ^ α).toNNReal) t,
      mul_assoc, mul_inv_cancel₀ hcc.ne', mul_one]
  have hZt : (fun s : ℝ≥0 => b * Z w ((b ^ α).toNNReal * s)) (t * ((b ^ α).toNNReal)⁻¹) =
      b * Z w t := by
    simp only
    rw [hct]
  have hcP : cellProcess α ((fun s : ℝ≥0 => b * Z w ((b ^ α).toNNReal * s))
        (t * ((b ^ α).toNNReal)⁻¹)) (η w) (l w) =
      fun r : ℝ≥0 => b * cellProcess α (Z w t) (η w) (l w) ((b ^ α).toNNReal * r) := by
    rw [hZt]
    funext r
    exact N28.cellProcess_scale α hb (Z w t) (η w) (l w) r
  simpa only [e, hcP] using
    (congrFun (concatAt_scale α hb (Z w) (cellProcess α (Z w t) (η w) (l w)) t) s)


/-- Scaling of the real-valued intrinsic area `sysArea`. -/
theorem sysArea_scaleSys (α : ℝ) {b : ℝ} (hb : 0 < b) (q : ℝ) (𝒳 : CellSys) :
    sysArea q (scaleSys α b 𝒳) = b ^ q * sysArea q 𝒳 := by
  unfold sysArea
  rw [sysAreaE_scaleSys α hb]
  have hbq : ENNReal.ofReal (b ^ q) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_mul]
  simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg hb.le q)]

end N18
end GrowthFragmentationArea
