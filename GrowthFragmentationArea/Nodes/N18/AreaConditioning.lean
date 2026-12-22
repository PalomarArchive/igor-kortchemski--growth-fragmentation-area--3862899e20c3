/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N18.Scaling
public import GrowthFragmentationArea.Nodes.N15.Joint
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales

namespace GrowthFragmentationArea.N18

theorem measurable_sysGenSum (q : ℝ) (n : ℕ) : Measurable (sysGenSum q n) := by
  refine Measurable.tsum fun u => ?_
  have h : Measurable (fun X : CellSys => (X u.1).1 0) :=
    (measurable_pi_apply 0).comp (measurable_subtype_coe.comp (measurable_pi_apply u.1))
  exact ((h.pow_const q).ennreal_ofReal).ite (measurableSet_lt measurable_const h) measurable_const

theorem measurable_sysAreaE (q : ℝ) : Measurable (sysAreaE q) :=
  Measurable.liminf fun n => measurable_sysGenSum q (n + 1)

theorem measurable_sysArea (q : ℝ) : Measurable (sysArea q) :=
  ENNReal.measurable_toReal.comp (measurable_sysAreaE q)

theorem measure_area_top_eq_zero {N : Measure CellSys} {q D k : ℝ} (hk : 0 < k)
    (htail : ∀ r : ℝ, 0 < r →
      N {X | ENNReal.ofReal r < sysAreaE q X} = ENNReal.ofReal (D * r ^ (-k))) :
    N {X | sysAreaE q X = ⊤} = 0 := by
  have hl : Tendsto (fun r : ℝ => ENNReal.ofReal (D * r ^ (-k))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_rpow_neg_atTop hk).const_mul D)
  refine le_antisymm (ge_of_tendsto hl ?_) bot_le
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [← htail r hr]
  exact measure_mono fun X hX => by
    change sysAreaE q X = ⊤ at hX
    simp [hX, ENNReal.ofReal_lt_top]

noncomputable def areaNormalization (α q : ℝ) (p : ℝ × CellSys) : CellSys :=
  scaleSys α ((p.1 / sysArea q p.2) ^ (1 / q)) p.2

theorem measurable_areaNormalization (α q : ℝ) : Measurable (areaNormalization α q) :=
  (measurable_scaleSys_param α).comp
    (measurable_snd.prodMk
      ((measurable_fst.div ((measurable_sysArea q).comp measurable_snd)).pow_const _))

theorem sysArea_areaNormalization {α q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    {X : CellSys} (hX : 0 < sysArea q X) :
    sysArea q (areaNormalization α q (r, X)) = r := by
  change sysArea q (scaleSys α ((r / sysArea q X) ^ (1 / q)) X) = r
  rw [sysArea_scaleSys α (Real.rpow_pos_of_pos (div_pos hr hX) _),
    ← Real.rpow_mul (div_pos hr hX).le, one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one,
    div_mul_cancel₀ _ hX.ne']

theorem tail_sysArea {N : Measure CellSys} {q r : ℝ} (hr : 0 < r)
    (htop : N {X | sysAreaE q X = ⊤} = 0) :
    N {X | r < sysArea q X} = N {X | ENNReal.ofReal r < sysAreaE q X} := by
  apply measure_congr
  have h : ∀ᵐ X ∂N, sysAreaE q X ≠ ⊤ := by simpa [ae_iff] using htop
  filter_upwards [h] with X hX
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal hr.le hX).symm

theorem areaConditioning_properties {N : Measure CellSys} {α q D : ℝ} (hq : 0 < q)
    (hD : 0 < D) (htail : N {X | 1 < sysArea q X} = ENNReal.ofReal D) :
    let K : ℝ → Measure CellSys := fun r =>
      (ENNReal.ofReal (1 / D) • N.restrict {X | 1 < sysArea q X}).map
        (fun X => areaNormalization α q (r, X))
    (∀ r : ℝ, 0 < r → IsProbabilityMeasure (K r) ∧ K r {X | sysArea q X ≠ r} = 0) ∧
    (∀ B : Set CellSys, MeasurableSet B → Measurable fun r : Ioi (0 : ℝ) => K r B) := by
  let S := {X | 1 < sysArea q X}
  let P := ENNReal.ofReal (1 / D) • N.restrict S
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_sysArea q)
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [show P = ENNReal.ofReal (1 / D) • N.restrict S from rfl, Measure.smul_apply,
      Measure.restrict_apply_univ, htail]
    change ENNReal.ofReal (1 / D) * ENNReal.ofReal D = 1
    rw [← ENNReal.ofReal_mul (by positivity),
      one_div, inv_mul_cancel₀ hD.ne', ENNReal.ofReal_one]
  let _ := hP
  have hPX : ∀ᵐ X ∂P, 0 < sysArea q X :=
    (Measure.smul_absolutelyContinuous (μ := N.restrict S)).ae_le
      ((ae_restrict_mem hS).mono fun _ hX => zero_lt_one.trans hX)
  have hM (r : ℝ) : Measurable (fun X => areaNormalization α q (r, X)) :=
    (measurable_areaNormalization α q).comp measurable_prodMk_left
  constructor
  · intro r hr
    refine ⟨(Measure.isProbabilityMeasure_map_iff (hM r).aemeasurable).mpr hP, ?_⟩
    change (P.map (fun X => areaNormalization α q (r, X))) ((sysArea q) ⁻¹' {r}ᶜ) = 0
    rw [Measure.map_apply (hM r) ((measurable_sysArea q) (measurableSet_singleton r).compl)]
    apply ae_iff.mp
    exact hPX.mono fun X hX => by simp [sysArea_areaNormalization hq hr hX]
  · intro B hB
    have hF : Measurable (fun p : ℝ × CellSys => B.indicator (fun _ => (1 : ℝ≥0∞))
        (areaNormalization α q p)) :=
      (measurable_const.indicator hB).comp (measurable_areaNormalization α q)
    have he (r : ℝ) : (P.map (fun X => areaNormalization α q (r, X))) B =
        ∫⁻ X, B.indicator (fun _ => (1 : ℝ≥0∞)) (areaNormalization α q (r, X)) ∂P := by
      rw [← lintegral_indicator_one hB]
      exact lintegral_map (measurable_const.indicator hB) (hM r)
    change Measurable (fun r : Ioi (0 : ℝ) => (P.map (fun X => areaNormalization α q (r, X))) B)
    simp_rw [he]
    exact hF.lintegral_prod_right'.comp measurable_subtype_coe

end GrowthFragmentationArea.N18
