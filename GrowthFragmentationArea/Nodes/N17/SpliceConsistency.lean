/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N17.EntranceMarkov

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open GrowthFragmentationMartingales

namespace GrowthFragmentationArea.N17

variable {c cm cp : Characteristics} {ωm ωp α : ℝ}

/-- The splice at two consecutive cuts is the splice at the later cut,
with its prefix supplied by the earlier splice. -/
theorem concatAt_assoc (f g k : Path) (t d : ℝ≥0) :
    concatAt f t (concatAt g d k) = concatAt (concatAt f t g) (t + d) k := by
  funext s
  by_cases hs : s < t
  · have hb : s < t + d := hs.trans_le le_self_add
    simp [concatAt, hs, hb]
  · have hle := le_of_not_gt hs
    have hh : s - t < d ↔ s < t + d := by
      simpa only [add_comm d t] using (tsub_lt_iff_right hle : s - t < d ↔ s < d + t)
    simp only [concatAt, hs, ite_false, hh, tsub_tsub]

variable {A M P : Type} [MeasurableSpace A] [MeasurableSpace M] [MeasurableSpace P]
variable {μ : Measure A} {μm : Measure M} {μp : Measure P}
variable {Z : A → Path} {ηm : M → Path} {lm : M → ℝ≥0∞}
variable {ηp : P → Path} {lp : P → ℝ≥0∞}

/-- Compatibility of the Eve splice at positive times, using the entrance
Markov property and the positive-start change of measure. -/
theorem lintegral_entrance_lower_consistent
    (h : IsStanding c ωm ωp) (hm : cm.IsShiftOf c ωm) (hp : cp.IsShiftOf c ωp)
    (hα : α < 0) (hZ : IsEntranceLaw cp α Z μ)
    (hηm : IsDriver cm ηm lm μm) (hηp : IsDriver cp ηp lp μp)
    {t u : ℝ≥0} (ht : 0 < t) (htu : t ≤ u)
    {F : Path → ℝ≥0∞} (hF : Measurable F) :
    let E (v : ℝ≥0) (z : A) (m : M) :=
      concatAt (Z z) v (cellProcess α (Z z v) (ηm m) (lm m))
    let w (x : ℝ) := ENNReal.ofReal (x ^ (-(ωp - ωm)))
    (∫⁻ z, w (Z z t) * ∫⁻ m in {m | 0 < E t z m u}, F (E t z m) ∂μm ∂μ) =
      ∫⁻ z, w (Z z u) * ∫⁻ m, F (E u z m) ∂μm ∂μ := by
  intro E w
  let := hZ.1
  let := hηm.isProbabilityMeasure
  let := hηp.isProbabilityMeasure
  let Q (z : A) (p : P) := concatAt (Z z) t (cellProcess α (Z z t) (ηp p) (lp p))
  let J (f : Path) (m : M) := concatAt f u (cellProcess α (f u) (ηm m) (lm m))
  let H (f : Path) := w (f u) * ∫⁻ m, F (J f m) ∂μm
  have hw : Measurable w := (measurable_id.pow_const _).ennreal_ofReal
  have hJ : Measurable (Function.uncurry J) :=
    measurable_concatAt measurable_fst (measurable_pi_iff.mpr fun _ =>
      N6.measurable_cellProcess_eval ((measurable_pi_apply u).comp measurable_fst)
        ((N4.measurable_driverPath hηm).comp measurable_snd)
        (hηm.measurable_lifetime.comp measurable_snd) measurable_const α)
  have hH : Measurable H := (hw.comp (measurable_pi_apply u)).mul
    ((hF.comp hJ).lintegral_prod_right')
  have hQ : Measurable (Function.uncurry Q) :=
    measurable_concatAt ((measurable_pi_iff.mpr hZ.2.1).comp measurable_fst)
      (measurable_pi_iff.mpr fun _ =>
        N6.measurable_cellProcess_eval ((hZ.2.1 t).comp measurable_fst)
          ((N4.measurable_driverPath hηp).comp measurable_snd)
          (hηp.measurable_lifetime.comp measurable_snd) measurable_const α)
  have hmap := map_entrance_upper_splice h hp hα hηp hZ ht
  have hI : (∫⁻ z, H (Z z) ∂μ) = ∫⁻ z, ∫⁻ p, H (Q z p) ∂μp ∂μ := by
    calc
      _ = ∫⁻ f, H f ∂(μ.map Z) := (lintegral_map hH (measurable_pi_iff.mpr hZ.2.1)).symm
      _ = ∫⁻ f, H f ∂((μ.prod μp).map (Function.uncurry Q)) := congrArg (fun M : Measure Path => ∫⁻ f, H f ∂M) hmap.symm
      _ = _ := (lintegral_map hH hQ).trans (lintegral_prod _ (hH.comp hQ).aemeasurable)
  change _ = ∫⁻ z, H (Z z) ∂μ
  rw [hI]
  apply lintegral_congr_ae
  filter_upwards [ae_pos_of_isEntranceLaw h hp hα hZ ht] with z hz
  let d := u - t
  have hud : t + d = u := add_tsub_cancel_of_le htu
  let G (f : Path) := F (concatAt (Z z) t f)
  have hG : Measurable G := hF.comp (measurable_concatAt measurable_const measurable_id)
  let Y (m : M) := cellProcess α (Z z t) (ηm m) (lm m)
  have hmY := measurable_cellProcess_driver hηm α (Z z t)
  have hS : MeasurableSet {f : Path | 0 < f d} :=
    measurableSet_lt measurable_const (measurable_pi_apply d)
  have h₁ (m : M) : E t z m u = Y m d := by simp [E, concatAt, not_lt.mpr htu, d, Y]
  have h₂ (p : P) : Q z p u = cellProcess α (Z z t) (ηp p) (lp p) d := by
    simp [Q, concatAt, not_lt.mpr htu, d]
  have he (p : P) (m : M) :
      F (J (Q z p) m) = G (concatAt (cellProcess α (Z z t) (ηp p) (lp p)) d
        (cellProcess α (cellProcess α (Z z t) (ηp p) (lp p) d) (ηm m) (lm m))) := by
    dsimp only [G]
    rw [concatAt_assoc, hud]
    dsimp only [J]
    rw [h₂]
  have hsplice := positive_start_splice_lintegral (α := α) h hm hp hηp hηm hz (t := d) G hG
  change _ = w (Z z t) * ∫⁻ f in {f : Path | 0 < f d}, G f ∂(μm.map Y) at hsplice
  rw [setLIntegral_map hS hG hmY] at hsplice
  simp_rw [H, h₂, he, h₁]
  exact hsplice.symm

end GrowthFragmentationArea.N17
