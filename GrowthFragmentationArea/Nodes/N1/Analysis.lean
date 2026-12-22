/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Defs
public import GrowthFragmentationMartingales.Proofs.Shift.Identity
public import GrowthFragmentationMartingales.Proofs.ExistsShift
public import GrowthFragmentationMartingales.Proofs.S42.SpectralPassage
public import GrowthFragmentationMartingales.Proofs.Jumps.Shift
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Probability.Moments.MGFAnalytic

/-! Analytic and jump-counting bridges for node N1. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N1

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N2Shift
open PlanarMapsGrowthFragmentations.Xi (signedJump jumpTimes)

variable {c : Characteristics} {ωm ωp : ℝ}

lemma largeMoment_eq_zero (h : c.levy (Ioi 0) = 0) (q : ℝ) : largeMoment c q = 0 := by
  unfold largeMoment
  rw [Measure.restrict_eq_zero.mpr, lintegral_zero_measure]
  exact measure_mono_null (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1)) h

lemma kappa_ne_top_of_le (h : IsStanding c ωm ωp) {q : ℝ} (hq : ωm ≤ q) :
    c.kappa q ≠ ⊤ := by
  apply (kappa_ne_top_iff c q).mpr
  refine ⟨by rw [largeMoment_eq_zero h.levy_Ioi]; exact ENNReal.zero_ne_top, ?_⟩
  exact negativeMoment_ne_top_of_kappa_ne_top_of_le (by rw [h.kappa_lower]; exact EReal.zero_ne_top) hq

lemma finite_interval (h : IsStanding c ωm ωp) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Icc ωm (ωp + ε), c.kappa q ≠ ⊤ := by
  obtain ⟨ε, hε, _⟩ := h.finite_beyond
  exact ⟨ε, hε, fun _ hq => kappa_ne_top_of_le h hq.1⟩

lemma smallIntegral_eq_negative (h : c.levy (Ioi 0) = 0) (c0 : c.levy {0} = 0)
    (q : ℝ) :
    (∫ y in Iic 1, smallIntegrand q y ∂c.levy) =
      ∫ y in Iio 0, smallIntegrand q y ∂c.levy := by
  refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := c.levy) (f := smallIntegrand q)
    (s := Iio (0 : ℝ)) (t := Iic (1 : ℝ)) measurableSet_Iic.nullMeasurableSet
    (fun _ hy => hy.le.trans zero_le_one) ?_
  have hnull : c.levy (Iic 1 \ Iio 0) = 0 := by
    apply measure_mono_null (μ := c.levy) (show Iic (1 : ℝ) \ Iio 0 ⊆ {0} ∪ Ioi 0 from ?_)
      (by
        have heq : ({0} : Set ℝ) ∪ Ioi 0 = Ici 0 := by
          ext y
          simp only [mem_union, mem_singleton_iff, mem_Ioi, mem_Ici]
          constructor
          · rintro (rfl | hy)
            · exact le_rfl
            · exact hy.le
          · intro hy
            exact (eq_or_lt_of_le hy).imp_left Eq.symm
        have hIci : c.levy (Ici (0 : ℝ)) = 0 := by
          rw [← heq, measure_union (by simp) measurableSet_Ioi, c0, h, add_zero]
        rw [heq]
        exact hIci)
    intro y hy
    simp only [Set.mem_sdiff, mem_Iic, mem_Iio, not_lt] at hy
    by_cases hy0 : y = 0
    · exact mem_union_left _ hy0
    · exact mem_union_right _ (lt_of_le_of_ne hy.2 (Ne.symm hy0))
  have hae : ∀ᵐ y ∂c.levy, y ∉ Iic (1 : ℝ) \ Iio 0 := by
    apply (ae_iff (μ := c.levy) (p := fun y => y ∉ Iic (1 : ℝ) \ Iio 0)).mpr
    have heq : {y | ¬y ∉ Iic (1 : ℝ) \ Iio 0} = Iic 1 \ Iio 0 := by
      ext y
      simp
    rw [heq]
    exact hnull
  filter_upwards [hae] with y hy hy'
  exact (hy hy').elim

lemma kappaReal_eq (h : IsStanding c ωm ωp) {q : ℝ} (hq : ωm ≤ q) :
    c.kappaReal q = -(c.killing : ℝ) + c.sigmaSq * q ^ 2 / 2 + c.drift * q +
      (∫ y in Iio 0, smallIntegrand q y ∂c.levy) +
        ∫ y in Iio 0, negativePower q y ∂c.levy := by
  have hk := kappa_ne_top_of_le h hq
  have hl : largeMoment c q ≠ ⊤ := by rw [largeMoment_eq_zero h.levy_Ioi]; exact ENNReal.zero_ne_top
  have hn := negativeMoment_ne_top_of_kappa_ne_top_of_le (by rw [h.kappa_lower]; exact EReal.zero_ne_top) hq
  rw [Characteristics.kappaReal, kappa_toReal c q hl hn,
    negativeMoment_toReal_eq_integral c hn, smallIntegral_eq_negative h.levy_Ioi c.levy_zero,
    largeMoment_eq_zero h.levy_Ioi]
  simp only [ENNReal.toReal_zero, add_zero]


/-- Pointwise derivative of the compensated exponential in its exponent. -/
noncomputable def smallDeriv (q y : ℝ) : ℝ := y * Real.exp (q * y) + 1 - Real.exp y

lemma hasDerivAt_smallIntegrand (q y : ℝ) :
    HasDerivAt (fun r => smallIntegrand r y) (smallDeriv q y) q := by
  unfold smallIntegrand smallDeriv
  convert (((hasDerivAt_id q).mul_const y).exp.sub_const 1).add
    ((hasDerivAt_id q).mul_const (1 - Real.exp y)) using 1
  case e'_8 =>
    funext r
    simp only [id_eq, Pi.add_apply, mul_comm]
  case e'_9 =>
    simp only [id_eq]
    ring

lemma norm_smallDeriv_le_far {a q y : ℝ} (ha : 0 < a) (haq : a ≤ q) (hy : y ≤ -1) :
    ‖smallDeriv q y‖ ≤ a⁻¹ + 1 := by
  have hy0 : y ≤ 0 := by linarith
  have hexp : Real.exp (q * y) ≤ Real.exp (a * y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right haq hy0)
  let z := a * (-y)
  have hz : 0 ≤ z := mul_nonneg ha.le (neg_nonneg.mpr hy0)
  have hzbound := Real.mul_exp_neg_le_exp_neg_one z
  have hid : a⁻¹ * (z * Real.exp (-z)) = (-y) * Real.exp (a * y) := by
    dsimp [z]
    rw [show -(a * -y) = a * y by ring]
    field_simp
  have habs : |y| * Real.exp (q * y) ≤ a⁻¹ := by
    rw [abs_of_nonpos hy0, neg_mul]
    calc
      -(y * Real.exp (q * y)) = (-y) * Real.exp (q * y) := by ring
      _ ≤ (-y) * Real.exp (a * y) :=
        mul_le_mul_of_nonneg_left hexp (neg_nonneg.mpr hy0)
      _ = a⁻¹ * (z * Real.exp (-z)) := hid.symm
      _ ≤ a⁻¹ * Real.exp (-1) :=
        mul_le_mul_of_nonneg_left hzbound (inv_nonneg.mpr ha.le)
      _ ≤ a⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha.le)
        exact Real.exp_le_one_iff.mpr (by norm_num)
      _ = a⁻¹ := mul_one _
  rw [show smallDeriv q y = y * Real.exp (q * y) + (1 - Real.exp y) by
    unfold smallDeriv; ring]
  calc
    ‖y * Real.exp (q * y) + (1 - Real.exp y)‖
      ≤ ‖y * Real.exp (q * y)‖ + ‖1 - Real.exp y‖ := norm_add_le _ _
    _ = |y| * Real.exp (q * y) + (1 - Real.exp y) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hy0))]
    _ ≤ a⁻¹ + 1 := by
      have he : 1 - Real.exp y ≤ 1 := by linarith [Real.exp_pos y]
      exact add_le_add habs he

lemma norm_smallDeriv_le_near {b q y : ℝ} (_hb : 0 ≤ b) (hqb : q ≤ b) (hq : 0 ≤ q)
    (hy : y ≤ 0) : ‖smallDeriv q y‖ ≤ (b + 1) * y ^ 2 := by
  have ht : q * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq hy
  have he₀ := Real.add_one_le_exp (q * y)
  have he₁ := Real.exp_le_one_iff.mpr ht
  have henorm : ‖Real.exp (q * y) - 1‖ ≤ ‖q * y‖ := by
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith), Real.norm_eq_abs,
      abs_of_nonpos ht]
    linarith
  have hrewrite : smallDeriv q y = y * (Real.exp (q * y) - 1) -
      (Real.exp y - 1 - y) := by
    unfold smallDeriv
    ring
  rw [hrewrite]
  calc
    ‖y * (Real.exp (q * y) - 1) - (Real.exp y - 1 - y)‖
      ≤ ‖y * (Real.exp (q * y) - 1)‖ + ‖Real.exp y - 1 - y‖ := norm_sub_le _ _
    _ ≤ ‖y‖ * ‖q * y‖ + y ^ 2 := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left henorm (norm_nonneg y))
        (neg_exp_remainder_norm_le hy)
    _ = q * y ^ 2 + y ^ 2 := by
      rw [norm_mul, Real.norm_of_nonneg hq, Real.norm_of_nonpos hy]
      ring
    _ ≤ b * y ^ 2 + y ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hqb (sq_nonneg y)) le_rfl
    _ = (b + 1) * y ^ 2 := by ring

lemma norm_smallDeriv_le {a b q y : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hq : q ∈ Icc a b) (hy : y < 0) :
    ‖smallDeriv q y‖ ≤ (a⁻¹ + 1 + (b + 1)) * min 1 (y ^ 2) := by
  by_cases hy1 : y ≤ -1
  · rw [min_eq_left (by nlinarith : (1 : ℝ) ≤ y ^ 2), mul_one]
    exact (norm_smallDeriv_le_far ha hq.1 hy1).trans (by
      have ha' : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
      linarith)
  · have hy1' : -1 < y := lt_of_not_ge hy1
    rw [min_eq_right (by nlinarith : y ^ 2 ≤ 1)]
    exact (norm_smallDeriv_le_near hb hq.2 (ha.le.trans hq.1) hy.le).trans
      (mul_le_mul_of_nonneg_right (by
        have ha' : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
        linarith) (sq_nonneg y))

lemma hasDerivAt_smallIntegral (c : Characteristics) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun r => ∫ y in Iio 0, smallIntegrand r y ∂c.levy)
      (∫ y in Iio 0, smallDeriv q y ∂c.levy) q := by
  let a := q / 2
  let b := q + 1
  let bound : ℝ → ℝ := fun y => (a⁻¹ + 1 + (b + 1)) * min 1 (y ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hs : Icc a b ∈ 𝓝 q := Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (μ := c.levy.restrict (Iio 0)) (F := fun r y => smallIntegrand r y)
    (F' := smallDeriv) (bound := bound)
    (Eventually.of_forall fun r => (measurable_smallIntegrand r).aestronglyMeasurable.restrict)
    ((integrable_smallIntegrand c hq.le).mono_set (fun _ hy => hy.le.trans zero_le_one))
    (by unfold smallDeriv; fun_prop) ?_ ?_ ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy r hr
    exact norm_smallDeriv_le ha hb hr hy
  · exact ((integrable_min_sq c).const_mul _).restrict
  · filter_upwards [ae_restrict_mem measurableSet_Iio] with y _ r _
    exact hasDerivAt_smallIntegrand r y


/-- Pointwise derivative of the negative-power moment. -/
noncomputable def negativeDeriv (q y : ℝ) : ℝ := jumpMap y * negativePower q y

lemma mem_interior_integrableExpSet_jumpMap (h : IsStanding c ωm ωp) {q : ℝ}
    (hq : ωm < q) :
    q ∈ interior (integrableExpSet jumpMap (c.levy.restrict (Iio 0))) := by
  let a := (ωm + q) / 2
  let b := q + 1
  have hsub : Ioo a b ⊆ integrableExpSet jumpMap (c.levy.restrict (Iio 0)) := by
    intro r hr
    change Integrable (fun y => Real.exp (r * jumpMap y)) (c.levy.restrict (Iio 0))
    apply (integrableOn_negativePower c (q := r) (negativeMoment_ne_top_of_kappa_ne_top_of_le
      (by rw [h.kappa_lower]; exact EReal.zero_ne_top) (by dsimp [a] at hr; linarith [hr.1]))).congr
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    exact (exp_mul_jumpMap hy r).symm
  apply interior_maximal hsub isOpen_Ioo
  exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩

lemma hasDerivAt_negativeIntegral (h : IsStanding c ωm ωp) {q : ℝ} (hq : ωm < q) :
    HasDerivAt (fun r => ∫ y in Iio 0, negativePower r y ∂c.levy)
      (∫ y in Iio 0, negativeDeriv q y ∂c.levy) q := by
  have hd := hasDerivAt_integral_pow_mul_exp_real
    (mem_interior_integrableExpSet_jumpMap h hq) 0
  simp only [pow_zero, one_mul, zero_add, pow_one] at hd
  have he (r : ℝ) :
      (∫ y, Real.exp (r * jumpMap y) ∂c.levy.restrict (Iio 0)) =
        ∫ y in Iio 0, negativePower r y ∂c.levy := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    exact exp_mul_jumpMap hy r
  have hed :
      (∫ y, jumpMap y * Real.exp (q * jumpMap y) ∂c.levy.restrict (Iio 0)) =
        ∫ y in Iio 0, negativeDeriv q y ∂c.levy := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    rw [exp_mul_jumpMap hy q]
    rfl
  rw [show (fun r => ∫ y, Real.exp (r * jumpMap y) ∂c.levy.restrict (Iio 0)) =
      (fun r => ∫ y in Iio 0, negativePower r y ∂c.levy) from funext he, hed] at hd
  exact hd

lemma hasDerivAt_kappaReal (h : IsStanding c ωm ωp) {q : ℝ} (hq : ωm < q) :
    ∃ d : ℝ, HasDerivAt c.kappaReal d q := by
  have hq0 : 0 < q := h.pos.trans hq
  obtain ⟨hs, hn⟩ := hasDerivAt_smallIntegral c hq0, hasDerivAt_negativeIntegral h hq
  let d := c.sigmaSq * q + c.drift + (∫ y in Iio 0, smallDeriv q y ∂c.levy) +
    ∫ y in Iio 0, negativeDeriv q y ∂c.levy
  have hp : HasDerivAt
      (fun r => -(c.killing : ℝ) + c.sigmaSq * r ^ 2 / 2 + c.drift * r)
      (c.sigmaSq * q + c.drift) q := by
    convert (((hasDerivAt_const q (-(c.killing : ℝ))).add
      (HasDerivAt.div_const (HasDerivAt.const_mul (c.sigmaSq : ℝ)
        ((hasDerivAt_id q).pow 2)) 2)).add
      ((hasDerivAt_id q).mul_const c.drift)) using 1
    case e'_8 =>
      funext r
      simp only [id_eq, Pi.add_apply, Pi.pow_apply]
      ring
    case e'_9 =>
      simp only [id_eq]
      ring
  refine ⟨d, ?_⟩
  have hd := (hp.add hs).add hn
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hq] with r hr
  exact kappaReal_eq h hr.le


lemma smallIntegrand_convex (y : ℝ) : ConvexOn ℝ univ (fun q => smallIntegrand q y) := by
  refine ⟨convex_univ, ?_⟩
  intro q _ r _ u v hu hv huv
  have he := convexOn_exp.2 (mem_univ (q * y)) (mem_univ (r * y)) hu hv huv
  simp only [smul_eq_mul] at he ⊢
  calc
    Real.exp ((u * q + v * r) * y) - 1 + (u * q + v * r) * (1 - Real.exp y) =
        (Real.exp (u * (q * y) + v * (r * y)) - 1) +
          u * (q * (1 - Real.exp y)) + v * (r * (1 - Real.exp y)) := by ring_nf
    _ ≤ (u * Real.exp (q * y) + v * Real.exp (r * y) - 1) +
          u * (q * (1 - Real.exp y)) + v * (r * (1 - Real.exp y)) := by
      exact add_le_add (add_le_add (sub_le_sub_right he 1) le_rfl) le_rfl
    _ = u * Real.exp (q * y) + v * Real.exp (r * y) - (u + v) +
          u * (q * (1 - Real.exp y)) + v * (r * (1 - Real.exp y)) := by
      nlinarith
    _ = u * (Real.exp (q * y) - 1 + q * (1 - Real.exp y)) +
          v * (Real.exp (r * y) - 1 + r * (1 - Real.exp y)) := by
      nlinarith

lemma negativePower_convex {y : ℝ} (hy : y < 0) :
    ConvexOn ℝ univ (fun q => negativePower q y) := by
  have hp := convexOn_rpow_left (one_sub_exp_pos hy)
  exact hp.congr (fun q _ => rfl)

lemma negativePower_mix_lt {q r u v y : ℝ} (hy : y < 0) (hqr : q ≠ r)
    (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) :
    negativePower (u * q + v * r) y < u * negativePower q y + v * negativePower r y := by
  have hJ : jumpMap y ≠ 0 := (jumpMap_neg hy).ne
  have hne : q * jumpMap y ≠ r * jumpMap y := by
    intro he
    exact hqr (mul_right_cancel₀ hJ he)
  have he := strictConvexOn_exp.2 (mem_univ (q * jumpMap y)) (mem_univ (r * jumpMap y))
    hne hu hv huv
  simp only [smul_eq_mul] at he ⊢
  calc
    negativePower (u * q + v * r) y = Real.exp ((u * q + v * r) * jumpMap y) :=
      (exp_mul_jumpMap hy _).symm
    _ = Real.exp (u * (q * jumpMap y) + v * (r * jumpMap y)) := by ring_nf
    _ < u * Real.exp (q * jumpMap y) + v * Real.exp (r * jumpMap y) := he
    _ = u * negativePower q y + v * negativePower r y := by
      rw [exp_mul_jumpMap hy q, exp_mul_jumpMap hy r]
      rfl

lemma convexOn_smallIntegral (h : IsStanding c ωm ωp) :
    ConvexOn ℝ (Ici ωm) (fun q => ∫ y in Iio 0, smallIntegrand q y ∂c.levy) := by
  apply integral_convexOn_of_integrand_ae (convex_Ici _) ?_ ?_
  · exact ae_of_all _ fun y => (smallIntegrand_convex y).subset (subset_univ _) (convex_Ici _)
  · intro q hq
    exact (integrable_smallIntegrand c (h.pos.le.trans hq)).mono_set
      (fun _ hy => hy.le.trans zero_le_one)

lemma convexOn_negativeIntegral (h : IsStanding c ωm ωp) :
    ConvexOn ℝ (Ici ωm) (fun q => ∫ y in Iio 0, negativePower q y ∂c.levy) := by
  apply integral_convexOn_of_integrand_ae (convex_Ici _) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    exact (negativePower_convex hy).subset (subset_univ _) (convex_Ici _)
  · intro q hq
    exact integrableOn_negativePower c (negativeMoment_ne_top_of_kappa_ne_top_of_le
      (by rw [h.kappa_lower]; exact EReal.zero_ne_top) hq)

lemma convexOn_poly (c : Characteristics) (a : ℝ) :
    ConvexOn ℝ (Ici a) (fun q => -(c.killing : ℝ) + c.sigmaSq * q ^ 2 / 2 + c.drift * q) := by
  refine ⟨convex_Ici _, ?_⟩
  intro q _ r _ u v hu hv huv
  have hvdef : v = 1 - u := by linarith
  rw [hvdef] at *
  simp only [smul_eq_mul]
  have hs : 0 ≤ (c.sigmaSq : ℝ) := c.sigmaSq.coe_nonneg
  have hprod : 0 ≤ u * (1 - u) * (q - r) ^ 2 :=
    mul_nonneg (mul_nonneg hu (by linarith [hv])) (sq_nonneg _)
  have hprod' := mul_nonneg hs hprod
  have hid : (u * q + (1 - u) * r) ^ 2 =
      u * q ^ 2 + (1 - u) * r ^ 2 - u * (1 - u) * (q - r) ^ 2 := by
    ring
  rw [hid]
  nlinarith

lemma convexOn_kappaReal (h : IsStanding c ωm ωp) : ConvexOn ℝ (Ici ωm) c.kappaReal := by
  apply ConvexOn.congr ((convexOn_poly c ωm).add
    ((convexOn_smallIntegral h).add (convexOn_negativeIntegral h)))
  intro q hq
  simpa only [Pi.add_apply, add_assoc] using (kappaReal_eq h hq).symm

lemma strictConvexOn_negativeIntegral (h : IsStanding c ωm ωp) :
    StrictConvexOn ℝ (Ici ωm) (fun q => ∫ y in Iio 0, negativePower q y ∂c.levy) := by
  refine ⟨convex_Ici _, ?_⟩
  intro q hq r hr hqr u v hu hv huv
  simp only [smul_eq_mul]
  have hmix : ωm ≤ u * q + v * r := (convex_Ici ωm) hq hr hu.le hv.le huv
  have hnq := negativeMoment_ne_top_of_kappa_ne_top_of_le
    (by rw [h.kappa_lower]; exact EReal.zero_ne_top) hq
  have hnr := negativeMoment_ne_top_of_kappa_ne_top_of_le
    (by rw [h.kappa_lower]; exact EReal.zero_ne_top) hr
  have hnm := negativeMoment_ne_top_of_kappa_ne_top_of_le
    (by rw [h.kappa_lower]; exact EReal.zero_ne_top) hmix
  have hlint :
      (∫⁻ y in Iio 0, ENNReal.ofReal (negativePower (u * q + v * r) y) ∂c.levy) <
        ∫⁻ y in Iio 0, ENNReal.ofReal
          (u * negativePower q y + v * negativePower r y) ∂c.levy := by
    apply setLIntegral_strict_mono measurableSet_Iio (by rw [h.levy_Iio]; exact ENNReal.top_ne_zero)
      (ENNReal.measurable_ofReal.comp (((measurable_negativePower q).const_mul u).add
        ((measurable_negativePower r).const_mul v)))
      (by simpa only [negativeMoment, negativePower] using hnm)
    apply ae_of_all
    intro y hy
    have hp := negativePower_mix_lt hy hqr hu hv huv
    exact (ENNReal.ofReal_lt_ofReal_iff
      ((negativePower_nonneg hy.le).trans_lt hp)).mpr hp
  have hright :
      (∫⁻ y in Iio 0, ENNReal.ofReal
          (u * negativePower q y + v * negativePower r y) ∂c.levy) =
        ENNReal.ofReal u * negativeMoment c q + ENNReal.ofReal v * negativeMoment c r := by
    calc
      (∫⁻ y in Iio 0, ENNReal.ofReal
          (u * negativePower q y + v * negativePower r y) ∂c.levy) =
          ∫⁻ y in Iio 0, ENNReal.ofReal u * ENNReal.ofReal (negativePower q y) +
            ENNReal.ofReal v * ENNReal.ofReal (negativePower r y) ∂c.levy := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
        rw [ENNReal.ofReal_add (mul_nonneg hu.le (negativePower_nonneg hy.le))
          (mul_nonneg hv.le (negativePower_nonneg hy.le)),
          ENNReal.ofReal_mul hu.le, ENNReal.ofReal_mul hv.le]
      _ = (∫⁻ y in Iio 0, ENNReal.ofReal u * ENNReal.ofReal (negativePower q y) ∂c.levy) +
          ∫⁻ y in Iio 0, ENNReal.ofReal v * ENNReal.ofReal (negativePower r y) ∂c.levy := by
        rw [lintegral_add_left']
        exact (ENNReal.measurable_ofReal.comp (measurable_negativePower q)).const_mul _ |>.aemeasurable
      _ = ENNReal.ofReal u * (∫⁻ y in Iio 0, ENNReal.ofReal (negativePower q y) ∂c.levy) +
          ENNReal.ofReal v * (∫⁻ y in Iio 0, ENNReal.ofReal (negativePower r y) ∂c.levy) := by
        rw [lintegral_const_mul (f := fun y => ENNReal.ofReal (negativePower q y)) _
          (ENNReal.measurable_ofReal.comp (measurable_negativePower q)),
          lintegral_const_mul (f := fun y => ENNReal.ofReal (negativePower r y)) _
          (ENNReal.measurable_ofReal.comp (measurable_negativePower r))]
      _ = ENNReal.ofReal u * negativeMoment c q + ENNReal.ofReal v * negativeMoment c r := rfl
  have hleft : (∫⁻ y in Iio 0, ENNReal.ofReal (negativePower (u * q + v * r) y) ∂c.levy) =
      negativeMoment c (u * q + v * r) := rfl
  rw [hleft, ← ofReal_integral_negativePower c hnm, hright,
    ← ofReal_integral_negativePower c hnq, ← ofReal_integral_negativePower c hnr,
    ← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_mul hv.le,
    ← ENNReal.ofReal_add (mul_nonneg hu.le (integral_nonneg_of_ae
      ((ae_restrict_mem measurableSet_Iio).mono fun _ hy => negativePower_nonneg hy.le)))
      (mul_nonneg hv.le (integral_nonneg_of_ae
        ((ae_restrict_mem measurableSet_Iio).mono fun _ hy => negativePower_nonneg hy.le)))] at hlint
  have hpos : 0 < u * (∫ y in Iio 0, negativePower q y ∂c.levy) +
      v * (∫ y in Iio 0, negativePower r y ∂c.levy) := by
    apply ENNReal.ofReal_pos.mp
    exact bot_le.trans_lt hlint
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hlint

lemma strictConvexOn_kappaReal (h : IsStanding c ωm ωp) :
    StrictConvexOn ℝ (Ici ωm) c.kappaReal := by
  apply StrictConvexOn.congr (((convexOn_poly c ωm).add (convexOn_smallIntegral h)).add_strictConvexOn
    (strictConvexOn_negativeIntegral h))
  intro q hq
  simpa only [Pi.add_apply, add_assoc] using (kappaReal_eq h hq).symm


lemma kappaReal_of_eq_zero {q : ℝ} (hq : c.kappa q = 0) : c.kappaReal q = 0 := by
  simp [Characteristics.kappaReal, hq]

lemma kappaReal_neg (h : IsStanding c ωm ωp) {q : ℝ} (hq : q ∈ Ioo ωm ωp) :
    c.kappaReal q < 0 := by
  let u := (ωp - q) / (ωp - ωm)
  let v := (q - ωm) / (ωp - ωm)
  have hd : 0 < ωp - ωm := sub_pos.mpr h.lt
  have hu : 0 < u := div_pos (sub_pos.mpr hq.2) hd
  have hv : 0 < v := div_pos (sub_pos.mpr hq.1) hd
  have huv : u + v = 1 := by
    dsimp [u, v]
    field_simp
    ring
  have hmix : u * ωm + v * ωp = q := by
    dsimp [u, v]
    field_simp
    ring
  have hs := (strictConvexOn_kappaReal h).2 (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr h.lt.le) h.lt.ne hu hv huv
  simp only [smul_eq_mul, hmix, kappaReal_of_eq_zero h.kappa_lower,
    kappaReal_of_eq_zero h.kappa_upper, mul_zero, add_zero] at hs
  exact hs

lemma upper_hasDerivAt_pos (h : IsStanding c ωm ωp) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt c.kappaReal d ωp := by
  let q := (ωm + ωp) / 2
  have hq : q ∈ Ioo ωm ωp := by dsimp [q]; constructor <;> linarith [h.lt]
  obtain ⟨d, hd⟩ := hasDerivAt_kappaReal h (show ωm < ωp from h.lt)
  refine ⟨d, ?_, hd⟩
  have hs := (strictConvexOn_kappaReal h).slope_lt_of_hasDerivAt
    (mem_Ici.mpr hq.1.le) (mem_Ici.mpr h.lt.le) hq.2 hd
  have hspos : 0 < slope c.kappaReal q ωp := by
    have heq : slope c.kappaReal q ωp = -c.kappaReal q / (ωp - q) := by
      rw [slope_def_field, kappaReal_of_eq_zero h.kappa_upper]
      ring
    rw [heq]
    exact div_pos (neg_pos.mpr (kappaReal_neg h hq)) (sub_pos.mpr hq.2)
  exact hspos.trans hs


lemma isClosed_zmultiples (b : ℝ) (hb : b ≠ 0) :
    IsClosed (AddSubgroup.zmultiples b : Set ℝ) := by
  have he : (AddSubgroup.zmultiples b : Set ℝ) =
      (fun x : ℝ => x * b) '' range (fun n : ℤ => (n : ℝ)) := by
    ext x
    simp only [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul,
      mem_image, mem_range, exists_exists_eq_and]
  rw [he]
  exact (Homeomorph.mulRight₀ b hb).isClosedMap _ Real.isClosed_range_intCast

lemma leftLim_mem_zmultiples {y : Path} (hy : IsCadlag y) {b : ℝ} (hb : 0 < b)
    {s : ℝ≥0} (hs : 0 < s) (hgrid : ∀ t, ∃ n : ℤ, y t = n * b) :
    ∃ n : ℤ, Function.leftLim y s = n * b := by
  let G := AddSubgroup.zmultiples b
  have hg (x : ℝ) : x ∈ G ↔ ∃ n : ℤ, x = n * b := by
    simp only [G, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
    exact exists_congr fun _ => eq_comm
  let nodeN1NhdsLT : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  apply (hg _).mp
  apply (isClosed_zmultiples b hb.ne').mem_of_tendsto (hy.tendsto_nhdsLT_leftLim s)
  exact Eventually.of_forall fun t => (hg _).mpr (hgrid t)

lemma smallJumpMass_eq_top (h : IsStanding c ωm ωp) {b : ℝ} (hb : 0 < b) :
    c.levy (Ioo (-b) 0) = ∞ := by
  let a := min 1 (b ^ 2) / 2
  have hm : 0 < min 1 (b ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hb)
  have ha : 0 < a := by dsimp [a]; positivity
  have htail : c.levy (Iic (-b)) < ∞ := by
    apply lt_of_le_of_lt (measure_mono (show Iic (-b) ⊆ {y | a < min 1 (y ^ 2)} from ?_))
      ((integrable_min_sq c).measure_gt_lt_top ha)
    intro y hy
    change y ≤ -b at hy
    change a < min 1 (y ^ 2)
    have hy2 : b ^ 2 ≤ y ^ 2 := by
      rw [sq_le_sq, abs_of_pos hb, abs_of_nonpos (by linarith [hy] : y ≤ 0)]
      simpa only [neg_neg] using neg_le_neg hy
    exact (half_lt_self hm).trans_le (min_le_min le_rfl hy2)
  have hsub : Iic (-b) ⊆ Iio (0 : ℝ) := fun _ hy => hy.trans_lt (neg_neg_of_pos hb)
  have hset : Iio (0 : ℝ) \ Iic (-b) = Ioo (-b) 0 := by
    ext y
    simp only [Set.mem_sdiff, mem_Iio, mem_Iic, mem_Ioo, not_le, and_comm]
  rw [← hset, measure_sdiff hsub measurableSet_Iic.nullMeasurableSet htail.ne,
    h.levy_Iio]
  simp [htail.ne]

lemma ae_smallJumpCount_eq_zero_of_lattice {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    {b : ℝ} (hb : 0 < b)
    (hlat : ∀ᵐ w ∂μ, ∀ t, ∃ n : ℤ, ξ w t = n * b) :
    (fun w => N4.jumpMarkMeasure (N4.driverPath hξ w)
      (Ioc 0 1 ×ˢ Ioo (-b) 0)) =ᵐ[μ] 0 := by
  filter_upwards [hlat] with w hw
  rw [N4.jumpMarkMeasure_apply _ (measurableSet_Ioc.prod measurableSet_Ioo)]
  change _ = (0 : ℝ≥0∞)
  rw [ENNReal.tsum_eq_zero]
  intro s
  apply indicator_of_notMem
  intro hmem
  have hj : signedJump (ξ w) s.1 ∈ Ioo (-b) 0 := hmem.2
  have hl := leftLim_mem_zmultiples (hξ.cadlag w) hb s.2.1 hw
  let G := AddSubgroup.zmultiples b
  have hg (x : ℝ) : x ∈ G ↔ ∃ n : ℤ, x = n * b := by
    simp only [G, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
    exact exists_congr fun _ => eq_comm
  have hG : signedJump (ξ w) s.1 ∈ G := by
    unfold signedJump
    exact sub_mem ((hg _).mpr (hw s.1)) ((hg _).mpr hl)
  obtain ⟨n, hn⟩ := (hg _).mp hG
  have hnlo : (-1 : ℝ) < (n : ℝ) := by
    have ht : (-b) / b < (n : ℝ) := (div_lt_iff₀ hb).mpr (by simpa [hn] using hj.1)
    simpa [hb.ne'] using ht
  have hnhi : (n : ℝ) < 0 := by
    have hp : (n : ℝ) * b < 0 := by rw [← hn]; exact hj.2
    exact (neg_iff_pos_of_mul_neg hp).mpr hb
  have hnlo' : -1 < n := by exact_mod_cast hnlo
  have hnhi' : n < 0 := by exact_mod_cast hnhi
  omega

lemma not_lattice_of_standing (h : IsStanding c ωm ωp) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ) :
    ¬ IsLatticeProcess ξ μ := by
  rintro ⟨b, hb, hlat⟩
  have hz := ae_smallJumpCount_eq_zero_of_lattice hξ hb hlat
  have hzero : (∫⁻ w, N4.jumpMarkMeasure (N4.driverPath hξ w)
      (Ioc 0 1 ×ˢ Ioo (-b) 0) ∂μ) = 0 := lintegral_eq_zero_of_ae_eq_zero hz
  have hmean := N4.mean_jumpMarkMeasure_initial hξ 1 (C := Ioo (-b) 0) measurableSet_Ioo
  have htop : (0 : ℝ≥0∞) = ∞ := by
    calc
      0 = ∫⁻ w, N4.jumpMarkMeasure (N4.driverPath hξ w)
          (Ioc 0 1 ×ˢ Ioo (-b) 0) ∂μ := hzero.symm
      _ = (1 : ℝ≥0) * c.levy (Ioo (-b) 0) := hmean
      _ = ∞ := by rw [smallJumpMass_eq_top h hb]; simp
  exact ENNReal.zero_ne_top htop

end GrowthFragmentationArea.N1
