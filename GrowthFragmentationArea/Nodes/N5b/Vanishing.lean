/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Vanishing under a two-factor smoothing bound

A strict first-moment bound propagates a local gap below one to a uniform gap.
Geometric iteration of the smoothing inequality then gives vanishing at infinity.
-/

public section

open MeasureTheory Filter Set Topology

namespace GrowthFragmentationArea.N5b

/-- Two distinct positive support points give a strict bound near frequency zero. -/
lemma exists_local_norm_charFun_lt_one
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hxs : x ∈ ν.support) (hys : y ∈ ν.support) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, 0 < t → t ≤ R → ‖charFun ν t‖ < 1 := by
  have hy : 0 < y := hx.trans hxy
  refine ⟨Real.pi / y, div_pos Real.pi_pos hy, ?_⟩
  intro t ht htR
  let e : ℝ → ℂ := fun z => Complex.exp ((t : ℂ) * z * Complex.I)
  have he : Continuous e := by
    unfold e
    fun_prop
  have hnorm : ∀ᵐ z ∂ν, ‖e z‖ ≤ 1 := by
    filter_upwards with z
    simpa [e, Complex.ofReal_mul] using le_of_eq (Complex.norm_exp_ofReal_mul_I (t * z))
  rcases ae_eq_const_or_norm_integral_lt_of_norm_le_const hnorm with hc | hlt
  · have hs : ν.support ⊆ {z | e z = ⨍ w, e w ∂ν} :=
      ν.support_subset_of_isClosed (isClosed_eq he continuous_const) hc
    have hexp : e x = e y := (hs hxs).trans (hs hys).symm
    have htx : 0 < t * x := mul_pos ht hx
    have htxy : t * x < t * y := mul_lt_mul_of_pos_left hxy ht
    have hty : t * y ≤ Real.pi := (le_div_iff₀ hy).mp htR
    have himx : ((t : ℂ) * x * Complex.I).im = t * x := by simp
    have himy : ((t : ℂ) * y * Complex.I).im = t * y := by simp
    have harg := Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (by rw [himx]; linarith [Real.pi_pos]) (himx ▸ htxy.le.trans hty)
      (by rw [himy]; linarith [Real.pi_pos]) (himy ▸ hty) hexp
    exact (htxy.ne (himx.symm.trans ((congrArg Complex.im harg).trans himy))).elim
  · simpa only [charFun_apply_real, e, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul] using hlt

section Weights

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {G H : Ω → ℝ} {f : ℝ → ℝ}

/-- Positive weights have arbitrarily small probability of falling below a common cutoff. -/
lemma exists_small_weight_cutoff
    (hG : Measurable G) (hH : Measurable H)
    (hGp : ∀ᵐ ω ∂μ, 0 < G ω) (hHp : ∀ᵐ ω ∂μ, 0 < H ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ μ.real {ω | min (G ω) (H ω) < a} < ε := by
  let B : ℝ → Set Ω := fun a => {ω | min (G ω) (H ω) < a}
  have hB : ∀ a, MeasurableSet (B a) := fun _ =>
    measurableSet_lt (hG.min hH) measurable_const
  have hnull : μ (⋂ a > (0 : ℝ), B a) = 0 := by
    apply measure_mono_null (t := {ω | ¬ 0 < min (G ω) (H ω)}) _ (ae_iff.mp ?_)
    · intro ω hω hp
      have hself : min (G ω) (H ω) < min (G ω) (H ω) :=
        mem_iInter.mp (mem_iInter.mp hω (min (G ω) (H ω))) hp
      exact lt_irrefl _ hself
    · filter_upwards [hGp, hHp] with ω hg hh
      exact lt_min hg hh
  have hlim := tendsto_measure_biInter_gt (μ := μ) (s := B) (a := (0 : ℝ))
    (fun a _ => (hB a).nullMeasurableSet)
    (fun _ _ _ hij _ hw => lt_of_lt_of_le hw hij)
    ⟨1, zero_lt_one, measure_ne_top μ _⟩
  rw [hnull] at hlim
  have hreal : Tendsto (fun a => μ.real (B a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  have heps : ∀ᶠ a in 𝓝[>] (0 : ℝ), μ.real (B a) < ε :=
    hreal.eventually (gt_mem_nhds hε)
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have hlt : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  exact (hpos.and (hlt.and heps)).exists

/-- A local gap propagates past the first possible crossing under a strict mean bound. -/
lemma exists_uniform_gap_of_two_factor_bound
    (hG : Measurable G) (hH : Measurable H)
    (hGp : ∀ᵐ ω ∂μ, 0 < G ω) (hHp : ∀ᵐ ω ∂μ, 0 < H ω)
    (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, f t ≤ 1)
    (hsm : ∀ t : ℝ, f t ≤ ∫ ω, f (G ω * t) * f (H ω * t) ∂μ)
    (hcont : Continuous f)
    (hint : Integrable (fun ω => G ω + H ω) μ)
    (hm : (∫ ω, G ω + H ω ∂μ) < 1)
    (hlocal : ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, 0 < t → t ≤ R → f t < 1) :
    ∃ q T : ℝ, 0 < q ∧ q < 1 ∧ 0 < T ∧ ∀ t : ℝ, T ≤ t → f t ≤ q := by
  classical
  obtain ⟨R, hR, hlocal⟩ := hlocal
  let m := ∫ ω, G ω + H ω ∂μ
  obtain ⟨a, ha, ha1, haμ⟩ :=
    exists_small_weight_cutoff hG hH hGp hHp (ε := (1 - m) / 2) (by linarith)
  let B := {ω | min (G ω) (H ω) < a}
  let I := B.indicator (fun _ => (1 : ℝ))
  have hB : MeasurableSet B := measurableSet_lt (hG.min hH) measurable_const
  have hI : Integrable I μ := (integrable_const 1).indicator hB
  have haR : 0 < a * R := mul_pos ha hR
  have haRR : a * R ≤ R := by nlinarith
  obtain ⟨r, hr, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr haRR) hcont.continuousOn
  have hk : m + 2 * μ.real B < 1 := by
    change μ.real B < (1 - m) / 2 at haμ
    linarith
  obtain ⟨q, hq, hq1⟩ := exists_between
    (max_lt (hlocal r (haR.trans_le hr.1) hr.2) hk)
  have hq0 : 0 < q := (hf0 r).trans_lt ((le_max_left _ _).trans_lt hq)
  refine ⟨q, a * R, hq0, hq1, haR, fun t ht => ?_⟩
  by_contra! hqt
  -- A crossing has a least point, which lies beyond the initial compact interval.
  let S := Ici (a * R) ∩ f ⁻¹' Ici q
  have hS : IsClosed S := isClosed_Ici.inter (isClosed_Ici.preimage hcont)
  let s := sInf S
  have hs : IsLeast S s :=
    hS.isLeast_csInf ⟨t, ht, hqt.le⟩ ⟨a * R, fun _ hw => hw.1⟩
  have hsR : R < s := by
    by_contra! h
    exact (not_lt_of_ge hs.1.2) ((hmax ⟨hs.1.1, h⟩).trans_lt
      ((le_max_left _ _).trans_lt hq))
  have hbefore : ∀ u : ℝ, a * R ≤ u → u < s → f u < q := by
    intro u hu hus
    by_contra! hqu
    exact hus.not_ge (hs.2 ⟨hu, hqu⟩)
  have hweight (ω : Ω) (w : ℝ) (hw : 0 ≤ w) (hmin : min (G ω) (H ω) ≤ w) :
      f (w * s) - q ≤ (1 - q) * (w + I ω) := by
    have hI0 : 0 ≤ I ω := indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hwa : w < a
    · have hω : ω ∈ B := hmin.trans_lt hwa
      simp only [I, indicator_of_mem hω]
      nlinarith [hf1 (w * s)]
    · by_cases hw1 : w < 1
      · have hlow : a * R ≤ w * s :=
          mul_le_mul (le_of_not_gt hwa) hsR.le hR.le hw
        have hhigh : w * s < s := mul_lt_of_lt_one_left (hR.trans hsR) hw1
        exact (sub_nonpos.mpr (hbefore _ hlow hhigh).le).trans
          (mul_nonneg (sub_nonneg.mpr hq1.le) (add_nonneg hw hI0))
      · nlinarith [hf1 (w * s), mul_nonneg (sub_nonneg.mpr hq1.le)
          (show 0 ≤ w - 1 + I ω by linarith)]
  have hupper : ∀ᵐ ω ∂μ, f (G ω * s) * f (H ω * s) ≤
      q ^ 2 + (1 - q) * ((G ω + H ω) + 2 * I ω) := by
    filter_upwards [hGp, hHp] with ω hg hh
    let u := f (G ω * s)
    let v := f (H ω * s)
    have hI0 : 0 ≤ I ω := indicator_nonneg (fun _ _ => zero_le_one) _
    have hmul {z w d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hw : 0 ≤ w)
        (hz : z - q ≤ (1 - q) * (w + I ω)) :
        d * (z - q) ≤ (1 - q) * (w + I ω) :=
      (mul_le_mul_of_nonneg_left hz hd0).trans (mul_le_of_le_one_left
        (mul_nonneg (sub_nonneg.mpr hq1.le) (add_nonneg hw hI0)) hd1)
    have hu := hmul (hf0 (H ω * s)) (hf1 (H ω * s)) hg.le
      (hweight ω (G ω) hg.le (min_le_left _ _))
    have hv := hmul hq0.le hq1.le hh.le (hweight ω (H ω) hh.le (min_le_right _ _))
    change v * (u - q) ≤ _ at hu
    change q * (v - q) ≤ _ at hv
    change u * v ≤ _
    linarith only [hu, hv]
  have hsum : Integrable (fun ω => (G ω + H ω) + 2 * I ω) μ :=
    hint.add (hI.const_mul 2)
  have hle := (hsm s).trans (integral_mono_of_nonneg
    (ae_of_all _ fun ω => mul_nonneg (hf0 (G ω * s)) (hf0 (H ω * s)))
    ((integrable_const (q ^ 2)).add (hsum.const_mul (1 - q))) hupper)
  rw [integral_add' (integrable_const _) (hsum.const_mul _), integral_const_mul,
    integral_add hint (hI.const_mul _), integral_const_mul] at hle
  rw [show (∫ ω, I ω ∂μ) = μ.real B from integral_indicator_one hB] at hle
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hle
  change f s ≤ q ^ 2 + (1 - q) * (m + 2 * μ.real B) at hle
  have hsq : f s < q := by
    calc
      f s ≤ q ^ 2 + (1 - q) * (m + 2 * μ.real B) := hle
      _ < q ^ 2 + (1 - q) * q :=
        add_lt_add_right (mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hq)
          (sub_pos.mpr hq1)) _
      _ = q := by ring
  exact hsq.not_ge hs.1.2

/-- Iteration of a uniform gap yields vanishing at positive infinity. -/
lemma tendsto_zero_of_uniform_gap
    (hG : Measurable G) (hH : Measurable H)
    (hGp : ∀ᵐ ω ∂μ, 0 < G ω) (hHp : ∀ᵐ ω ∂μ, 0 < H ω)
    (hf0 : ∀ t, 0 ≤ f t) (hf1 : ∀ t, f t ≤ 1)
    (hsm : ∀ t : ℝ, f t ≤ ∫ ω, f (G ω * t) * f (H ω * t) ∂μ)
    {q T : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hT : 0 < T)
    (hgap : ∀ t : ℝ, T ≤ t → f t ≤ q) :
    Tendsto f atTop (𝓝 0) := by
  classical
  obtain ⟨c, hqc, hc1⟩ := exists_between hq1
  have hc0 := hq0.trans hqc
  have hpow : ∀ n : ℕ, ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ t → f t ≤ c ^ n := by
    intro n
    induction n with
    | zero => exact ⟨1, zero_lt_one, fun t _ => by simpa only [pow_zero] using hf1 t⟩
    | succ n ih =>
      obtain ⟨R, hR, hRbound⟩ := ih
      obtain ⟨b, hb, _, hbμ⟩ := exists_small_weight_cutoff hG hH hGp hHp
        (mul_pos (sub_pos.mpr hqc) (pow_pos hc0 n))
      let B := {ω | min (G ω) (H ω) < b}
      let I := B.indicator (fun _ => (1 : ℝ))
      have hB : MeasurableSet B := measurableSet_lt (hG.min hH) measurable_const
      have hI : Integrable I μ := (integrable_const 1).indicator hB
      refine ⟨max T R / b, div_pos (hT.trans_le (le_max_left _ _)) hb, fun t ht => ?_⟩
      have ht0 : 0 ≤ t := (div_pos (hT.trans_le (le_max_left _ _)) hb).le.trans ht
      have hbt : max T R ≤ b * t := by
        simpa only [mul_comm t b] using (div_le_iff₀ hb).mp ht
      have hupper (ω : Ω) : f (G ω * t) * f (H ω * t) ≤ q * c ^ n + I ω := by
        by_cases hω : ω ∈ B
        · rw [show I ω = 1 from indicator_of_mem hω _]
          have hprod : f (G ω * t) * f (H ω * t) ≤ 1 :=
            (mul_le_of_le_one_left (hf0 _) (hf1 _)).trans (hf1 _)
          exact hprod.trans (le_add_of_nonneg_left (mul_nonneg hq0.le (pow_nonneg hc0.le n)))
        · have hw : b ≤ min (G ω) (H ω) := le_of_not_gt hω
          have hg : T ≤ G ω * t :=
            (le_max_left _ _).trans (hbt.trans
              (mul_le_mul_of_nonneg_right (hw.trans (min_le_left _ _)) ht0))
          have hh : R ≤ H ω * t :=
            (le_max_right _ _).trans (hbt.trans
              (mul_le_mul_of_nonneg_right (hw.trans (min_le_right _ _)) ht0))
          simpa only [I, indicator_of_notMem hω, add_zero] using
            mul_le_mul (hgap _ hg) (hRbound _ hh) (hf0 _) hq0.le
      have hle := (hsm t).trans (integral_mono_of_nonneg
        (ae_of_all _ fun ω => mul_nonneg (hf0 (G ω * t)) (hf0 (H ω * t)))
        ((integrable_const (q * c ^ n)).add hI) (ae_of_all _ hupper))
      rw [integral_add' (integrable_const _) hI] at hle
      rw [show (∫ ω, I ω ∂μ) = μ.real B from integral_indicator_one hB] at hle
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hle
      change f t ≤ q * c ^ n + μ.real B at hle
      change μ.real B < (c - q) * c ^ n at hbμ
      rw [pow_succ]
      linarith only [hle, hbμ]
  refine tendsto_order.mpr ⟨fun ε hε => Eventually.of_forall (fun t => hε.trans_le (hf0 t)), ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).eventually (gt_mem_nhds hε)).exists
  obtain ⟨R, _, hRbound⟩ := hpow n
  exact (eventually_ge_atTop R).mono fun t ht => (hRbound t ht).trans_lt hn

end Weights

end GrowthFragmentationArea.N5b
