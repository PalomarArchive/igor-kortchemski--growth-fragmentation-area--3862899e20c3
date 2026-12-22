/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N2Area
public import GrowthFragmentationArea.Nodes.N5bDecay
public import GrowthFragmentationArea.Nodes.N6SizeBias
public import GrowthFragmentationArea.Nodes.N6.MarkedLaw
public import GrowthFragmentationMartingales.Proofs.ExistsCellDriving
public import GrowthFragmentationMartingales.Proofs.Driver.Realization
public import GrowthFragmentationMartingales.Proofs.C67.Index
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Node N10: helpers towards Theorem 1.2

Marked drivers for the lower and upper shifted characteristics, the size-biased tail from
`E:tailA` by integration, and the small-o control from Lemma 3.3 (ii).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

namespace N10

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-! ### Marked drivers -/

/-- The marked sum `∑ |Δ₋ e^{η(t)}|^{q} Z_j` is measurable for an area-marked driver. -/
theorem measurable_markedSum_toReal {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {c' : Characteristics} {A : Ω → ℝ} {η : Ω' → Path} {ζ' : Ω' → ℝ≥0∞} {Z : Ω' → ℕ → ℝ}
    (h : IsAreaMarked c' μ A η ζ' Z ν) {q : ℝ} (hq : 0 < q) :
    Measurable fun w => (markedSum (expPath (η w)) q (Z w) univ).toReal := by
  let f : Ω' → (BGW.Skorokhod.DLoc × ℝ≥0∞) × (ℕ → ℝ) :=
    fun w => ((GrowthFragmentationMartingales.N4.driverPath h.isDriver w, ⊤), Z w)
  have hf : Measurable f :=
    (((GrowthFragmentationMartingales.N4.measurable_driverPath h.isDriver).prodMk
      measurable_const).prodMk h.measurable_marks)
  have heq : (fun w => (markedSum (expPath (η w)) q (Z w) univ).toReal) =
      GrowthFragmentationArea.N6.markedObservation q ∘ f := by
    funext w
    rw [Function.comp_apply, GrowthFragmentationArea.N6.markedObservation]
    exact congrArg ENNReal.toReal
      (GrowthFragmentationArea.N6.markedSum_eq_ranked_cell (h.isDriver.cadlag w) hq 0 (Z w))
  rw [heq]
  exact (GrowthFragmentationArea.N6.measurable_markedObservation q).comp hf

/-- Existence of an area-marked driver with prescribed characteristics and marks law. -/
theorem exists_isAreaMarked {c' : Characteristics} {A : Ω → ℝ} (hA : Measurable A)
    [IsProbabilityMeasure μ] :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Measure Ω') (η : Ω' → Path) (ζ' : Ω' → ℝ≥0∞)
      (Z : Ω' → ℕ → ℝ), IsAreaMarked c' μ A η ζ' Z ν := by
  obtain ⟨Ωd, mΩd, μd, ηd, ζd, hηd⟩ := exists_driver c'
  let ν : Measure (Ωd × (ℕ → Ω)) := μd.prod (Measure.infinitePi fun _ : ℕ => μ)
  have : IsProbabilityMeasure μd := hηd.isProbabilityMeasure
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => μ) := inferInstance
  have : IsProbabilityMeasure ν := inferInstance
  let η : Ωd × (ℕ → Ω) → Path := fun p => ηd p.1
  let ζ' : Ωd × (ℕ → Ω) → ℝ≥0∞ := fun p => ζd p.1
  let Z : Ωd × (ℕ → Ω) → ℕ → ℝ := fun p j => A (p.2 j)
  refine ⟨Ωd × (ℕ → Ω), inferInstance, ν, η, ζ', Z, ?_⟩
  have hη : IsDriver c' η ζ' ν := by
    have hf : MeasurePreserving Prod.fst ν μd := measurePreserving_fst
    exact GrowthFragmentationMartingales.N1.driver_comp hf hηd
  have hZmeas : Measurable Z :=
    measurable_pi_iff.mpr fun j => hA.comp ((measurable_pi_apply j).comp measurable_snd)
  have hZlaw : ν.map Z =
      (Measure.infinitePi fun _ : ℕ => μ).map (fun w i => A (w i)) := by
    let g : (ℕ → Ω) → (ℕ → ℝ) := fun w i => A (w i)
    have hg : Measurable g := measurable_pi_iff.mpr fun i => hA.comp (measurable_pi_apply i)
    have hZfun : Z = g ∘ Prod.snd := rfl
    rw [hZfun, (Measure.map_map hg measurable_snd).symm, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hind : IndepFun Z (fun p : Ωd × (ℕ → Ω) => (η p, ζ' p)) ν := by
    have hX : Measurable fun d : Ωd => (ηd d, ζd d) :=
      (Measurable.of_eval hηd.measurable).prodMk hηd.measurable_lifetime
    have hY : Measurable fun w : ℕ → Ω => fun j => A (w j) :=
      measurable_pi_iff.mpr fun j => hA.comp (measurable_pi_apply j)
    exact (indepFun_prod (μ := μd) (ν := Measure.infinitePi fun _ : ℕ => μ) hX hY).symm
  exact ⟨hη, hZmeas, hZlaw, hind⟩

/-- Changing the Lamperti index in the law of the intrinsic area preserves the area law. -/
theorem areaLaw_index_eq (hξ : IsCellDriving c ξ ζ μ) (α' : ℝ) :
    areaLaw α' ωm μ ξ ζ = areaLaw 0 ωm μ ξ ζ := by
  have he : (fun w => area α' 1 ωm (ξ w) (ζ w)) =ᵐ[μ]
      fun w => area 0 1 ωm (ξ w) (ζ w) :=
    (C67.ae_genLimit_index_eq hξ α' 0 1 ωm).mono fun _ hw => congrArg ENNReal.toReal hw
  exact Measure.map_congr he

/-- Changing the Lamperti index leaves the area density unchanged. -/
theorem areaDensity_index_eq (hξ : IsCellDriving c ξ ζ μ) (α' : ℝ) :
    areaDensity α' ωm μ ξ ζ = areaDensity 0 ωm μ ξ ζ :=
  congrArg distDensity (areaLaw_index_eq (μ := μ) hξ α')

/-- Changing the Lamperti index preserves the law of i.i.d. area marks. -/
theorem infinitePi_map_area_index_eq (hξ : IsCellDriving c ξ ζ μ) [IsProbabilityMeasure μ]
    (α' : ℝ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun w j => area α' 1 ωm (ξ (w j)) (ζ (w j))) =
      (Measure.infinitePi fun _ : ℕ => μ).map (fun w j => area 0 1 ωm (ξ (w j)) (ζ (w j))) := by
  have he : (fun w => area α' 1 ωm (ξ w) (ζ w)) =ᵐ[μ]
      fun w => area 0 1 ωm (ξ w) (ζ w) :=
    (C67.ae_genLimit_index_eq hξ α' 0 1 ωm).mono fun _ hw => congrArg ENNReal.toReal hw
  have hh := fun j : ℕ => Measure.infinitePi_map_eval (fun _ : ℕ => μ) j
  have hp (j : ℕ) : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => μ).map (fun w => w j),
      area α' 1 ωm (ξ w) (ζ w) = area 0 1 ωm (ξ w) (ζ w) := by
    rwa [hh]
  exact Measure.map_congr ((ae_all_iff.mpr fun j =>
    ae_of_ae_map (measurable_pi_apply j).aemeasurable (hp j)).mono fun _ fp => funext fp)

/-- Changing the Lamperti index in the area preserves the marked-sum size-biased law. -/
theorem map_markedSum_eq_biased (h11 : Theorem1_1) (h : IsStanding c ωm ωp)
    {cm : Characteristics} (hcm : cm.IsShiftOf c ωm) (hξ : IsCellDriving c ξ ζ μ)
    [IsProbabilityMeasure μ] {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {η : Ω' → Path}
    {ζ' : Ω' → ℝ≥0∞} {Z : Ω' → ℕ → ℝ}
    (hZ : IsAreaMarked cm μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) η ζ' Z ν) :
    ν.map (fun w => (markedSum (expPath (η w)) ωm (Z w) univ).toReal) =
      volume.withDensity fun x => ENNReal.ofReal (x * areaDensity α ωm μ ξ ζ x) := by
  have hZ0 : IsAreaMarked cm μ (fun ω => area 0 1 ωm (ξ ω) (ζ ω)) η ζ' Z ν :=
    { hZ with law_marks := hZ.law_marks.trans (infinitePi_map_area_index_eq hξ α) }
  have hres := N6.map_markedSum_eq_biased_zero h11 h hcm hξ hZ0
  rw [← areaDensity_index_eq (μ := μ) hξ α] at hres
  exact hres

/-! ### Tail integration -/

/-- Integrating a function with power tail `C t^{-p}` gives `C/(p-1) r^{1-p}`. -/
theorem tendsto_integral_Ioi_of_tail_asymptotic {f : ℝ → ℝ} (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) {C p : ℝ} (hp : 1 < p)
    (h : Tendsto (fun r : ℝ => f r / r ^ (-p)) atTop (𝓝 C)) :
    Tendsto (fun r : ℝ => (∫ t in Ioi r, f t) / r ^ (1 - p)) atTop (𝓝 (C / (p - 1))) := by
  have hden : 0 < p - 1 := sub_pos.mpr hp
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨R, hR⟩ := h (ε * (p - 1) / 2) (by positivity)
  refine ⟨max 1 R, fun r hr => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hrr : R ≤ r := (le_max_right _ _).trans hr
  let d := ε * (p - 1) / 2
  have hb : ∀ t ∈ Ioi r, (C - d) * t ^ (-p) ≤ f t ∧ f t ≤ (C + d) * t ^ (-p) := by
    intro t ht
    have ht0 : 0 < t := hr0.trans ht
    have htR : R ≤ t := hrr.trans ht.out.le
    have hdist : |f t / t ^ (-p) - C| < d := by
      simpa [Real.dist_eq, d] using hR t htR
    have hpow : 0 < t ^ (-p) := Real.rpow_pos_of_pos ht0 _
    constructor
    · exact (le_div_iff₀ hpow).mp (le_of_lt (by linarith [(abs_lt.mp hdist).1]))
    · exact (div_le_iff₀ hpow).mp (le_of_lt (by linarith [(abs_lt.mp hdist).2]))
  have hpowint := integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) hr0
  have hi : IntegrableOn f (Ioi r) := by
    refine (hpowint.const_mul (C + d)).mono' hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t)]
    exact (hb t ht).2
  have hpint : ∫ t : ℝ in Ioi r, t ^ (-p) = r ^ (1 - p) / (p - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith : -p < -1) hr0,
      show -p + 1 = 1 - p by ring]
    rw [show p - 1 = -(1 - p) by ring, div_neg, neg_div]
  have hlow := setIntegral_mono_on (hpowint.const_mul (C - d)) hi measurableSet_Ioi
    (fun t ht => (hb t ht).1)
  have hupp := setIntegral_mono_on hi (hpowint.const_mul (C + d)) measurableSet_Ioi
    (fun t ht => (hb t ht).2)
  rw [integral_const_mul, hpint] at hlow hupp
  rw [Real.dist_eq, abs_lt]
  have hrp := Real.rpow_pos_of_pos hr0 (1 - p)
  have hlow' : (C - d) / (p - 1) ≤ (∫ t in Ioi r, f t) / r ^ (1 - p) := by
    apply (le_div_iff₀ hrp).mpr
    convert hlow using 1
    ring
  have hupp' : (∫ t in Ioi r, f t) / r ^ (1 - p) ≤ (C + d) / (p - 1) := by
    apply (div_le_iff₀ hrp).mpr
    convert hupp using 1
    ring
  rw [sub_div] at hlow'
  rw [add_div] at hupp'
  have hd : d / (p - 1) = ε / 2 := by
    dsimp [d]
    field_simp
  rw [hd] at hlow' hupp'
  constructor <;> linarith

/-- The area is integrable under `μ`. -/
theorem integrable_area_n10 (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    Integrable (fun ω => area α 1 ωm (ξ ω) (ζ ω)) μ := by
  apply integrable_toReal_of_lintegral_ne_top (measurable_genLimit_one hξ).aemeasurable
  rw [h.lintegral_genLimit hξ]
  exact ENNReal.one_ne_top

/-- The area has expectation `1`. -/
theorem integral_area_n10 (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    ∫ ω, area α 1 ωm (ξ ω) (ζ ω) ∂μ = 1 := by
  unfold area
  rw [integral_toReal (measurable_genLimit_one hξ).aemeasurable (h.ae_genLimit_lt_top hξ),
    h.lintegral_genLimit hξ, ENNReal.toReal_one]

/-- The size-biased tail `∫_r^∞ x a(x) dx` is `r P(𝒜 > r) + ∫_r^∞ P(𝒜 > t) dt`. -/
theorem biased_tail_eq (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) (h11 : Theorem1_1)
    {c' : Characteristics} {Ωm : Type} [MeasurableSpace Ωm] {νm : Measure Ωm}
    {ηm : Ωm → Path} {ζm : Ωm → ℝ≥0∞} {Zm : Ωm → ℕ → ℝ}
    (hZm : IsAreaMarked c' μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ηm ζm Zm νm)
    (hbiased : νm.map (fun w => (markedSum (expPath (ηm w)) ωm (Zm w) univ).toReal) =
      volume.withDensity fun x => ENNReal.ofReal (x * areaDensity α ωm μ ξ ζ x))
    {r : ℝ} (hr : 0 < r) :
    (νm {w | r < (markedSum (expPath (ηm w)) ωm (Zm w) univ).toReal}).toReal =
      r * (areaLaw α ωm μ ξ ζ (Ioi r)).toReal +
        ∫ t in Ioi r, (areaLaw α ωm μ ξ ζ (Ioi t)).toReal := by
  let A : Ω → ℝ := fun ω => area α 1 ωm (ξ ω) (ζ ω)
  let a : ℝ → ℝ := areaDensity α ωm μ ξ ζ
  let Am : Ωm → ℝ := fun w => (markedSum (expPath (ηm w)) ωm (Zm w) univ).toReal
  let P_A : ℝ → ℝ := fun t => (areaLaw α ωm μ ξ ζ (Ioi t)).toReal
  have : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have : IsProbabilityMeasure νm := hZm.isDriver.isProbabilityMeasure
  have hA : Measurable A := measurable_area hξ
  have ha : Measurable a := N6.measurable_areaDensity_of_standing h11 h hξ
  have ha0 : ∀ x, 0 ≤ a x := N6.areaDensity_nonneg_of_standing h hξ
  have hAm : Measurable Am := measurable_markedSum_toReal hZm h.pos
  have hApos : ∀ᵐ ω ∂μ, 0 < A ω := by
    filter_upwards [h.ae_genLimit_pos hξ, h.ae_genLimit_lt_top hξ] with ω hp ht
    exact ENNReal.toReal_pos hp.ne' ht.ne
  have hAint : Integrable A μ := integrable_area_n10 (α := α) h hξ
  have : IsProbabilityMeasure (areaLaw α ωm μ ξ ζ) := h.isProbabilityMeasure_areaLaw hξ
  have hPA_eq : ∀ t : ℝ, P_A t = (μ {ω | t < A ω}).toReal := by
    intro t
    dsimp [P_A]
    rw [areaLaw, Measure.map_apply hA measurableSet_Ioi]
    rfl
  -- `Pm r` as an integral against the size-biased density.
  have hPm : (νm {w | r < Am w}).toReal = ∫ x in Ioi r, x * a x := by
    have hmeas : νm {w | r < Am w} = (νm.map Am) (Ioi r) := by
      rw [Measure.map_apply hAm measurableSet_Ioi]
      rfl
    rw [hmeas, hbiased, withDensity_apply _ measurableSet_Ioi]
    have hfin : ∫⁻ x in Ioi r, ENNReal.ofReal (x * a x) ≠ ⊤ := by
      rw [← withDensity_apply _ measurableSet_Ioi, ← hbiased]
      exact measure_ne_top _ _
    exact (integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Ioi r))
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => mul_nonneg (le_of_lt (hr.trans hx)) (ha0 x))
      (measurable_id.mul ha).aestronglyMeasurable).symm
  -- Express the biased tail as the expectation of `A 1_{A > r}`.
  have hPm_mu : ∫ x in Ioi r, x * a x = ∫ ω, (if r < A ω then A ω else 0) ∂μ := by
    have hlin : ∫⁻ x in Ioi r, ENNReal.ofReal (x * a x) =
        ∫⁻ ω, (if r < A ω then ENNReal.ofReal (A ω) else 0) ∂μ := by
      have h1 : ∫⁻ x in Ioi r, ENNReal.ofReal (x * a x) =
          ∫⁻ x in Ioi r, ENNReal.ofReal (a x) * ENNReal.ofReal x := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [ENNReal.ofReal_mul (le_of_lt (hr.trans hx)), mul_comm]
      rw [h1]
      change ∫⁻ x in Ioi r, ENNReal.ofReal (areaDensity α ωm μ ξ ζ x) * ENNReal.ofReal x = _
      have hrewrite : (∫⁻ x in Ioi r, ENNReal.ofReal (areaDensity α ωm μ ξ ζ x) * ENNReal.ofReal x) =
          ∫⁻ x in Ioi r, ENNReal.ofReal x ∂
            (volume.withDensity fun x => ENNReal.ofReal (areaDensity α ωm μ ξ ζ x)) := by
        simpa only [Pi.mul_apply] using
          (setLIntegral_withDensity_eq_setLIntegral_mul (μ := volume)
            (f := fun x => ENNReal.ofReal (areaDensity α ωm μ ξ ζ x))
            (g := fun x => ENNReal.ofReal x)
            (ENNReal.measurable_ofReal.comp ha) ENNReal.measurable_ofReal measurableSet_Ioi).symm
      rw [hrewrite, ← N6.areaLaw_eq_withDensity h11 h hξ]
      have h2 : ∫⁻ x in Ioi r, ENNReal.ofReal x ∂areaLaw α ωm μ ξ ζ =
          ∫⁻ x, (Ioi r).indicator (fun x => ENNReal.ofReal x) x ∂areaLaw α ωm μ ξ ζ := by
        rw [lintegral_indicator measurableSet_Ioi]
      rw [h2, areaLaw, lintegral_map (by
        exact ENNReal.measurable_ofReal.indicator measurableSet_Ioi) hA]
      apply lintegral_congr
      intro ω
      simp only [Set.indicator, Set.mem_Ioi]
    rw [integral_eq_lintegral_of_nonneg_ae
      (μ := volume.restrict (Ioi r))
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => mul_nonneg (le_of_lt (hr.trans hx)) (ha0 x))
      (measurable_id.mul ha).aestronglyMeasurable, hlin]
    rw [integral_eq_lintegral_of_nonneg_ae (μ := μ)
      (Eventually.of_forall fun ω => by
        by_cases hω : r < A ω
        · simp [hω]; exact le_of_lt (hr.trans hω)
        · simp [hω])
      (Measurable.ite (measurableSet_lt measurable_const hA) hA measurable_const).aestronglyMeasurable]
    congr 1
    apply lintegral_congr
    intro ω
    by_cases hω : r < A ω
    · simp [hω]
    · simp [hω]
  -- Layer cake for `B = A 1_{A > r}`.
  let B : Ω → ℝ := fun ω => if r < A ω then A ω else 0
  have hBmeas : Measurable B :=
    Measurable.ite (measurableSet_lt measurable_const hA) hA measurable_const
  have hBnn : 0 ≤ᵐ[μ] B := by
    filter_upwards [hApos] with ω hω
    dsimp [B]
    split_ifs <;> linarith
  have hBint : Integrable B μ := by
    refine hAint.mono' hBmeas.aestronglyMeasurable ?_
    filter_upwards [hApos] with ω hω
    dsimp [B]
    by_cases hrA : r < A ω
    · simp [hrA, abs_of_pos hω]
    · simp [hrA]
      exact hω.le
  have hlayer := hBint.integral_eq_integral_meas_lt hBnn
  have hset : ∀ t ∈ Ioi (0 : ℝ), μ.real {ω | t < B ω} = P_A (max t r) := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [hPA_eq]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hApos] with ω hω
    apply propext
    constructor
    · intro h
      have hltA : t < A ω := by
        by_cases hrA : r < A ω
        · have hBA : B ω = A ω := by simp [B, hrA]
          rwa [hBA] at h
        · have hB0 : B ω = 0 := by simp [B, hrA]
          rw [hB0] at h
          linarith
      have hrA : r < A ω := by
        by_contra hle
        have hB0 : B ω = 0 := by simp [B, hle]
        rw [hB0] at h
        linarith
      exact max_lt hltA hrA
    · intro h
      have htA : t < A ω := lt_of_le_of_lt (le_max_left _ _) h
      have hrA : r < A ω := lt_of_le_of_lt (le_max_right _ _) h
      simp [B, hrA, htA]
  -- Integrability of `P_A` on `Ioi 0`.
  have hPAmeas : Measurable P_A := by
    have hanti : Antitone P_A := by
      intro s t hst
      dsimp [P_A]
      exact ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (Ioi_subset_Ioi hst))
    exact hanti.measurable
  have hPAint : IntegrableOn P_A (Ioi (0 : ℝ)) volume := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] P_A :=
      Eventually.of_forall fun t => ENNReal.toReal_nonneg
    change Integrable P_A (volume.restrict (Ioi (0 : ℝ)))
    rw [← lintegral_ofReal_ne_top_iff_integrable
      hPAmeas.aestronglyMeasurable hnonneg]
    have heq : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (P_A t) =
        ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < A ω} := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [hPA_eq t, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [heq, ← lintegral_eq_lintegral_meas_lt μ
      (hApos.mono fun _ h => h.le) hA.aemeasurable]
    have hAgen : (fun ω => ENNReal.ofReal (A ω)) =ᵐ[μ]
        fun ω => genLimit α 1 (ξ ω) (ζ ω) ωm := by
      filter_upwards [h.ae_genLimit_lt_top hξ] with ω hω
      dsimp [A, area]
      exact ENNReal.ofReal_toReal hω.ne
    rw [lintegral_congr_ae hAgen, h.lintegral_genLimit hξ]
    exact ENNReal.one_ne_top
  -- Split the layer-cake integral at `r`.
  have hunion : Ioi (0 : ℝ) = Ioc 0 r ∪ Ioi r := by
    ext t
    constructor
    · intro ht
      by_cases htr : t ≤ r
      · exact Or.inl ⟨ht, htr⟩
      · exact Or.inr (lt_of_not_ge htr)
    · rintro (h | h)
      · exact h.1
      · exact lt_trans hr h
  have hdisj : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
    rw [Set.disjoint_iff]
    rintro t ⟨⟨_, htr⟩, hrt⟩
    exact not_lt_of_ge htr hrt
  have hsplit : ∫ t in Ioi (0 : ℝ), P_A (max t r) =
      r * P_A r + ∫ t in Ioi r, P_A t := by
    let F : ℝ → ℝ := fun t => P_A (max t r)
    have hvolne : volume (Ioc (0 : ℝ) r) ≠ ⊤ := by
      rw [Real.volume_Ioc]; simp
    have hFIoc : IntegrableOn F (Ioc (0 : ℝ) r) volume := by
      refine (integrableOn_const (μ := volume) (s := Ioc (0 : ℝ) r) (C := P_A r) hvolne).congr_fun
        (fun t ht => ?_) measurableSet_Ioc
      dsimp [F]
      rw [max_eq_right ht.2]
    have hFIoi : IntegrableOn F (Ioi r) volume := by
      refine (hPAint.mono_set (fun t ht => lt_trans hr ht)).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
      dsimp [F]
      rw [max_eq_left (le_of_lt ht)]
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hFIoc hFIoi]
    have h1 : ∫ t in Ioc (0 : ℝ) r, P_A (max t r) = ∫ t in Ioc (0 : ℝ) r, P_A r :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        rw [max_eq_right ht.2]
    have h2 : ∫ t in Ioi r, P_A (max t r) = ∫ t in Ioi r, P_A t :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        rw [max_eq_left (le_of_lt ht)]
    rw [h1, h2]
    congr 1
    rw [setIntegral_const]
    have hvol : volume (Ioc (0 : ℝ) r) = ENNReal.ofReal r := by
      rw [Real.volume_Ioc]; simp
    rw [measureReal_def, hvol, ENNReal.toReal_ofReal hr.le, smul_eq_mul]
  calc
    (νm {w | r < Am w}).toReal = ∫ x in Ioi r, x * a x := hPm
    _ = ∫ ω, B ω ∂μ := hPm_mu
    _ = ∫ t in Ioi (0 : ℝ), μ.real {ω | t < B ω} := hlayer
    _ = ∫ t in Ioi (0 : ℝ), P_A (max t r) := by
        apply setIntegral_congr_fun measurableSet_Ioi hset
    _ = r * P_A r + ∫ t in Ioi r, P_A t := hsplit


/-- From Lemma 3.3 (ii), the real limit `L(r)` of Lemma 3.4 (ii) is `o(r^{-σ})`. -/
theorem tendsto_rpow_mul_limit_zero {Ωp Ωm : Type} [MeasurableSpace Ωp] [MeasurableSpace Ωm]
    {νp : Measure Ωp} {νm : Measure Ωm} [IsProbabilityMeasure νp] [IsProbabilityMeasure νm]
    {Ap : ℝ → Ωp → ℝ≥0∞} {Am : Ωm → ℝ} {ωm σ : ℝ}
    (h33 : Tendsto (fun R : ℝ => ENNReal.ofReal (R ^ σ) *
      limsup (fun x : ℝ => ENNReal.ofReal (1 / x) *
        (νp.prod νm) {q | R - Real.exp (x * ωm) * Am q.2 < (Ap x q.1).toReal ∧
          0 ≤ R - Real.exp (x * ωm) * Am q.2}) (𝓝[>] 0))
      atTop (𝓝 0))
    (hL : ∀ r : ℝ, 0 < r → ∃ L : ℝ, Tendsto (fun x : ℝ => (1 / x) *
      ((νp.prod νm) {q | r - Real.exp (x * ωm) * Am q.2 < (Ap x q.1).toReal ∧
        0 ≤ r - Real.exp (x * ωm) * Am q.2}).toReal) (𝓝[>] 0) (𝓝 L)) :
    ∃ Lfun : ℝ → ℝ, (∀ r : ℝ, 0 < r → Tendsto (fun x : ℝ => (1 / x) *
      ((νp.prod νm) {q | r - Real.exp (x * ωm) * Am q.2 < (Ap x q.1).toReal ∧
        0 ≤ r - Real.exp (x * ωm) * Am q.2}).toReal) (𝓝[>] 0) (𝓝 (Lfun r))) ∧
      Tendsto (fun r : ℝ => r ^ σ * Lfun r) atTop (𝓝 0) := by
  classical
  let Lfun : ℝ → ℝ := fun r => if hr : 0 < r then (hL r hr).choose else 0
  have hLtendsto : ∀ r : ℝ, 0 < r → Tendsto (fun x : ℝ => (1 / x) *
      ((νp.prod νm) {q | r - Real.exp (x * ωm) * Am q.2 < (Ap x q.1).toReal ∧
        0 ≤ r - Real.exp (x * ωm) * Am q.2}).toReal) (𝓝[>] 0) (𝓝 (Lfun r)) := by
    intro r hr
    simpa [Lfun, hr] using (hL r hr).choose_spec
  have hLnonneg : ∀ r : ℝ, 0 < r → 0 ≤ Lfun r := by
    intro r hr
    refine ge_of_tendsto (hLtendsto r hr) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_nonneg (one_div_nonneg.mpr (le_of_lt hx)) ENNReal.toReal_nonneg
  have hlimsup_eq : ∀ R : ℝ, 0 < R →
      limsup (fun x : ℝ => ENNReal.ofReal (1 / x) *
        (νp.prod νm) {q | R - Real.exp (x * ωm) * Am q.2 < (Ap x q.1).toReal ∧
          0 ≤ R - Real.exp (x * ωm) * Am q.2}) (𝓝[>] 0) =
        ENNReal.ofReal (Lfun R) := by
    intro R hR
    have heq : (fun x : ℝ => ENNReal.ofReal (1 / x) *
        (νp.prod νm) {q | R - Real.exp (x * ωm) * Am q.2 < (Ap x q.1).toReal ∧
          0 ≤ R - Real.exp (x * ωm) * Am q.2}) =ᶠ[𝓝[>] (0 : ℝ)]
        fun x : ℝ => ENNReal.ofReal ((1 / x) *
          ((νp.prod νm) {q | R - Real.exp (x * ωm) * Am q.2 < (Ap x q.1).toReal ∧
            0 ≤ R - Real.exp (x * ωm) * Am q.2}).toReal) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 < x := hx
      have hm : (νp.prod νm) {q | R - Real.exp (x * ωm) * Am q.2 < (Ap x q.1).toReal ∧
          0 ≤ R - Real.exp (x * ωm) * Am q.2} ≠ ⊤ := measure_ne_top _ _
      calc
        ENNReal.ofReal (1 / x) * (νp.prod νm) {q | R - Real.exp (x * ωm) * Am q.2 <
            (Ap x q.1).toReal ∧ 0 ≤ R - Real.exp (x * ωm) * Am q.2}
            = ENNReal.ofReal (1 / x) * ENNReal.ofReal ((νp.prod νm) {q |
                R - Real.exp (x * ωm) * Am q.2 < (Ap x q.1).toReal ∧
                0 ≤ R - Real.exp (x * ωm) * Am q.2}).toReal := by
                rw [ENNReal.ofReal_toReal hm]
        _ = ENNReal.ofReal ((1 / x) * ((νp.prod νm) {q |
              R - Real.exp (x * ωm) * Am q.2 < (Ap x q.1).toReal ∧
              0 ≤ R - Real.exp (x * ωm) * Am q.2}).toReal) :=
              (ENNReal.ofReal_mul (one_div_nonneg.mpr (le_of_lt hx0))).symm
    rw [limsup_congr heq]
    exact (ENNReal.tendsto_ofReal (hLtendsto R hR)).limsup_eq
  have hprod : Tendsto (fun R : ℝ => ENNReal.ofReal (R ^ σ) * ENNReal.ofReal (Lfun R))
      atTop (𝓝 0) := by
    refine h33.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [hlimsup_eq R hR]
  have hprod' : Tendsto (fun R : ℝ => ENNReal.ofReal (R ^ σ * Lfun R)) atTop (𝓝 0) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le σ)]
  have htoReal : Tendsto (fun R : ℝ => (ENNReal.ofReal (R ^ σ * Lfun R)).toReal) atTop
      (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hprod'
  have hfinal : Tendsto (fun R : ℝ => R ^ σ * Lfun R) atTop (𝓝 0) := by
    refine htoReal.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hR.le σ) (hLnonneg R hR))]
  exact ⟨Lfun, hLtendsto, hfinal⟩

/-- The size-biased tail has asymptotic `C p*/(p* - 1) r^{1 - p*}` when `P(𝒜 > r) ~ C r^{-p*}`. -/
theorem tendsto_biased_tail_of_tail {c' : Characteristics} {Ωm : Type} [MeasurableSpace Ωm]
    {νm : Measure Ωm} {ηm : Ωm → Path} {ζm : Ωm → ℝ≥0∞} {Zm : Ωm → ℕ → ℝ}
    (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) (h11 : Theorem1_1)
    (hZm : IsAreaMarked c' μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ηm ζm Zm νm)
    (hbiased : νm.map (fun w => (markedSum (expPath (ηm w)) ωm (Zm w) univ).toReal) =
      volume.withDensity fun x => ENNReal.ofReal (x * areaDensity α ωm μ ξ ζ x))
    {C : ℝ} (hC : Tendsto (fun r : ℝ => (areaLaw α ωm μ ξ ζ (Ioi r)).toReal /
      r ^ (-(ωp / ωm))) atTop (𝓝 C)) :
    Tendsto (fun r : ℝ => (νm {w | r < (markedSum (expPath (ηm w)) ωm (Zm w) univ).toReal}).toReal /
      r ^ (1 - ωp / ωm)) atTop (𝓝 (C * (ωp / ωm) / (ωp / ωm - 1))) := by
  let pstar : ℝ := ωp / ωm
  let P_A : ℝ → ℝ := fun t => (areaLaw α ωm μ ξ ζ (Ioi t)).toReal
  have hp : 1 < pstar := (lt_div_iff₀ h.pos).mpr (by simpa using h.lt)
  have hp1 : 0 < pstar - 1 := sub_pos.mpr hp
  have hPAmeas : Measurable P_A := by
    have : IsProbabilityMeasure (areaLaw α ωm μ ξ ζ) := h.isProbabilityMeasure_areaLaw hξ
    have hanti : Antitone P_A := by
      intro s t hst
      dsimp [P_A]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi hst))
    exact hanti.measurable
  have hP : Tendsto (fun r : ℝ => P_A r / r ^ (-pstar)) atTop (𝓝 C) := hC
  have hint := tendsto_integral_Ioi_of_tail_asymptotic hPAmeas
    (fun t => ENNReal.toReal_nonneg) hp hP
  have hrP : Tendsto (fun r : ℝ => r * P_A r / r ^ (1 - pstar)) atTop (𝓝 C) := by
    refine hP.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hrne : r ≠ 0 := ne_of_gt hr
    have h1 : r ^ (1 - pstar) = r ^ (-pstar) * r := by
      rw [show 1 - pstar = -pstar + 1 by ring, Real.rpow_add hr, Real.rpow_one]
    rw [h1]
    field_simp [hrne, (Real.rpow_pos_of_pos hr (-pstar)).ne']
  have hsum := hrP.add hint
  have hlimit : C + C / (pstar - 1) = C * pstar / (pstar - 1) := by
    field_simp [hp1.ne']
    ring
  rw [hlimit] at hsum
  have hsum' : Tendsto (fun r : ℝ => (r * P_A r + ∫ t in Ioi r, P_A t) / r ^ (1 - pstar))
      atTop (𝓝 (C * pstar / (pstar - 1))) := by
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [add_div]
  have hres : Tendsto (fun r : ℝ =>
      (νm {w | r < (markedSum (expPath (ηm w)) ωm (Zm w) univ).toReal}).toReal /
        r ^ (1 - pstar)) atTop (𝓝 (C * pstar / (pstar - 1))) := by
    refine hsum'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [biased_tail_eq h hξ h11 hZm hbiased hr]
  simpa [pstar] using hres

end N10
