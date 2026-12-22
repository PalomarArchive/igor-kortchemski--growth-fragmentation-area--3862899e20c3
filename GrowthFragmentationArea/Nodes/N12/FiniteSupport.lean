/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N12.HeavyTail
public import GrowthFragmentationArea.Statements.Sections13

/-! Finite-support sequences and their weighted densities. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal MeasureTheory Convolution ZeroAtInfty

namespace GrowthFragmentationArea.N12

open GrowthFragmentationArea
open GrowthFragmentationMartingales

lemma isLm_update {m : ℝ} {x : ℕ → ℝ} (hm : 0 < m) (hx : IsLm m x) (j : ℕ) :
    IsLm m (Function.update x j 0) := by
  constructor
  · intro i
    by_cases hi : i = j
    · subst i; simp
    · simp [Function.update_of_ne hi, hx.1 i]
  · have h := hx.2.update j 0
    apply h.congr
    intro i
    by_cases hi : i = j
    · subst i; simp [Real.zero_rpow hm.ne']
    · simp [hi]

lemma summable_rpow_of_finite_support {x : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (hxn : ∀ i, 0 ≤ x i) (hx : {j | 0 < x j}.Finite) : Summable fun j => x j ^ p := by
  apply summable_of_hasFiniteSupport
  apply hx.subset
  intro j hj
  change x j ^ p ≠ 0 at hj
  show 0 < x j
  by_contra h
  have hxi : x j = 0 := le_antisymm (le_of_not_gt h) (hxn j)
  exact hj (by simp [hxi, Real.zero_rpow hp.ne'])

lemma tsum_update {x : ℕ → ℝ} {p : ℝ} (hp : 0 < p) (hxn : ∀ i, 0 ≤ x i) (j : ℕ)
    (hx : {i | 0 < x i}.Finite) :
    (∑' i, x i ^ p) = x j ^ p + ∑' i, Function.update x j 0 i ^ p := by
  have hs := summable_rpow_of_finite_support hp hxn hx
  rw [hs.tsum_eq_add_tsum_ite j]
  congr 1
  apply tsum_congr
  intro i
  by_cases hi : i = j
  · subst i; simp [Real.zero_rpow hp.ne']
  · simp [hi]

lemma weightedDensity_data {c : Characteristics} {ωm ωp α : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Ulam → Path}
    {ζ : Ω → Ulam → ℝ≥0∞} (hs : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    (h35 : Lemma3_5) {x : ℕ → ℝ} (hx : IsLm ωm x) (hx0 : x ≠ 0) :
    (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x =
        volume.withDensity (fun r => ENNReal.ofReal (weightedDensity α ωm μ ξ ζ x r))) ∧
      (∀ r ≤ 0, weightedDensity α ωm μ ξ ζ x r = 0) ∧
      Continuous (weightedDensity α ωm μ ξ ζ x) ∧
      Integrable (weightedDensity α ωm μ ξ ζ x) ∧
      (∫ r, weightedDensity α ωm μ ξ ζ x r = 1) ∧
      (∀ r, 0 ≤ weightedDensity α ωm μ ξ ζ x r) ∧
      Tendsto (weightedDensity α ωm μ ξ ζ x) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  obtain ⟨hlaw, hneg, hcont, hzero, htop, -⟩ := h35 c ωm ωp α hs Ω μ ξ ζ hξ x hx hx0
  let f := weightedDensity α ωm μ ξ ζ x
  have hfn : ∀ r, 0 ≤ f r := by
    intro r
    exact @distDensity_nonneg _ (by unfold weightedLaw; infer_instance) r
  have hfc : Continuous f := continuous_of_density_properties hneg hcont hzero
  have hprob : IsProbabilityMeasure (volume.withDensity fun r => ENNReal.ofReal (f r)) := by
    rw [← hlaw]
    unfold weightedLaw
    infer_instance
  have hfint : Integrable f := integrable_of_withDensity_probability hfc.measurable hfn hprob
  have hlin : ∫⁻ r, ENNReal.ofReal (f r) = 1 := by
    have h := measure_univ (μ := volume.withDensity fun r => ENNReal.ofReal (f r))
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hone : ∫ r, f r = 1 := by
    apply ENNReal.ofReal_eq_one.mp
    rw [ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ hfn)]
    exact hlin
  exact ⟨hlaw, hneg, hfc, hfint, hone, hfn, htop⟩


lemma corollary3_6_aux (h12 : Theorem1_2) (h35 : Lemma3_5) : Corollary3_6 := by
  intro c ωm ωp α hs Ω _ μ ξ ζ hξ x hx hx0 hxfin C hC
  let _ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let P : ∀ s : Set ℕ, s.Finite → Prop := fun s _ =>
    ∀ y : ℕ → ℝ, IsLm ωm y → y ≠ 0 → {j | 0 < y j} ⊆ s →
      Tendsto (fun r : ℝ => r ^ (1 + ωp / ωm) * weightedDensity α ωm μ ξ ζ y r) atTop
        (𝓝 (C * (ωp / ωm) * ∑' j, y j ^ ωp))
  have hP : P {j | 0 < x j} hxfin := by
    apply Set.Finite.induction_on (motive := P) {j | 0 < x j} hxfin
    · intro y hy hy0 hys
      exfalso
      apply hy0
      funext i
      apply le_antisymm _ (hy.1 i)
      by_contra hi
      exact (hys (lt_of_not_ge hi)).elim
    · intro j s hj hsfin ih y hy hy0 hys
      have ih' : ∀ y : ℕ → ℝ, IsLm ωm y → y ≠ 0 → {j | 0 < y j} ⊆ s →
          Tendsto (fun r : ℝ => r ^ (1 + ωp / ωm) * weightedDensity α ωm μ ξ ζ y r) atTop
            (𝓝 (C * (ωp / ωm) * ∑' j, y j ^ ωp)) := by
        simpa only [P] using ih
      by_cases hyj : 0 < y j
      · let z : ℕ → ℝ := Function.update y j 0
        have hzlm : IsLm ωm z := isLm_update hs.pos hy j
        have hzsub : {i | 0 < z i} ⊆ s := by
          intro i hi
          have hij : i ≠ j := by
            intro hij
            subst i
            simp [z] at hi
          have hyi : 0 < y i := by simpa [z, Function.update_of_ne hij] using hi
          rcases Set.mem_insert_iff.mp (hys hyi) with hij' | his
          · exact (hij hij').elim
          · exact his
        by_cases hz0 : z = 0
        · have hy_single : ∀ i, i ≠ j → y i = 0 := by
            intro i hij
            have h := congrFun hz0 i
            simpa [z, Function.update_of_ne hij] using h
          have htail := tendsto_weightedDensity_single hξ hs.pos y j hyj hy_single
            ((h12 c ωm ωp α hs Ω μ ξ ζ hξ).2.1 C hC)
          have hsum : (∑' i, y i ^ ωp) = y j ^ ωp := by
            apply tsum_eq_single j
            intro i hij
            rw [hy_single i hij, Real.zero_rpow (hs.pos.trans hs.lt).ne']
          rw [hsum]
          exact htail
        · let u : ℕ → ℝ := Function.update 0 j (y j)
          have hu_nonneg : ∀ i, 0 ≤ u i := by
            intro i
            by_cases hij : i = j
            · subst i; simp [u, hyj.le]
            · simp [u, Function.update_of_ne hij]
          have hu_support : {i | 0 < u i} ⊆ {j} := by
            intro i hi
            by_contra hij
            have hne : i ≠ j := by simpa using hij
            simp [u, Function.update_of_ne hne] at hi
          have hufin : {i | 0 < u i}.Finite := Set.finite_singleton j |>.subset hu_support
          have hulm : IsLm ωm u := ⟨hu_nonneg, summable_rpow_of_finite_support hs.pos hu_nonneg hufin⟩
          have hu0 : u ≠ 0 := by
            intro hu
            have h := congrFun hu j
            simp [u, hyj.ne'] at h
          have huj : 0 < u j := by simpa [u] using hyj
          have hu_single : ∀ i, i ≠ j → u i = 0 := by
            intro i hij
            simp [u, Function.update_of_ne hij]
          obtain ⟨hylaw, hyneg, hyc, hyint, hyone, hynn, hytop⟩ :=
            weightedDensity_data hs hξ h35 hy hy0
          obtain ⟨hzlaw, hzneg, hzc, hzint, hzone, hznn, hztop⟩ :=
            weightedDensity_data hs hξ h35 hzlm hz0
          obtain ⟨hulaw, huneg, huc, huint, huone, hunn, hutop⟩ :=
            weightedDensity_data hs hξ h35 hulm hu0
          have hyfin : {i | 0 < y i}.Finite := (hsfin.insert j).subset hys
          have hfin : ∀ w : ℕ → Ω,
              (∑' i, ENNReal.ofReal (y i ^ ωm) *
                ENNReal.ofReal (area α 1 ωm (ξ (w i)) (ζ (w i)))) ≠ ∞ :=
            fun w => weightedSum_tsum_ne_top_of_finite ωm y
              (fun i => area α 1 ωm (ξ (w i)) (ζ (w i))) hs.pos hy.1 hyfin
          have huscaled : weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm u =
              (μ.map (fun ω => area α 1 ωm (ξ ω) (ζ ω))).map (fun r => y j ^ ωm * r) := by
            simpa [u] using weightedLaw_eq_single μ (fun ω => area α 1 ωm (ξ ω) (ζ ω))
              ωm u j (measurable_area hξ) hs.pos huj.le (fun _ => ENNReal.toReal_nonneg) hu_single
          have hconv : weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm y =
              weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm u ∗
                weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm z := by
            rw [weightedLaw_eq_conv_update μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm y j
              (measurable_area hξ) hs.pos hyj.le (fun _ => ENNReal.toReal_nonneg) hfin]
            rw [← huscaled]
          have hconvden : weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm u ∗
                weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm z =
              volume.withDensity (fun r => ENNReal.ofReal
                (distDensity (weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm u ∗
                  weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm z) r)) := by
            rw [← hconv]
            exact hylaw
          have hfd : Continuous (distDensity (weightedLaw μ
              (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm u ∗
                weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm z)) := by
            rw [← hconv]
            exact hyc
          let _ : IsProbabilityMeasure (weightedLaw μ
              (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm u ∗
                weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm z) := by
            rw [← hconv]
            unfold weightedLaw
            infer_instance
          have hdensity : weightedDensity α ωm μ ξ ζ y =
              densityConv (weightedDensity α ωm μ ξ ζ u) (weightedDensity α ωm μ ξ ζ z) := by
            unfold weightedDensity
            rw [hconv]
            exact distDensity_conv_eq hulaw hzlaw hconvden hfd
              (bddAbove_norm_of_vanishing hzc hzneg hztop) huint huc hzc hunn hznn
          have hutail : Tendsto (fun r : ℝ => r ^ (1 + ωp / ωm) *
              weightedDensity α ωm μ ξ ζ u r) atTop
              (𝓝 (C * (ωp / ωm) * y j ^ ωp)) := by
            simpa [u] using tendsto_weightedDensity_single hξ hs.pos u j huj hu_single
              ((h12 c ωm ωp α hs Ω μ ξ ζ hξ).2.1 C hC)
          have hztail := ih z hzlm hz0 hzsub
          have htail := tendsto_scaled_densityConv huneg hzneg huint hzint huone hzone
            huc hzc hunn hznn (div_pos (hs.pos.trans hs.lt) hs.pos) hutail hztail
          rw [← hdensity] at htail
          rw [tsum_update (hs.pos.trans hs.lt) hy.1 j hyfin]
          change Tendsto (fun r : ℝ => r ^ (1 + ωp / ωm) * weightedDensity α ωm μ ξ ζ y r)
            atTop (𝓝 (C * (ωp / ωm) * (y j ^ ωp + ∑' i, z i ^ ωp)))
          convert htail using 1
          ring
      · have hyj0 : y j = 0 := le_antisymm (le_of_not_gt hyj) (hy.1 j)
        apply ih y hy hy0
        intro i hi
        rcases Set.mem_insert_iff.mp (hys hi) with hij | his
        · subst i
          exact (hyj hi).elim
        · exact his
  simpa only [P] using hP x hx hx0 Subset.rfl

end GrowthFragmentationArea.N12
