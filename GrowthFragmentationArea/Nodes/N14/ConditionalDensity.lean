/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N14.Basic

/-!
# Node N14: conditional density of the intrinsic area given a generation

For a fixed generation `n`, the law of the intrinsic area under `μ.restrict G`, for a
`genFiltration n`-measurable set `G`, has density
`r ↦ ∫_G a(ℬ(n), r) dμ`. This yields the change-of-variables identity used in the
disintegration statement of Corollary 4.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N14

open GrowthFragmentationMartingales
open GrowthFragmentationArea.N13
open N6 N20 N26

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The density data of the weighted law of the birth masses at generation `n`. -/
private theorem node14_birthDensity_data (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (n : ℕ) :
    ∃ D : Ω → ℝ, Integrable D μ ∧ ∀ᵐ w ∂μ,
      (∀ r, ‖birthDensity α ωm μ ξ ζ n w r‖ ≤ D w) ∧
      ContinuousOn (birthDensity α ωm μ ξ ζ n w) (Ioi 0) ∧
      weightedLaw μ (fun w => area α 1 ωm (ξ w) (ζ w)) ωm
          (birthMasses n (cellSys α 1 (ξ w) (ζ w))) =
        volume.withDensity (fun r => ENNReal.ofReal (birthDensity α ωm μ ξ ζ n w r)) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let I := {u : Ulam // u.length = n} × ℕ
  let p : I := (⟨List.replicate n 0, List.length_replicate⟩, 0)
  let : Infinite I := Infinite.of_injective (fun j : ℕ => (p.1, j))
    (fun _ _ he => congrArg Prod.snd he)
  obtain ⟨e⟩ : Nonempty (ℕ ≃ I) := nonempty_equiv_of_countable
  obtain ⟨C, _, hC⟩ := exists_weightedDensity_le h hξ α
  let X (w : Ω) := initialSize α 1 (ξ w) (ζ w) (List.replicate (n+1) 0)
  refine ⟨fun w => C * X w ^ (-ωm),
    (integrable_initialSize_zeroLine_neg h hξ α (n+1) h.pos).const_mul C, ?_⟩
  filter_upwards [ae_summable_birthPowers h hξ α n,
    ae_birthMasses_eq_initialSize h hξ α n,
    ae_positive_initialSize_zeroLine h hξ α (n+1)] with w hsum he hX
  let b := birthMasses n (cellSys α 1 (ξ w) (ζ w))
  let x (i : ℕ) := b (e i)
  have hx : IsLm ωm x :=
    ⟨fun i => birthMasses_nonneg n _ (e i),
      (e.summable_iff (f := fun i => b i ^ ωm)).mpr hsum⟩
  have hp : x (e.symm p) = X w := by
    change b (e (e.symm p)) = X w
    rw [e.apply_symm_apply]
    exact he p
  have hxj : 0 < x (e.symm p) := by rw [hp]; exact hX
  have hx0 : x ≠ 0 := by
    intro hzero
    simp [hzero] at hxj
  have hlaw := weightedLaw_equiv μ (measurable_area (α := α) (ωm := ωm) hξ) e ωm b
  have hdens : weightedDensity α ωm μ ξ ζ x = birthDensity α ωm μ ξ ζ n w :=
    congrArg distDensity hlaw
  obtain ⟨hLaw, _, hCont, _⟩ := lemma3_5_proof c ωm ωp α h Ω μ ξ ζ hξ x hx hx0
  rw [hlaw, hdens] at hLaw
  rw [hdens] at hCont
  refine ⟨fun r => ?_, hCont, hLaw⟩
  rw [← hdens, Real.norm_of_nonneg (weightedDensity_nonneg μ r)]
  simpa only [hp] using hC hx (e.symm p) hxj r

/-- The law of the intrinsic area under `μ.restrict G`, for `G ∈ genFiltration n`, has density
`r ↦ ∫_G a(ℬ(n), r) dμ`. -/
private theorem node14_map_restrict_eq_density (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (n : ℕ) {G : Set Ω}
    (hG : MeasurableSet[genFiltration α 1 ξ ζ n] G) :
    (μ.restrict G).map (fun w => area α 1 ωm (ξ w) (ζ w)) =
      volume.withDensity (fun r => ENNReal.ofReal (∫ w in G, birthDensity α ωm μ ξ ζ n w r ∂μ)) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let A (w : Ω) := area α 1 ωm (ξ w) (ζ w)
  let f := birthDensity α ωm μ ξ ζ n
  let b (w : Ω) := birthMasses n (cellSys α 1 (ξ w) (ζ w))
  obtain ⟨D, hD, hdata⟩ := node14_birthDensity_data (α := α) h hξ n
  have hb : Measurable b :=
    (measurable_birthMasses_generation hξ α n).mono (genFiltration_le hξ α 1 n) le_rfl
  have hm : Measurable (fun p : Ω × ℝ => ENNReal.ofReal (f p.1 p.2)) :=
    ((measurable_weightedDensity_joint hξ α ωm).comp
      ((hb.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  have hi (r : ℝ) : Integrable (fun w => f w r) (μ.restrict G) :=
    (hD.mono' ((measurable_weightedDensity_param hξ α ωm r).comp hb).aestronglyMeasurable
      (hdata.mono fun w hw => hw.1 r)).integrableOn
  have hnn (r : ℝ) (w : Ω) : 0 ≤ f w r := weightedDensity_nonneg μ r
  have he (r : ℝ) : ENNReal.ofReal (∫ w in G, f w r ∂μ) =
      ∫⁻ w in G, ENNReal.ofReal (f w r) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal (hi r) (Eventually.of_forall (hnn r))
  change (μ.restrict G).map A = volume.withDensity (fun r => ENNReal.ofReal (∫ w in G, f w r ∂μ))
  rw [funext he]
  ext B hB
  rw [withDensity_apply _ hB, ← lintegral_lintegral_swap (μ := μ.restrict G)
    (ν := volume.restrict B) (f := fun w r => ENNReal.ofReal (f w r)) hm.aemeasurable]
  have hprev := genFiltration_le_previousFiltration hξ α 1 (Nat.lt_succ_self n) G hG
  rw [← lintegral_weightedLaw_initialSize h hξ α (n+1) hprev hB]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hdata, ae_restrict_of_ae
    (ae_birthMasses_eq_initialSize h hξ α n)] with w hw hbirth
  have hEq : b w = (fun u : {u : Ulam // u.length = n+1} =>
      initialSize α 1 (ξ w) (ζ w) u.val) ∘ daughterIndex n := funext hbirth
  have hLaw := weightedLaw_equiv μ (measurable_area (α := α) (ωm := ωm) hξ) (daughterIndex n) ωm
    (fun u => initialSize α 1 (ξ w) (ζ w) u.val)
  have heq := hw.2.2
  change weightedLaw μ A ωm (b w) = volume.withDensity (fun r => ENNReal.ofReal (f w r)) at heq
  rw [hEq] at heq
  change weightedLaw μ A ωm (fun p => initialSize α 1 (ξ w) (ζ w)
    (daughterIndex n p).val) = _ at heq
  rw [hLaw] at heq
  rw [heq, withDensity_apply _ hB]

/-- Change of variables for the area restricted to a `genFiltration n`-measurable set. -/
theorem lintegral_indicator_area_eq (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    (n : ℕ) {G : Set Ω} (hG : MeasurableSet[genFiltration α 1 ξ ζ n] G)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in G, f (area α 1 ωm (ξ ω) (ζ ω)) ∂μ =
      ∫⁻ r in Ioi 0, f r * (∫⁻ ω in G, ENNReal.ofReal (weightedDensity α ωm μ ξ ζ
        (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) r) ∂μ) ∂volume := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let A (w : Ω) := area α 1 ωm (ξ w) (ζ w)
  let b (w : Ω) := birthMasses n (cellSys α 1 (ξ w) (ζ w))
  let fD (w : Ω) (r : ℝ) := birthDensity α ωm μ ξ ζ n w r
  let g (r : ℝ) := ∫⁻ ω in G, ENNReal.ofReal (fD ω r) ∂μ
  obtain ⟨D, hD, hdata⟩ := node14_birthDensity_data (α := α) h hξ n
  have hb : Measurable b :=
    (measurable_birthMasses_generation hξ α n).mono (genFiltration_le hξ α 1 n) le_rfl
  have hm : Measurable (fun p : Ω × ℝ => ENNReal.ofReal (fD p.1 p.2)) :=
    ((measurable_weightedDensity_joint hξ α ωm).comp
      ((hb.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
  have hi (r : ℝ) : Integrable (fun w => fD w r) (μ.restrict G) :=
    (hD.mono' ((measurable_weightedDensity_param hξ α ωm r).comp hb).aestronglyMeasurable
      (hdata.mono fun w hw => hw.1 r)).integrableOn
  have hnn (r : ℝ) (w : Ω) : 0 ≤ fD w r := weightedDensity_nonneg μ r
  have hg_eq (r : ℝ) : ENNReal.ofReal (∫ w in G, fD w r ∂μ) = g r :=
    ofReal_integral_eq_lintegral_ofReal (hi r) (Eventually.of_forall (hnn r))
  have hG' : MeasurableSet G := genFiltration_le hξ α 1 n G hG
  have hg_meas : Measurable g := by
    have hm' : Measurable fun p : Ω × ℝ =>
        G.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * ENNReal.ofReal (fD p.1 p.2) :=
      ((measurable_const.indicator hG').comp measurable_fst).mul hm
    have h' := hm'.lintegral_prod_left' (μ := μ)
    convert h' using 1
    funext r
    change (∫⁻ w in G, ENNReal.ofReal (fD w r) ∂μ) =
      ∫⁻ w : Ω, G.indicator (fun _ => (1 : ℝ≥0∞)) w * ENNReal.ofReal (fD w r) ∂μ
    rw [← lintegral_indicator hG' (fun w => ENNReal.ofReal (fD w r))]
    congr 1
    funext w
    by_cases hw : w ∈ G <;> simp [Set.indicator, hw]
  have hmap := node14_map_restrict_eq_density (α := α) h hξ n hG
  have hlaw : ∫⁻ ω in G, f (A ω) ∂μ =
      ∫⁻ r, f r * g r ∂volume := by
    have h1 : ∫⁻ ω in G, f (A ω) ∂μ = ∫⁻ r, f r ∂((μ.restrict G).map A) := by
      rw [lintegral_map hf (measurable_area (α := α) (ωm := ωm) hξ)]
    rw [h1, hmap]
    change ∫⁻ r, f r ∂(volume.withDensity (fun r => ENNReal.ofReal (∫ w in G, fD w r ∂μ))) = _
    rw [funext hg_eq]
    rw [lintegral_withDensity_eq_lintegral_mul volume hg_meas hf]
    exact lintegral_congr fun r => mul_comm (g r) (f r)
  have hA_nonneg (ω : Ω) : 0 ≤ A ω := by
    unfold A area
    exact ENNReal.toReal_nonneg
  have hzero_Iio : ∀ᵐ r ∂(volume.restrict (Iio (0 : ℝ))), g r = 0 := by
    have hmap_Iio : ((μ.restrict G).map A) (Iio 0) = 0 := by
      have hpre : A ⁻¹' Iio (0 : ℝ) = ∅ := by
        ext ω
        simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
        exact hA_nonneg ω
      rw [Measure.map_apply (measurable_area (α := α) (ωm := ωm) hξ) measurableSet_Iio, hpre,
        measure_empty]
    rw [hmap] at hmap_Iio
    have hwith : (volume.withDensity (fun r => ENNReal.ofReal (∫ w in G, fD w r ∂μ))) (Iio 0) =
        ∫⁻ r in Iio 0, g r ∂volume := by
      rw [withDensity_apply _ measurableSet_Iio]
      refine lintegral_congr fun r => hg_eq r
    rw [hwith] at hmap_Iio
    exact (lintegral_eq_zero_iff' hg_meas.aemeasurable).mp hmap_Iio
  have hcompl_zero : ∫⁻ r in (Ioi (0 : ℝ))ᶜ, f r * g r ∂volume = 0 := by
    have hset : (Ioi (0 : ℝ))ᶜ = Iio 0 ∪ {0} := by
      ext r
      simp [le_iff_lt_or_eq]
    rw [hset, lintegral_union (measurableSet_singleton (0 : ℝ)) (by simp)]
    have h1 : ∫⁻ r in Iio 0, f r * g r ∂volume = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hzero_Iio] with r hr
      simp [hr]
    have h2 : ∫⁻ r in ({0} : Set ℝ), f r * g r ∂volume = 0 := by
      rw [Measure.restrict_singleton']
      simp
    rw [h1, h2, zero_add]
  have hgoal : ∫⁻ ω in G, f (A ω) ∂μ = ∫⁻ r in Ioi 0, f r * g r ∂volume := by
    rw [hlaw, ← lintegral_add_compl (fun r => f r * g r) measurableSet_Ioi, hcompl_zero,
      add_zero]
  exact hgoal

end GrowthFragmentationArea.N14
