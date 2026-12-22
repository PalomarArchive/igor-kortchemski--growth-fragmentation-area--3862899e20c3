/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N13.Bounds
public import GrowthFragmentationArea.Statements.Section4
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import GrowthFragmentationMartingales.Proofs.P41.CutLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N13

open GrowthFragmentationMartingales
open N6 N20 N26

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

noncomputable def birthDensity (α ωm : ℝ) (μ : Measure Ω) (ξ : Ω → Ulam → Path)
    (ζ : Ω → Ulam → ℝ≥0∞) (n : ℕ) (w : Ω) (r : ℝ) : ℝ :=
  weightedDensity α ωm μ ξ ζ (birthMasses n (cellSys α 1 (ξ w) (ζ w))) r

theorem stronglyMeasurable_birthDensity (hξ : IsCellDriving c ξ ζ μ) (n : ℕ) (r : ℝ) :
    StronglyMeasurable[genFiltration α 1 ξ ζ n]
      (fun w => birthDensity α ωm μ ξ ζ n w r) :=
  ((measurable_weightedDensity_param hξ α ωm r).comp
    (measurable_birthMasses_generation hξ α n)).stronglyMeasurable

private theorem birthDensity_data (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) (n : ℕ) :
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

private theorem map_restrict_eq_density (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (n : ℕ) {G : Set Ω}
    (hG : MeasurableSet[genFiltration α 1 ξ ζ n] G) :
    (μ.restrict G).map (fun w => area α 1 ωm (ξ w) (ζ w)) =
      volume.withDensity (fun r => ENNReal.ofReal (∫ w in G, birthDensity α ωm μ ξ ζ n w r ∂μ)) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let A (w : Ω) := area α 1 ωm (ξ w) (ζ w)
  let f := birthDensity α ωm μ ξ ζ n
  let b (w : Ω) := birthMasses n (cellSys α 1 (ξ w) (ζ w))
  obtain ⟨D, hD, hdata⟩ := birthDensity_data (α := α) h hξ n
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

private theorem continuousOn_setIntegral_birthDensity (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (n : ℕ) (G : Set Ω) :
    ContinuousOn (fun r => ∫ w in G, birthDensity α ωm μ ξ ζ n w r ∂μ) (Ioi 0) := by
  obtain ⟨D, hD, hdata⟩ := birthDensity_data (α := α) h hξ n
  intro r hr
  apply tendsto_integral_filter_of_dominated_convergence D
  · exact Eventually.of_forall fun s =>
      ((stronglyMeasurable_birthDensity (α := α) (ωm := ωm) hξ n s).mono
        (genFiltration_le hξ α 1 n)).aestronglyMeasurable
  · exact Eventually.of_forall fun s => (ae_restrict_of_ae hdata).mono fun w hw => hw.1 s
  · exact hD.integrableOn
  · exact (ae_restrict_of_ae hdata).mono fun w hw => hw.2.1 r hr

private theorem eqOn_of_density_eq {f g : ℝ → ℝ}
    (h : volume.withDensity (fun r => ENNReal.ofReal (f r)) =
      volume.withDensity (fun r => ENNReal.ofReal (g r)))
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hf0 : ∀ r ∈ Ioi 0, 0 ≤ f r) (hg0 : ∀ r ∈ Ioi 0, 0 ≤ g r) :
    EqOn f g (Ioi 0) := by
  let S := Ioi (0 : ℝ)
  have hfm : AEMeasurable (fun r => ENNReal.ofReal (f r)) (volume.restrict S) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hf).aemeasurable measurableSet_Ioi
  have hgm : AEMeasurable (fun r => ENNReal.ofReal (g r)) (volume.restrict S) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hg).aemeasurable measurableSet_Ioi
  have he := congrArg (fun μ : Measure ℝ => μ.restrict (Ioi (0 : ℝ))) h
  change (volume.withDensity (fun r => ENNReal.ofReal (f r))).restrict (Ioi 0) =
    (volume.withDensity (fun r => ENNReal.ofReal (g r))).restrict (Ioi 0) at he
  rw [restrict_withDensity measurableSet_Ioi, restrict_withDensity measurableSet_Ioi] at he
  have hae := (withDensity_eq_iff_of_sigmaFinite hfm hgm).mp he
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ isOpen_Ioi hf hg
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with r hr hs
  exact (ENNReal.ofReal_eq_ofReal_iff (hf0 r hs) (hg0 r hs)).mp hr

theorem theorem4_1_density (h12 : Theorem1_2) : Theorem4_1 := by
  intro c ωm ωp α h Ω mΩ μ ξ ζ hξ r hr
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let f (n : ℕ) (w : Ω) := birthDensity α ωm μ ξ ζ n w r
  change (∀ n, StronglyMeasurable[genFiltration α 1 ξ ζ n] (f n) ∧ Integrable (f n) μ ∧
    μ[f (n + 1) | genFiltration α 1 ξ ζ n] =ᵐ[μ] f n ∧
    ∫ w, f n w ∂μ = areaDensity α ωm μ ξ ζ r) ∧ _
  have hm (n : ℕ) := genFiltration_le hξ α 1 n
  have hsm (n : ℕ) : StronglyMeasurable[genFiltration α 1 ξ ζ n] (f n) :=
    stronglyMeasurable_birthDensity hξ n r
  have hi (n : ℕ) : Integrable (f n) μ := by
    obtain ⟨D, hD, hdata⟩ := birthDensity_data (α := α) h hξ n
    exact hD.mono' ((hsm n).mono (hm n)).aestronglyMeasurable (hdata.mono fun w hw => hw.1 r)
  have hnonneg (n : ℕ) (G : Set Ω) (s : ℝ) :
      0 ≤ ∫ w in G, birthDensity α ωm μ ξ ζ n w s ∂μ :=
    integral_nonneg fun _ => weightedDensity_nonneg μ s
  obtain ⟨hProb, hArea, _, hc, _⟩ := theorem1_1_proof c ωm ωp α h Ω μ ξ ζ hξ
  let : IsProbabilityMeasure (areaLaw α ωm μ ξ ζ) := hProb
  refine ⟨fun n => ⟨hsm n, hi n, ?_, ?_⟩, (h12 c ωm ωp α h Ω μ ξ ζ hξ).2.2 r hr⟩
  · refine (ae_eq_condExp_of_forall_setIntegral_eq (hm n) (hi (n+1))
      (fun _ _ _ => (hi n).integrableOn) (fun G hG _ => ?_)
      (hsm n).aestronglyMeasurable).symm
    have hG' := N20.genFiltration_mono (ξ := ξ) (ζ := ζ) α 1 (Nat.le_succ n) G hG
    have he := (map_restrict_eq_density (α := α) h hξ n hG).symm.trans
      (map_restrict_eq_density (α := α) h hξ (n+1) hG')
    exact eqOn_of_density_eq he (continuousOn_setIntegral_birthDensity h hξ n G)
      (continuousOn_setIntegral_birthDensity h hξ (n+1) G)
      (fun s _ => hnonneg n G s) (fun s _ => hnonneg (n+1) G s) hr
  · have he := map_restrict_eq_density (α := α) h hξ n
      (G := univ) (MeasurableSet.univ : MeasurableSet[genFiltration α 1 ξ ζ n] univ)
    rw [Measure.restrict_univ] at he
    change areaLaw α ωm μ ξ ζ = _ at he
    exact eqOn_of_density_eq (he.symm.trans hArea)
      (by simpa only [Measure.restrict_univ] using
        continuousOn_setIntegral_birthDensity (α := α) h hξ n univ) hc.continuousOn
      (fun s _ => by simpa only [Measure.restrict_univ] using hnonneg n univ s)
      (fun s _ => areaDensity_nonneg μ α ωm ξ ζ (by infer_instance) s) hr

end GrowthFragmentationArea.N13
