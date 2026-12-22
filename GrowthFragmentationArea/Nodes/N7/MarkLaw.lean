/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N6.FiniteWeights
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Mark laws and finiteness of marked sums (Node N7)

Basic measure-theoretic facts about the i.i.d. mark law `nodeMarkLaw μ A` of `IsAreaMarked`:
identifying it with an `infinitePi`, nonnegativity of the marks, almost-sure finiteness of
weighted sums with summable deterministic weights, and splitting an `infinitePi` over `ℕ ⊕ ℕ`
into a product of two `infinitePi` measures.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N7

open GrowthFragmentationMartingales

/-- The law of an i.i.d. sequence of copies of `A` under `μ`. -/
noncomputable def nodeMarkLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ) :
    Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => μ.map A

theorem isAreaMarked_map_marks_eq {c' : Characteristics} {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {A : Ω → ℝ} {η : Ω' → Path} {ζ : Ω' → ℝ≥0∞}
    {Z : Ω' → ℕ → ℝ} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    (h : IsAreaMarked c' μ A η ζ Z ν) (hA : Measurable A) :
    ν.map Z = nodeMarkLaw μ A := by
  rw [h.law_marks]
  unfold nodeMarkLaw
  simpa only [Function.comp_def] using
    (Measure.infinitePi_map_pi (fun _ : ℕ => μ) (f := fun _ (ω : Ω) => A ω) (fun _ => hA))

theorem isAreaMarked_ae_marks_nonneg {c' : Characteristics} {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {A : Ω → ℝ} {η : Ω' → Path}
    {ζ : Ω' → ℝ≥0∞} {Z : Ω' → ℕ → ℝ} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    (h : IsAreaMarked c' μ A η ζ Z ν) (hA : Measurable A) (hA0 : ∀ ω, 0 ≤ A ω) :
    ∀ᵐ w ∂ν, ∀ j, 0 ≤ Z w j := by
  have hlaw := isAreaMarked_map_marks_eq h hA
  have hQ : ∀ᵐ z ∂nodeMarkLaw μ A, ∀ j, 0 ≤ z j := by
    rw [ae_all_iff]
    intro j
    have hcoord : (nodeMarkLaw μ A).map (fun z : ℕ → ℝ => z j) = μ.map A := by
      unfold nodeMarkLaw
      rw [Measure.infinitePi_map_eval]
    have h1 : ∀ᵐ y ∂(μ.map A), 0 ≤ y := by
      rw [ae_map_iff hA.aemeasurable measurableSet_Ici]
      filter_upwards with ω
      exact hA0 ω
    rw [← ae_map_iff (measurable_pi_apply j).aemeasurable measurableSet_Ici, hcoord]
    exact h1
  have hQ' : ∀ᵐ z ∂(ν.map Z), ∀ j, 0 ≤ z j := by
    rwa [hlaw]
  exact ae_of_ae_map h.measurable_marks.aemeasurable hQ'

/-- Almost-sure finiteness of a weighted sum of i.i.d. nonnegative integrable marks with
summable deterministic weights. -/
theorem ae_tsum_mul_ofReal_lt_top {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hint : (∫⁻ z, ENNReal.ofReal z ∂ρ) ≠ ⊤) {w : ℕ → ℝ≥0∞} (hw : (∑' j, w j) ≠ ⊤) :
    ∀ᵐ Z ∂(Measure.infinitePi fun _ : ℕ => ρ), (∑' j, w j * ENNReal.ofReal (Z j)) ≠ ⊤ := by
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => ρ
  let F (Z : ℕ → ℝ) : ℝ≥0∞ := ∑' j, w j * ENNReal.ofReal (Z j)
  have hF : Measurable F := Measurable.tsum fun j =>
    measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_pi_apply j))
  have hlin : ∫⁻ Z, F Z ∂Q = (∑' j, w j) * (∫⁻ z, ENNReal.ofReal z ∂ρ) := by
    have hmea : ∀ j, AEMeasurable (fun Z : ℕ → ℝ => w j * ENNReal.ofReal (Z j)) Q := fun j =>
      (measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_pi_apply j))).aemeasurable
    have hterm (j : ℕ) :
        ∫⁻ a, w j * ENNReal.ofReal (a j) ∂Q = w j * (∫⁻ z, ENNReal.ofReal z ∂ρ) := by
      have hgj : Measurable (fun a : ℕ → ℝ => a j) := measurable_pi_apply j
      have hof : Measurable (fun a : ℕ → ℝ => ENNReal.ofReal (a j)) :=
        ENNReal.measurable_ofReal.comp hgj
      rw [lintegral_const_mul _ hof, ← lintegral_map ENNReal.measurable_ofReal hgj,
        Measure.infinitePi_map_eval (fun _ : ℕ => ρ) j]
    simp only [F]
    rw [lintegral_tsum hmea]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right]
  have hlt : ∫⁻ Z, F Z ∂Q ≠ ⊤ := by
    rw [hlin]
    exact ENNReal.mul_ne_top hw hint
  exact (ae_lt_top hF hlt).mono fun Z hZ => hZ.ne

/-- Splitting an `infinitePi` over `ℕ ⊕ ℕ` into the product of the two `infinitePi` laws. -/
theorem infinitePi_sumEquivProd (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    (Measure.infinitePi (fun _ : ℕ ⊕ ℕ => ρ)).map (Equiv.sumArrowEquivProdArrow ℕ ℕ ℝ) =
      (Measure.infinitePi (fun _ : ℕ => ρ)).prod (Measure.infinitePi (fun _ : ℕ => ρ)) := by
  classical
  let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => ρ
  let Q' : Measure (ℕ ⊕ ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ⊕ ℕ => ρ
  let e : (ℕ → ℝ) × (ℕ → ℝ) ≃ (ℕ ⊕ ℕ → ℝ) := (Equiv.sumArrowEquivProdArrow ℕ ℕ ℝ).symm
  have he_meas : Measurable e := by
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | inl j => exact (measurable_pi_apply j).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have he_symm_meas : Measurable e.symm := by
    apply Measurable.prodMk
    · exact measurable_pi_iff.mpr fun j => measurable_pi_apply (Sum.inl j)
    · exact measurable_pi_iff.mpr fun j => measurable_pi_apply (Sum.inr j)
  have happly_inl (p : (ℕ → ℝ) × (ℕ → ℝ)) (j : ℕ) : e p (Sum.inl j) = p.1 j := rfl
  have happly_inr (p : (ℕ → ℝ) × (ℕ → ℝ)) (j : ℕ) : e p (Sum.inr j) = p.2 j := rfl
  have he : (Q.prod Q).map e = Q' := by
    apply Measure.eq_infinitePi
    intro s t ht
    have hpre : e ⁻¹' (Set.pi (s : Set (ℕ ⊕ ℕ)) t) =
        (Set.pi (s.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)) (fun j => t (Sum.inl j))) ×ˢ
        (Set.pi (s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)) (fun j => t (Sum.inr j))) := by
      ext p
      simp only [mem_preimage, Set.mem_pi, mem_prod]
      constructor
      · intro h
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · rw [← happly_inl]; exact h (Sum.inl j) (Finset.mem_preimage.mp hj)
        · rw [← happly_inr]; exact h (Sum.inr j) (Finset.mem_preimage.mp hj)
      · rintro ⟨h₁, h₂⟩ i hi
        cases i with
        | inl j => rw [happly_inl]; exact h₁ j (Finset.mem_preimage.mpr hi)
        | inr j => rw [happly_inr]; exact h₂ j (Finset.mem_preimage.mpr hi)
    rw [Measure.map_apply he_meas (MeasurableSet.pi (s.countable_toSet) fun _ _ => ht _), hpre,
      Measure.prod_prod]
    rw [Measure.infinitePi_pi _ (fun j _ => ht (Sum.inl j)),
      Measure.infinitePi_pi _ (fun j _ => ht (Sum.inr j))]
    let s₁ : Finset ℕ := s.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
    let s₂ : Finset ℕ := s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
    have hdisj : Disjoint (s₁.map ⟨Sum.inl, Sum.inl_injective⟩) (s₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
      obtain ⟨a, _, rfl⟩ := hx₁
      obtain ⟨b, _, hb⟩ := hx₂
      exact Sum.inl_ne_inr hb.symm
    have hunion : s₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ s₂.map ⟨Sum.inr, Sum.inr_injective⟩ = s := by
      ext x
      simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
      cases x with
      | inl j => simp [s₁]
      | inr j => simp [s₂]
    change (∏ j ∈ s₁, ρ (t (Sum.inl j))) * (∏ j ∈ s₂, ρ (t (Sum.inr j))) = ∏ i ∈ s, ρ (t i)
    rw [← hunion, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
    rfl
  have hfinal : Q'.map e.symm = Q.prod Q := by
    calc Q'.map e.symm = ((Q.prod Q).map e).map e.symm := by rw [he]
      _ = (Q.prod Q).map (e.symm ∘ e) := by rw [Measure.map_map he_symm_meas he_meas]
      _ = Q.prod Q := by simp
  simpa only [Q, Q', e, Equiv.symm_symm] using hfinal

end GrowthFragmentationArea.N7
