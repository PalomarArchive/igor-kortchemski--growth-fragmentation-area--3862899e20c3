/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N2Area
public import GrowthFragmentationArea.Nodes.N11Series
public import GrowthFragmentationArea.Nodes.N15Scaling
public import GrowthFragmentationMartingales.Proofs.Area.AreaConditioning
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

/-!
# Node N13: generation decomposition of the intrinsic area

This file splits the Ulam tree at generation `m` and identifies the joint law of the
preceding generations and of the unit intrinsic areas of the generation-`m` subtrees.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N13

open GrowthFragmentationMartingales

/-- The map from the two blocks (prefix and generation-`m` subtrees) back to the Ulam tree. -/
noncomputable def genIndexFun (m : ℕ) :
    {v : Ulam // v.length < m} ⊕ ({u : Ulam // u.length = m} × Ulam) → Ulam
  | Sum.inl s => s.1
  | Sum.inr p => p.2 ++ p.1.1

theorem genIndexFun_bijective (m : ℕ) : Function.Bijective (genIndexFun m) := by
  constructor
  · rintro (s | ⟨u, w⟩) (s' | ⟨u', w'⟩) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have hlen := congrArg List.length h
      simp only [genIndexFun, List.length_append] at hlen
      have := s.2
      omega
    · have hlen := congrArg List.length h
      simp only [genIndexFun, List.length_append] at hlen
      have := s'.2
      omega
    · simp only [genIndexFun] at h
      have hlen := congrArg List.length h
      simp only [List.length_append] at hlen
      have hdrop : ∀ (v : Ulam) (u : {u : Ulam // u.length = m}) (w : Ulam),
          w ++ u.1 = v → u.1 = v.drop (v.length - m) := by
        intro v u w hv
        subst hv
        have hsub : (w ++ u.1).length - m = w.length := by
          simp only [List.length_append]
          omega
        rw [hsub]
        exact List.drop_left.symm
      have hu : u = u' := by
        apply Subtype.ext
        calc u.1 = (w ++ u.1).drop ((w ++ u.1).length - m) := by
              simp only [List.length_append]
              rw [show w.length + u.1.length - m = w.length by omega, List.drop_left]
          _ = (w' ++ u'.1).drop ((w' ++ u'.1).length - m) := by rw [h]
          _ = u'.1 := by
              simp only [List.length_append]
              rw [show w'.length + u'.1.length - m = w'.length by omega, List.drop_left]
      have hw : w = w' := by
        have hh : w ++ u.1 = w' ++ u.1 := by simpa [hu] using h
        exact List.append_cancel_right hh
      rw [hu, hw]
  · intro v
    by_cases hv : v.length < m
    · exact ⟨Sum.inl ⟨v, hv⟩, rfl⟩
    · refine ⟨Sum.inr (⟨v.drop (v.length - m), by
          rw [List.length_drop]
          omega⟩, v.take (v.length - m)), ?_⟩
      simp only [genIndexFun]
      exact List.take_append_drop (v.length - m) v

/-- Splitting the Ulam tree at generation `m`: words of length `< m`, and words written
uniquely as `w ++ u` with `|u| = m`. -/
noncomputable def genIndexEquiv (m : ℕ) :
    Ulam ≃ {v : Ulam // v.length < m} ⊕ ({u : Ulam // u.length = m} × Ulam) :=
  (Equiv.ofBijective (genIndexFun m) (genIndexFun_bijective m)).symm

@[simp] theorem genIndexEquiv_symm_apply_inl {m : ℕ} (s : {v : Ulam // v.length < m}) :
    (genIndexEquiv m).symm (Sum.inl s) = s.1 := rfl

@[simp] theorem genIndexEquiv_symm_apply_inr {m : ℕ}
    (p : {u : Ulam // u.length = m} × Ulam) :
    (genIndexEquiv m).symm (Sum.inr p) = p.2 ++ p.1.1 := rfl

@[simp] theorem genIndexEquiv_apply_inl {m : ℕ} (s : {v : Ulam // v.length < m}) :
    genIndexEquiv m s.1 = Sum.inl s := by
  rw [← (genIndexEquiv m).apply_symm_apply (Sum.inl s), genIndexEquiv_symm_apply_inl]

@[simp] theorem genIndexEquiv_apply_inr {m : ℕ}
    (p : {u : Ulam // u.length = m} × Ulam) :
    genIndexEquiv m (p.2 ++ p.1.1) = Sum.inr p := by
  rw [← (genIndexEquiv m).apply_symm_apply (Sum.inr p), genIndexEquiv_symm_apply_inr]

/-- The product measure on a sum of two index types splits as the product of the two product
measures. -/
theorem infinitePi_map_sumPiEquivProdPi {α β E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun _ : α ⊕ β => ν)).map
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => E)) =
      (Measure.infinitePi (fun _ : α => ν)).prod
        (Measure.infinitePi (fun _ : β => ν)) := by
  let μ := Measure.infinitePi (fun _ : α ⊕ β => ν)
  let μα := Measure.infinitePi (fun _ : α => ν)
  let μβ := Measure.infinitePi (fun _ : β => ν)
  let fL : (α ⊕ β → E) → (α → E) := fun D a => D (Sum.inl a)
  let fR : (α ⊕ β → E) → (β → E) := fun D b => D (Sum.inr b)
  have hX : iIndepFun (fun (x : α ⊕ β) (D : α ⊕ β → E) => D x) μ := by
    simpa using (iIndepFun_infinitePi (P := fun _ : α ⊕ β => ν)
      (X := fun _ x => x) (by fun_prop))
  have hmeas (x : α ⊕ β) : Measurable (fun D : α ⊕ β → E => D x) := measurable_pi_apply x
  have hdisj : Disjoint (Set.range (Sum.inl : α → α ⊕ β))
      (Set.range (Sum.inr : β → α ⊕ β)) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    simp at hb
  have hind := hX.indepFun_set (Set.range (Sum.inl : α → α ⊕ β))
    (Set.range (Sum.inr : β → α ⊕ β)) hdisj hmeas
  let eL : α ≃ Set.range (Sum.inl : α → α ⊕ β) :=
    Equiv.ofInjective (Sum.inl : α → α ⊕ β) Sum.inl_injective
  let eR : β ≃ Set.range (Sum.inr : β → α ⊕ β) :=
    Equiv.ofInjective (Sum.inr : β → α ⊕ β) Sum.inr_injective
  let φL : (Set.range (Sum.inl : α → α ⊕ β) → E) ≃ᵐ (α → E) :=
    MeasurableEquiv.piCongrLeft (fun _ : α => E) eL.symm
  let φR : (Set.range (Sum.inr : β → α ⊕ β) → E) ≃ᵐ (β → E) :=
    MeasurableEquiv.piCongrLeft (fun _ : β => E) eR.symm
  have hφLeq : (φL : (Set.range (Sum.inl : α → α ⊕ β) → E) → (α → E)) ∘
        (fun (D : α ⊕ β → E) (r : Set.range (Sum.inl : α → α ⊕ β)) => D r.1) = fL := by
    funext D a
    change (MeasurableEquiv.piCongrLeft (fun _ : α => E) eL.symm)
      (fun r : Set.range (Sum.inl : α → α ⊕ β) => D r.1) a = D (Sum.inl a)
    rw [MeasurableEquiv.coe_piCongrLeft]
    have h := Equiv.piCongrLeft_apply_apply (fun _ : α => E) eL.symm
      (fun r : Set.range (Sum.inl : α → α ⊕ β) => D r.1) (eL a)
    simpa [eL] using h
  have hφReq : (φR : (Set.range (Sum.inr : β → α ⊕ β) → E) → (β → E)) ∘
        (fun (D : α ⊕ β → E) (r : Set.range (Sum.inr : β → α ⊕ β)) => D r.1) = fR := by
    funext D b
    change (MeasurableEquiv.piCongrLeft (fun _ : β => E) eR.symm)
      (fun r : Set.range (Sum.inr : β → α ⊕ β) => D r.1) b = D (Sum.inr b)
    rw [MeasurableEquiv.coe_piCongrLeft]
    have h := Equiv.piCongrLeft_apply_apply (fun _ : β => E) eR.symm
      (fun r : Set.range (Sum.inr : β → α ⊕ β) => D r.1) (eR b)
    simpa [eR] using h
  have hind' : IndepFun fL fR μ := by
    have hc := hind.comp φL.measurable φR.measurable
    simpa only [hφLeq, hφReq] using hc
  have hmL : Measurable fL :=
    measurable_pi_iff.mpr fun a => measurable_pi_apply (Sum.inl a)
  have hmR : Measurable fR :=
    measurable_pi_iff.mpr fun b => measurable_pi_apply (Sum.inr b)
  have hlawL : μ.map fL = μα := by
    simpa [μ, μα, fL] using (Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : α ⊕ β => ν) (f := Sum.inl) Sum.inl_injective)
  have hlawR : μ.map fR = μβ := by
    simpa [μ, μβ, fR] using (Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : α ⊕ β => ν) (f := Sum.inr) Sum.inr_injective)
  apply Measure.ext_prod
  intro s t hs ht
  have hpre : (MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => E)) ⁻¹' (s ×ˢ t) =
      fL ⁻¹' s ∩ fR ⁻¹' t := by
    ext D
    simp [fL, fR, MeasurableEquiv.sumPiEquivProdPi]
  rw [Measure.map_apply (MeasurableEquiv.sumPiEquivProdPi _).measurable (hs.prod ht), hpre,
    hind'.measure_inter_preimage_eq_mul s t hs ht]
  rw [show μ (fL ⁻¹' s) = μα s from by rw [← hlawL, Measure.map_apply hmL hs],
    show μ (fR ⁻¹' t) = μβ t from by rw [← hlawR, Measure.map_apply hmR ht]]
  rw [Measure.prod_prod]

/-- The splitting of the Ulam-tree product measure at generation `m`: the drivers of words
of length `< m` and the independent arrays of drivers in the subtrees rooted at generation `m`
have the product law. -/
theorem map_infinitePi_genIndex {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (m : ℕ) :
    (Measure.infinitePi (fun _ : Ulam => ν)).map
        (fun (D : Ulam → E) =>
          (fun s : {v : Ulam // v.length < m} => D s.1,
            fun (u : {u : Ulam // u.length = m}) (w : Ulam) => D (w ++ u.1))) =
      (Measure.infinitePi (fun _ : {v : Ulam // v.length < m} => ν)).prod
        (Measure.infinitePi (fun _ : {u : Ulam // u.length = m} =>
          Measure.infinitePi (fun _ : Ulam => ν))) := by
  let α := {v : Ulam // v.length < m}
  let ι := {u : Ulam // u.length = m}
  let φ1 : (Ulam → E) ≃ᵐ ((α ⊕ (ι × Ulam)) → E) :=
    MeasurableEquiv.piCongrLeft (fun _ : α ⊕ (ι × Ulam) => E) (genIndexEquiv m)
  let φ2 : ((α ⊕ (ι × Ulam)) → E) ≃ᵐ ((α → E) × ((ι × Ulam) → E)) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ (ι × Ulam) => E)
  let φ3 : ((α → E) × ((ι × Ulam) → E)) ≃ᵐ ((α → E) × (ι → Ulam → E)) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl (α → E)) (MeasurableEquiv.curry ι Ulam E)
  have h1 : (Measure.infinitePi (fun _ : Ulam => ν)).map φ1 =
      Measure.infinitePi (fun _ : α ⊕ (ι × Ulam) => ν) := by
    simpa [φ1, α, ι] using (Measure.infinitePi_map_piCongrLeft
      (X := fun _ : α ⊕ (ι × Ulam) => E) (μ := fun _ : α ⊕ (ι × Ulam) => ν) (genIndexEquiv m))
  have h2 : (Measure.infinitePi (fun _ : α ⊕ (ι × Ulam) => ν)).map φ2 =
      (Measure.infinitePi (fun _ : α => ν)).prod
        (Measure.infinitePi (fun _ : ι × Ulam => ν)) := by
    simpa [φ2, α, ι] using (infinitePi_map_sumPiEquivProdPi (α := α) (β := ι × Ulam)
      (E := E) ν)
  have h3 : ((Measure.infinitePi (fun _ : α => ν)).prod
        (Measure.infinitePi (fun _ : ι × Ulam => ν))).map φ3 =
      (Measure.infinitePi (fun _ : α => ν)).prod
        (Measure.infinitePi (fun _ : ι => Measure.infinitePi (fun _ : Ulam => ν))) := by
    rw [show (φ3 : ((α → E) × ((ι × Ulam) → E)) → ((α → E) × (ι → Ulam → E))) =
      Prod.map id (MeasurableEquiv.curry ι Ulam E) from rfl]
    rw [← Measure.map_prod_map (Measure.infinitePi (fun _ : α => ν))
      (Measure.infinitePi (fun _ : ι × Ulam => ν)) measurable_id
      (MeasurableEquiv.curry ι Ulam E).measurable, Measure.map_id]
    congr 1
    simpa [ι] using (Measure.infinitePi_map_curry (ι := ι) (κ := Ulam) (X := E)
      (fun _ _ => ν))
  have hfun : (φ3 : _ → _) ∘ (φ2 : _ → _) ∘ (φ1 : _ → _) =
      (fun (D : Ulam → E) =>
        (fun s : α => D s.1, fun (u : ι) (w : Ulam) => D (w ++ u.1))) := by
    funext D
    apply Prod.ext
    · funext s
      change (MeasurableEquiv.piCongrLeft (fun _ : α ⊕ (ι × Ulam) => E) (genIndexEquiv m) D)
        (Sum.inl s) = D s.1
      rw [MeasurableEquiv.coe_piCongrLeft, ← genIndexEquiv_apply_inl s]
      exact Equiv.piCongrLeft_apply_apply (fun _ : α ⊕ (ι × Ulam) => E) (genIndexEquiv m) D s.1
    · funext u w
      change (MeasurableEquiv.piCongrLeft (fun _ : α ⊕ (ι × Ulam) => E) (genIndexEquiv m) D)
        (Sum.inr (u, w)) = D (w ++ u.1)
      rw [MeasurableEquiv.coe_piCongrLeft, ← genIndexEquiv_apply_inr (u, w)]
      exact Equiv.piCongrLeft_apply_apply (fun _ : α ⊕ (ι × Ulam) => E) (genIndexEquiv m) D (w ++ u.1)
  calc
    (Measure.infinitePi (fun _ : Ulam => ν)).map
        (fun (D : Ulam → E) =>
          (fun s : {v : Ulam // v.length < m} => D s.1,
            fun (u : {u : Ulam // u.length = m}) (w : Ulam) => D (w ++ u.1)))
        = (Measure.infinitePi (fun _ : Ulam => ν)).map (φ3 ∘ φ2 ∘ φ1) := by rw [hfun]
    _ = (((Measure.infinitePi (fun _ : Ulam => ν)).map φ1).map φ2).map φ3 := by
      conv_lhs => rw [← Function.comp_assoc]
      rw [← Measure.map_map (φ3.measurable.comp φ2.measurable) φ1.measurable,
        ← Measure.map_map φ3.measurable φ2.measurable]
    _ = _ := by rw [h1, h2, h3]

end GrowthFragmentationArea.N13
