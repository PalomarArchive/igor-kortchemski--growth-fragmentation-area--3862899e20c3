/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N7.MarkLaw
public import GrowthFragmentationMartingales.Proofs.L32.Reindex

/-!
# Product laws for the N7 marked sums

A measurable choice of distinct coordinates of an i.i.d. family preserves its law.
Extra independent coordinates supply marks to slots whose weights vanish.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace GrowthFragmentationArea.N7

/-- A sequence of real-valued marks indexed by jump rank. -/
abbrev Marks := ℕ → ℝ

/-- The law of an independent sequence with common mark law `ρ`. -/
noncomputable def iidMarks (ρ : Measure ℝ) : Measure Marks :=
  Measure.infinitePi fun _ : ℕ => ρ

/-- Sum the nonnegative parts of the marks against their rank weights. -/
noncomputable def weightedMarks (w : ℕ → ℝ≥0∞) (Z : Marks) : ℝ≥0∞ :=
  ∑' j, w j * ENNReal.ofReal (Z j)

theorem measurable_weightedMarks {X : Type*} [MeasurableSpace X] {w : X → ℕ → ℝ≥0∞}
    {Z : X → Marks} (hw : ∀ j, Measurable (fun x => w x j)) (hZ : Measurable Z) :
    Measurable (fun x => weightedMarks (w x) (Z x)) :=
  Measurable.tsum fun j => (hw j).mul ((measurable_pi_apply j).comp hZ).ennreal_ofReal

theorem ae_prod_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {Q : Measure Y} [SFinite Q] {p : X → Prop}
    (h : ∀ᵐ a ∂P, p a) : ∀ᵐ v ∂P.prod Q, p v.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

theorem ae_weightedMarks_ne_top {X : Type*} [MeasurableSpace X]
    {P : Measure X} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hint : (∫⁻ z, ENNReal.ofReal z ∂ρ) ≠ ⊤)
    {w : X → ℕ → ℝ≥0∞} (hw : ∀ j, Measurable (fun a => w a j))
    (hfin : ∀ᵐ a ∂P, (∑' j, w a j) ≠ ⊤) :
    ∀ᵐ v ∂P.prod (iidMarks ρ), weightedMarks (w v.1) v.2 ≠ ⊤ := by
  let : IsProbabilityMeasure (iidMarks ρ) := by unfold iidMarks; infer_instance
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun
      (measurable_weightedMarks (fun j => (hw j).comp measurable_fst) measurable_snd)
      measurable_const).compl).mpr
  filter_upwards [hfin] with a ha
  exact ae_tsum_mul_ofReal_lt_top hint ha

open GrowthFragmentationMartingales.N6 (map_prod_reindex)

local instance nodeSumMeasurableSingletonClass {I J : Type*}
    [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I]
    [MeasurableSingletonClass J] : MeasurableSingletonClass (I ⊕ J) := ⟨fun z => by
  cases z with
  | inl i =>
    rw [← Set.image_singleton]
    exact (measurableSet_singleton i).inl_image
  | inr j =>
    rw [← Set.image_singleton]
    exact (measurableSet_singleton j).inr_image⟩

/-- Replace reindexed marks by two independent families. On the full-measure set
where the weighted identity holds, inactive slots may be filled arbitrarily. -/
theorem map_split_weightedMarks {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (ρ : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]
    (left right : X → ℕ → ℝ≥0∞)
    (hl : ∀ j, Measurable (fun a => left a j)) (hr : ∀ j, Measurable (fun a => right a j))
    (select : X → (ℕ ⊕ ℕ) → ℕ) (hselect : ∀ i, Measurable (fun a => select a i))
    (active : X → (ℕ ⊕ ℕ) → Prop) (hactive : ∀ i, MeasurableSet {a | active a i})
    (hinj : ∀ a, InjOn (select a) {i | active a i})
    (F : ℝ≥0∞ → ℝ≥0∞ → Y) (hF : Measurable (Function.uncurry F))
    (H : X × Marks → Y) (hH : Measurable H)
    (hsplit : ∀ᵐ a ∂P, ∀ (Z : Marks) (Z' : (ℕ ⊕ ℕ) → ℝ),
      (∀ i, active a i → Z' i = Z (select a i)) →
      H (a, Z) = F (weightedMarks (left a) (Z' ∘ Sum.inl))
        (weightedMarks (right a) (Z' ∘ Sum.inr))) :
    (P.prod (iidMarks ρ)).map H =
      (P.prod ((iidMarks ρ).prod (iidMarks ρ))).map
        (fun v => F (weightedMarks (left v.1) v.2.1) (weightedMarks (right v.1) v.2.2)) := by
  classical
  let J := (ℕ ⊕ ℕ) ⊕ ℕ
  let Q : Measure (J → ℝ) := Measure.infinitePi fun _ => ρ
  let pick (a : X) (i : ℕ ⊕ ℕ) : J := if active a i then Sum.inr (select a i) else Sum.inl i
  have hp (i : ℕ ⊕ ℕ) : Measurable (fun a => pick a i) :=
    (measurable_inr.comp (hselect i)).ite (hactive i) measurable_const
  have hi (a : X) : Function.Injective (pick a) := by
    intro i j h
    by_cases hia : active a i <;> by_cases hja : active a j
    · exact hinj a hia hja (Sum.inr.inj (by simpa only [pick, ite_eq_left hia, ite_eq_left hja] using h))
    · simp [pick, hia, hja] at h
    · simp [pick, hia, hja] at h
    · exact Sum.inl.inj (by simpa only [pick, ite_eq_right hia, ite_eq_right hja] using h)
  let orig (v : X × (J → ℝ)) : X × Marks := (v.1, v.2 ∘ Sum.inr)
  let split (v : X × (J → ℝ)) : X × ((ℕ ⊕ ℕ) → ℝ) := (v.1, v.2 ∘ pick v.1)
  have horig : Measurable orig := measurable_fst.prodMk
    (measurable_pi_iff.mpr fun j => (measurable_pi_apply (Sum.inr j : J)).comp measurable_snd)
  have hsplitm : Measurable split := by
    have he : Measurable (fun p : (J → ℝ) × J => p.1 p.2) :=
      measurable_from_prod_countable_left fun j => measurable_pi_apply j
    exact measurable_fst.prodMk (measurable_pi_iff.mpr fun i => he.comp
      (measurable_snd.prodMk ((hp i).comp measurable_fst)))
  have homap : (P.prod Q).map orig = P.prod (iidMarks ρ) :=
    map_prod_reindex P ρ (fun (_ : X) (j : ℕ) => (Sum.inr j : J)) (fun _ => measurable_const)
      (fun _ => Sum.inr_injective)
  have hsmap : (P.prod Q).map split = P.prod (Measure.infinitePi fun _ : ℕ ⊕ ℕ => ρ) :=
    map_prod_reindex P ρ pick hp hi
  let pair := Equiv.sumArrowEquivProdArrow ℕ ℕ ℝ
  have hpair : Measurable pair := Measurable.prodMk
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (Sum.inl j))
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (Sum.inr j))
  let G (v : X × (Marks × Marks)) :=
    F (weightedMarks (left v.1) v.2.1) (weightedMarks (right v.1) v.2.2)
  have hG : Measurable G := hF.comp
    ((measurable_weightedMarks (fun j => (hl j).comp measurable_fst) measurable_snd.fst).prodMk
      (measurable_weightedMarks (fun j => (hr j).comp measurable_fst) measurable_snd.snd))
  have hpairmap : (P.prod (Measure.infinitePi fun _ : ℕ ⊕ ℕ => ρ)).map (Prod.map id pair) =
      P.prod ((iidMarks ρ).prod (iidMarks ρ)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hpair, Measure.map_id, infinitePi_sumEquivProd]
    rfl
  have heq : H ∘ orig =ᵐ[P.prod Q] (G ∘ Prod.map id pair) ∘ split := by
    let : IsProbabilityMeasure Q := by unfold Q; infer_instance
    filter_upwards [ae_prod_left (Q := Q) hsplit] with v hv
    exact hv (v.2 ∘ Sum.inr) (v.2 ∘ pick v.1) fun i hi' => by
      simp only [Function.comp_apply, pick, ite_eq_left hi']
  rw [← homap, Measure.map_map hH horig, Measure.map_congr heq,
    ← Measure.map_map (hG.comp (measurable_id.prodMap hpair)) hsplitm, hsmap,
    ← Measure.map_map hG (measurable_id.prodMap hpair), hpairmap]

/-- Group the independent path and mark of each observation. -/
theorem map_independent_weightedMarks {X Y A B : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace A] [MeasurableSpace B] (P : Measure X) (R : Measure Y) (Q : Measure Marks)
    [IsFiniteMeasure P] [IsFiniteMeasure R] [IsFiniteMeasure Q]
    (F : X × Marks → A) (G : Y × Marks → B) (hF : Measurable F) (hG : Measurable G) :
    ((P.prod R).prod (Q.prod Q)).map (fun v => (F (v.1.1, v.2.1), G (v.1.2, v.2.2))) =
      ((P.prod Q).map F).prod ((R.prod Q).map G) := by
  let shuffle (v : (X × Y) × (Marks × Marks)) : (X × Marks) × (Y × Marks) :=
    ((v.1.1, v.2.1), (v.1.2, v.2.2))
  have hs : Measurable shuffle :=
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)
  have hm : ((P.prod R).prod (Q.prod Q)).map shuffle = (P.prod Q).prod (R.prod Q) := by
    apply Measure.ext_prod
    intro U V hU hV
    rw [Measure.map_apply hs (hU.prod hV), Measure.prod_prod,
      Measure.prod_apply (hs (hU.prod hV))]
    have hsection (a : X × Y) :
        (Q.prod Q) (Prod.mk a ⁻¹' (shuffle ⁻¹' (U ×ˢ V))) =
          Q (Prod.mk a.1 ⁻¹' U) * Q (Prod.mk a.2 ⁻¹' V) := by
      rw [show Prod.mk a ⁻¹' (shuffle ⁻¹' (U ×ˢ V)) =
          (Prod.mk a.1 ⁻¹' U) ×ˢ (Prod.mk a.2 ⁻¹' V) by ext; rfl, Measure.prod_prod]
    simp_rw [hsection]
    have hu := measurable_measure_prodMk_left (ν := Q) hU
    have hv := measurable_measure_prodMk_left (ν := Q) hV
    rw [lintegral_prod_mul hu.aemeasurable hv.aemeasurable, ← Measure.prod_apply hU,
      ← Measure.prod_apply hV]
  change (((P.prod R).prod (Q.prod Q)).map (Prod.map F G ∘ shuffle)) = _
  rw [← Measure.map_map (hF.prodMap hG) hs, hm, ← Measure.map_prod_map _ _ hF hG]

end GrowthFragmentationArea.N7
