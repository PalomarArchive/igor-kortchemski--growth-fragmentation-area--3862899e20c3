/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N13.AreaLaw
public import GrowthFragmentationArea.Nodes.N13.MonotoneDeriv
public import GrowthFragmentationArea.Nodes.N11Series
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Node N13: conditional laws of the intrinsic area and density estimates

This file identifies the conditional law of the intrinsic area given the preceding drivers
and proves joint measurability of the weighted density.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N13

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 GrowthFragmentationMartingales.N20 GrowthFragmentationMartingales.N26

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

theorem measurable_weightedSum_apply {ι : Type*} [Countable ι] (m : ℝ) (x : ι → ℝ) :
    Measurable fun z : ι → ℝ => weightedSum m x z := by
  unfold weightedSum
  exact ENNReal.measurable_toReal.comp (Measurable.tsum fun i =>
    measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_pi_apply i)))

theorem measurable_weightedSum_comp {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {A : Ω → ℝ} (hA : Measurable A) (m : ℝ) (x : ι → ℝ) :
    Measurable fun w : ι → Ω => weightedSum m x (fun i => A (w i)) :=
  (measurable_weightedSum_apply m x).comp (measurable_pi_iff.mpr fun i => hA.comp (measurable_pi_apply i))

theorem weightedLaw_eq_map_infinitePi {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A) [Countable ι] (m : ℝ) (x : ι → ℝ) :
    weightedLaw μ A m x =
      (Measure.infinitePi (fun _ : ι => μ.map A)).map (fun z : ι → ℝ => weightedSum m x z) := by
  unfold weightedLaw
  have hcoord : (Measure.infinitePi (fun _ : ι => μ)).map
      (fun w : ι → Ω => fun i => A (w i)) =
      Measure.infinitePi (fun _ : ι => μ.map A) := by
    simpa using (Measure.infinitePi_map_pi (μ := fun _ : ι => μ) (f := fun _ : ι => A)
      (fun _ => hA))
  rw [← hcoord]
  exact (Measure.map_map (measurable_weightedSum_apply m x)
    (measurable_pi_iff.mpr fun i => hA.comp (measurable_pi_apply i))).symm

theorem weightedLaw_equiv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Ω → ℝ} (hA : Measurable A) {ι κ : Type*} [Countable ι] [Countable κ] (e : ι ≃ κ)
    (m : ℝ) (x : κ → ℝ) :
    weightedLaw μ A m (fun i => x (e i)) = weightedLaw μ A m x := by
  unfold weightedLaw
  let T : (ι → Ω) → (κ → Ω) := fun w k => w (e.symm k)
  have hT : Measurable T := measurable_pi_iff.mpr fun k => measurable_pi_apply (e.symm k)
  have hsum : ∀ w : ι → Ω,
      weightedSum m (fun i => x (e i)) (fun i => A (w i)) =
        weightedSum m x (fun k => A (T w k)) := by
    intro w
    unfold weightedSum T
    congr 1
    simpa [Equiv.symm_apply_apply] using (e.tsum_eq (fun k : κ =>
      ENNReal.ofReal (x k ^ m) * ENNReal.ofReal (A (w (e.symm k)))))
  have hmap : (Measure.infinitePi (fun _ : ι => μ)).map T =
      Measure.infinitePi (fun _ : κ => μ) := by
    simpa [T] using (Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ι => μ) (f := e.symm) e.symm.injective)
  have hcomp : (fun w : ι → Ω =>
      weightedSum m (fun i => x (e i)) (fun i => A (w i))) =
      (fun z : κ → Ω => weightedSum m x (fun k => A (z k))) ∘ T := by
    funext w
    exact hsum w
  rw [hcomp]
  have hg : Measurable fun z : κ → Ω => weightedSum m x (fun k => A (z k)) :=
    (measurable_weightedSum_apply m x).comp
      (measurable_pi_iff.mpr fun k => hA.comp (measurable_pi_apply k))
  calc
    Measure.map ((fun z : κ → Ω => weightedSum m x (fun k => A (z k))) ∘ T)
        (Measure.infinitePi (fun _ : ι => μ))
        = Measure.map (fun z : κ → Ω => weightedSum m x (fun k => A (z k)))
            (Measure.map T (Measure.infinitePi (fun _ : ι => μ))) :=
          (Measure.map_map hg hT).symm
    _ = Measure.map (fun z : κ → Ω => weightedSum m x (fun k => A (z k)))
          (Measure.infinitePi (fun _ : κ => μ)) := by rw [hmap]
    _ = weightedLaw μ A m x := rfl

end GrowthFragmentationArea.N13

namespace GrowthFragmentationArea.N13

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 GrowthFragmentationMartingales.N20 GrowthFragmentationMartingales.N26

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

theorem measurable_weightedLaw_cdf {ι : Type*} [Countable ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A) (m : ℝ) :
    Measurable fun p : (ι → ℝ) × ℝ => ((weightedLaw μ A m p.1) (Iic p.2)).toReal := by
  let η := Measure.infinitePi (fun _ : ι => μ)
  let F : ((ι → ℝ) × ℝ) × (ι → Ω) → ℝ≥0∞ := fun q =>
    if weightedSum m q.1.1 (fun i => A (q.2 i)) ≤ q.1.2 then 1 else 0
  have hsum : Measurable fun q : ((ι → ℝ) × ℝ) × (ι → Ω) =>
      weightedSum m q.1.1 (fun i => A (q.2 i)) := by
    unfold weightedSum
    exact ENNReal.measurable_toReal.comp (Measurable.tsum fun i =>
      (ENNReal.measurable_ofReal.comp
        (((measurable_pi_apply i).comp measurable_fst).comp measurable_fst |>.pow_const m)).mul
        (ENNReal.measurable_ofReal.comp (hA.comp ((measurable_pi_apply i).comp measurable_snd))))
  have hFmeas : Measurable F :=
    Measurable.ite (measurableSet_le hsum (measurable_snd.comp measurable_fst))
      measurable_const measurable_const
  have hint : Measurable fun p : (ι → ℝ) × ℝ => ∫⁻ w : ι → Ω, F (p, w) ∂η :=
    hFmeas.lintegral_prod_right'
  have heq : (fun p : (ι → ℝ) × ℝ => (∫⁻ w : ι → Ω, F (p, w) ∂η)) =
      fun p => (weightedLaw μ A m p.1) (Iic p.2) := by
    funext p
    unfold weightedLaw
    rw [Measure.map_apply (measurable_weightedSum_comp hA m p.1) measurableSet_Iic]
    have hset : (fun w : ι → Ω => weightedSum m p.1 (fun i => A (w i))) ⁻¹' Iic p.2 =
        {w | weightedSum m p.1 (fun i => A (w i)) ≤ p.2} := rfl
    rw [hset]
    unfold F
    simp only
    rw [show (fun w : ι → Ω =>
          if weightedSum m p.1 (fun i => A (w i)) ≤ p.2 then (1 : ℝ≥0∞) else 0) =
        ({w | weightedSum m p.1 (fun i => A (w i)) ≤ p.2}.indicator fun _ => (1 : ℝ≥0∞)) by
      funext w
      by_cases h : weightedSum m p.1 (fun i => A (w i)) ≤ p.2 <;> simp [Set.indicator, h]]
    rw [lintegral_indicator (measurableSet_le (measurable_weightedSum_comp hA m p.1) measurable_const),
      setLIntegral_const, one_mul]
  have htoReal : Measurable fun p : (ι → ℝ) × ℝ => (∫⁻ w : ι → Ω, F (p, w) ∂η).toReal :=
    ENNReal.measurable_toReal.comp hint
  have heq' : (fun p : (ι → ℝ) × ℝ => (∫⁻ w : ι → Ω, F (p, w) ∂η).toReal) =
      fun p => ((weightedLaw μ A m p.1) (Iic p.2)).toReal := by
    funext p
    rw [congrFun heq p]
  rw [heq'] at htoReal
  exact htoReal

theorem measurable_distDensity_weightedLaw {ι : Type*} [Countable ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → ℝ} (hA : Measurable A) (m r : ℝ) :
    Measurable fun x : ι → ℝ => distDensity (weightedLaw μ A m x) r := by
  have hF := measurable_weightedLaw_cdf (ι := ι) μ hA m
  have hmono : ∀ x : ι → ℝ, Monotone fun s : ℝ => ((weightedLaw μ A m x) (Iic s)).toReal := by
    intro x a b hab
    have : IsProbabilityMeasure (weightedLaw μ A m x) := by
      unfold weightedLaw
      infer_instance
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr hab))
  exact measurable_deriv_monotone_param hF hmono r

theorem measurable_weightedDensity_param (hξ : IsCellDriving c ξ ζ μ) (α ωm : ℝ)
    {ι : Type*} [Countable ι] (r : ℝ) :
    Measurable fun x : ι → ℝ => weightedDensity α ωm μ ξ ζ x r := by
  have : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  exact measurable_distDensity_weightedLaw (ι := ι) μ (measurable_area hξ) ωm r

end GrowthFragmentationArea.N13

namespace GrowthFragmentationArea.N13

open GrowthFragmentationMartingales
open N6 N26

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

theorem measurable_weightedDensity_joint (hξ : IsCellDriving c ξ ζ μ) (α ωm : ℝ)
    {ι : Type*} [Countable ι] :
    Measurable fun p : (ι → ℝ) × ℝ => weightedDensity α ωm μ ξ ζ p.1 p.2 := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let F (p : (ι → ℝ) × ℝ) (s : ℝ) :=
    ((weightedLaw μ (fun w => area α 1 ωm (ξ w) (ζ w)) ωm p.1) (Iic (p.2 + s))).toReal
  have hm : Measurable fun p : ((ι → ℝ) × ℝ) × ℝ => F p.1 p.2 :=
    (measurable_weightedLaw_cdf μ (measurable_area hξ) ωm).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).add measurable_snd))
  have hmono (p : (ι → ℝ) × ℝ) : Monotone (F p) := by
    intro a b hab
    unfold F
    have : IsProbabilityMeasure
        (weightedLaw μ (fun w => area α 1 ωm (ξ w) (ζ w)) ωm p.1) := by
      unfold weightedLaw
      infer_instance
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Iic_subset_Iic.mpr (add_le_add_right hab _)))
  convert measurable_deriv_monotone_param hm hmono 0 using 1
  funext p
  let C (s : ℝ) := ((weightedLaw μ (fun w => area α 1 ωm (ξ w) (ζ w)) ωm p.1) (Iic s)).toReal
  change deriv C p.2 = deriv (fun s => C (p.2 + s)) 0
  rw [deriv_comp_const_add, add_zero]

theorem lintegral_weightedLaw_initialSize (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (α : ℝ) (m : ℕ) {G : Set Ω}
    (hG : MeasurableSet[previousFiltration hξ m] G) {B : Set ℝ} (hB : MeasurableSet B) :
    (∫⁻ w in G, weightedLaw μ (fun w => area α 1 ωm (ξ w) (ζ w)) ωm
      (fun u : {u : Ulam // u.length = m} => initialSize α 1 (ξ w) (ζ w) u.val) B ∂μ) =
      (μ.restrict G).map (fun w => area α 1 ωm (ξ w) (ζ w)) B := by
  classical
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let I := {u : Ulam // u.length = m}
  let D := {u : Ulam // u.length < m} → KilledDriver
  let P := previous hξ m
  let Z := subtreeArea α ωm hξ m
  let A (w : Ω) := area α 1 ωm (ξ w) (ζ w)
  let η := Measure.infinitePi (fun _ : I => areaLaw α ωm μ ξ ζ)
  let X (w : Ω) : I → ℝ := fun u => initialSize α 1 (ξ w) (ζ w) u.val
  let : IsProbabilityMeasure (areaLaw α ωm μ ξ ζ) := h.isProbabilityMeasure_areaLaw hξ
  let : IsProbabilityMeasure η := by dsimp [η]; infer_instance
  have hcoord (u : I) : Measurable[MeasurableSpace.comap P inferInstance]
      (fun w => X w u) :=
    measurable_initialSize_previousFiltration hξ α 1 u.val u.property.le
  have hX : Measurable[MeasurableSpace.comap P inferInstance] X := by
    let : MeasurableSpace Ω := MeasurableSpace.comap P inferInstance
    exact measurable_pi_iff.mpr hcoord
  obtain ⟨x, hx, hxP⟩ := hX.exists_eq_measurable_comp
  obtain ⟨E, hE, hEP⟩ := hG
  change P ⁻¹' E = G at hEP
  have hP : Measurable P := measurable_previous hξ m
  have hZ : Measurable Z := measurable_pi_iff.mpr fun u =>
    measurable_area (isCellDriving_subtree hξ u.val)
  have hW : Measurable fun p : D × (I → ℝ) => weightedSum ωm (x p.1) p.2 := by
    unfold weightedSum
    exact ENNReal.measurable_toReal.comp (Measurable.tsum fun i =>
      ((((measurable_pi_apply i).comp (hx.comp measurable_fst)).pow_const ωm).ennreal_ofReal).mul
        (((measurable_pi_apply i).comp measurable_snd).ennreal_ofReal))
  let K (p : D × (I → ℝ)) : ℝ≥0∞ :=
    (E ×ˢ univ).indicator (fun p => B.indicator (fun _ => 1)
      (weightedSum ωm (x p.1) p.2)) p
  have hK : Measurable K :=
    (((measurable_const (a := (1 : ℝ≥0∞))).indicator hB).comp hW).indicator
      (hE.prod MeasurableSet.univ)
  have hinner (p : D) : (∫⁻ z, K (p, z) ∂η) =
      E.indicator (fun p => weightedLaw μ A ωm (x p) B) p := by
    by_cases hp : p ∈ E
    · have hpz (z : I → ℝ) : (p,z) ∈ E ×ˢ (univ : Set (I → ℝ)) := ⟨hp, mem_univ z⟩
      simp only [K, indicator_of_mem hp, indicator_of_mem (hpz _)]
      rw [weightedLaw_eq_map_infinitePi μ (measurable_area hξ),
        Measure.map_apply (measurable_weightedSum_apply ωm (x p)) hB]
      change (∫⁻ z, B.indicator (fun _ => (1 : ℝ≥0∞)) (weightedSum ωm (x p) z) ∂η) = _
      rw [show (fun z => B.indicator (fun _ => (1 : ℝ≥0∞)) (weightedSum ωm (x p) z)) =
          ((fun z => weightedSum ωm (x p) z) ⁻¹' B).indicator (fun _ => 1) from rfl,
        lintegral_indicator ((measurable_weightedSum_apply ωm (x p)) hB), setLIntegral_one]
      rfl
    · simp [K, hp]
  have hG' : MeasurableSet G := hEP ▸ hP hE
  rw [← lintegral_indicator hG', Measure.map_apply (measurable_area hξ) hB]
  calc
    _ = ∫⁻ w, (∫⁻ z, K (P w, z) ∂η) ∂μ := by
      apply lintegral_congr
      intro w
      rw [hinner, ← hEP]
      change (P ⁻¹' E).indicator (fun w => weightedLaw μ A ωm (X w) B) w = _
      rw [hxP]
      rfl
    _ = ∫⁻ p, K p ∂(μ.map P).prod η := by
      rw [lintegral_prod _ hK.aemeasurable, lintegral_map (hK.lintegral_prod_right') hP]
    _ = ∫⁻ w, K (P w, Z w) ∂μ := by
      rw [← map_previous_subtreeAreas (α := α) h hξ m, lintegral_map hK (hP.prodMk hZ)]
    _ = μ.restrict G (A ⁻¹' B) := by
      rw [← setLIntegral_one, ← lintegral_indicator ((measurable_area hξ) hB),
        ← lintegral_indicator hG']
      apply lintegral_congr_ae
      filter_upwards [ae_area_eq_weightedSum_genLevel h hξ α m] with w hw
      have he : weightedSum ωm (x (P w)) (Z w) = A w := by
        rw [← show X w = x (P w) from congrFun hxP w]
        exact hw.symm
      have hmem : (P w, Z w) ∈ E ×ˢ (univ : Set (I → ℝ)) ↔ w ∈ G := by
        rw [← hEP]
        simp
      simp only [K, indicator, hmem, he]
      rfl

end GrowthFragmentationArea.N13
