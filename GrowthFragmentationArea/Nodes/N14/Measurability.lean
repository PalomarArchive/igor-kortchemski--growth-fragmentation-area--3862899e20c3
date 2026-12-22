/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N14.Existence

/-!
# Node N14: measurability in the area variable

For any family `K` satisfying `IsAreaConditioning`, the map `r ↦ K r B` is measurable on
`(0, ∞)` for every measurable set `B`. The proof is the monotone class theorem applied to the
π-system `⋃ₙ sysGen n`, using the explicit formula `E:Doob` and joint measurability of the
weighted density.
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

/-- Measurability of the area density on `(0, ∞)`. -/
private lemma measurable_areaDensity_subtype (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) :
    Measurable fun r : Ioi (0 : ℝ) => areaDensity α ωm μ ξ ζ r := by
  have hcont : ContinuousOn (areaDensity α ωm μ ξ ζ) (Ioi 0) :=
    (theorem1_1_proof c ωm ωp α h Ω μ ξ ζ hξ).2.2.2.1.continuousOn
  exact (continuousOn_iff_continuous_domRestrict.1 hcont).measurable

/-- The integral of the birth density over a fixed measurable set is measurable in the area
variable. -/
private lemma measurable_integral_birthDensity_subtype (hξ : IsCellDriving c ξ ζ μ) (n : ℕ)
    {C : Set Ω} (hC : MeasurableSet C) :
    Measurable fun r : Ioi (0 : ℝ) =>
      ∫⁻ ω in C, ENNReal.ofReal (birthDensity α ωm μ ξ ζ n ω r) ∂μ := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let f : Ω × ℝ → ℝ≥0∞ := fun p =>
    C.indicator (fun _ => (1 : ℝ≥0∞)) p.1 *
      ENNReal.ofReal (birthDensity α ωm μ ξ ζ n p.1 p.2)
  have hb : Measurable (fun ω : Ω => birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) :=
    (measurable_birthMasses_generation hξ α n).mono (genFiltration_le hξ α 1 n) le_rfl
  have hm : Measurable f :=
    ((measurable_const.indicator hC).comp measurable_fst).mul
      (((measurable_weightedDensity_joint hξ α ωm).comp
        ((hb.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal)
  have hmeas : Measurable fun r : ℝ => ∫⁻ ω, f (ω, r) ∂μ :=
    hm.lintegral_prod_left' (μ := μ)
  have heq : (fun r : ℝ => ∫⁻ ω in C, ENNReal.ofReal (birthDensity α ωm μ ξ ζ n ω r) ∂μ) =
      fun r : ℝ => ∫⁻ ω, f (ω, r) ∂μ := by
    funext r
    rw [← lintegral_indicator hC (fun ω => ENNReal.ofReal (birthDensity α ωm μ ξ ζ n ω r))]
    congr 1
    funext ω
    by_cases hω : ω ∈ C <;> simp [f, Set.indicator, hω, birthDensity]
  convert hmeas.comp measurable_subtype_coe using 1
  funext r
  exact congrFun heq r.1

/-- If `0 ≤ f ≤ 1` and `f` is measurable, then `1 - f` is measurable. -/
private lemma measurable_one_sub {β : Type*} [MeasurableSpace β] {f : β → ℝ≥0∞}
    (hf : Measurable f) (hle : ∀ x, f x ≤ 1) :
    Measurable fun x => 1 - f x := by
  have heq : (fun x => 1 - f x) = fun x => ENNReal.ofReal (1 - (f x).toReal) := by
    funext x
    have hsub : (1 - f x) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self)
    rw [← ENNReal.ofReal_toReal hsub,
      ENNReal.toReal_sub_of_le (hle x) ENNReal.one_ne_top]
    simp
  rw [heq]
  exact (ENNReal.measurable_ofReal.comp
    (measurable_const.sub hf.ennreal_toReal))

/-- Measurability in `r` of `K r B` for `K` satisfying `IsAreaConditioning`. -/
theorem measurable_apply_of_isAreaConditioning
    (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    {K : ℝ → Measure CellSys} (hK : IsAreaConditioning α ωm μ ξ ζ K) :
    ∀ B : Set CellSys, MeasurableSet B →
      Measurable fun r : Ioi (0 : ℝ) => K r B := by
  classical
  have hgen := generateFrom_sysGen_union.symm
  have hpi : IsPiSystem {B : Set CellSys | ∃ n, MeasurableSet[sysGen n] B} := by
    rintro B ⟨n, hn⟩ C ⟨m, hm⟩ _
    refine ⟨max n m, ?_⟩
    exact (sysGen_mono (le_max_left n m)) B hn |>.inter
      ((sysGen_mono (le_max_right n m)) C hm)
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ => Measurable fun r : Ioi (0 : ℝ) => K r B) hgen hpi ?_ ?_ ?_ ?_
  · -- empty set
    have heq : (fun r : Ioi (0 : ℝ) => K r ∅) = fun _ => 0 := by
      funext r
      exact measure_empty
    rw [heq]
    exact measurable_const
  · -- basic sets
    rintro B ⟨n, hn⟩
    have hBamb : MeasurableSet B := measurableSet_sysGen_le n B hn
    have hC : MeasurableSet ((fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B) := by
      rw [← preimage_cellSysMod_eq (α := α) (ξ := ξ) (ζ := ζ) hn]
      exact (measurable_cellSysMod_ambient (α := α) hξ n).mono
        (genFiltration_le hξ α 1 n) le_rfl hBamb
    have harea := measurable_areaDensity_subtype (α := α) (ωm := ωm) h hξ
    have hint := measurable_integral_birthDensity_subtype (α := α) (ωm := ωm) hξ n hC
    have hfactor : Measurable fun r : Ioi (0 : ℝ) =>
        ENNReal.ofReal (1 / areaDensity α ωm μ ξ ζ r) :=
      ENNReal.measurable_ofReal.comp (measurable_const.div harea)
    have hmul : Measurable fun r : Ioi (0 : ℝ) =>
        ENNReal.ofReal (1 / areaDensity α ωm μ ξ ζ r) *
          ∫⁻ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B,
            ENNReal.ofReal (birthDensity α ωm μ ξ ζ n ω r) ∂μ :=
      hfactor.mul hint
    convert hmul using 1
    funext r
    exact (hK r r.2).2 n B hn
  · -- complements
    intro B hB hmeas
    have heq : (fun r : Ioi (0 : ℝ) => K r Bᶜ) = fun r : Ioi (0 : ℝ) => 1 - K r B := by
      funext r
      have hprob : IsProbabilityMeasure (K r) := (hK r r.2).1
      rw [measure_compl hB (measure_ne_top (K r) B), hprob.measure_univ]
    rw [heq]
    exact measurable_one_sub hmeas fun r => by
      have hprob : IsProbabilityMeasure (K r) := (hK r r.2).1
      rw [← hprob.measure_univ]
      exact measure_mono (subset_univ B)
  · -- countable disjoint unions
    intro f hdisj hf hm
    have heq : (fun r : Ioi (0 : ℝ) => K r (⋃ i, f i)) =
        fun r : Ioi (0 : ℝ) => ∑' i, K r (f i) := by
      funext r
      exact measure_iUnion hdisj (fun i => hf i)
    rw [heq]
    exact Measurable.tsum fun i => hm i

end GrowthFragmentationArea.N14
