/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N1Bridges
public import GrowthFragmentationArea.Nodes.N2Area
public import GrowthFragmentationArea.Nodes.N6.Tail
public import GrowthFragmentationArea.Nodes.N6.EveLimit
public import GrowthFragmentationArea.Nodes.N6.TiltedMarked
public import GrowthFragmentationArea.Statements.Sections13

/-!
# Node N6: Lemma 3.1 (the law of `𝒜` under `𝒬⁻₁` is the size-biased law)

`lemma3_1_law_of` gives the first two clauses of Lemma 3.1 (the law of `𝒜` under `𝒬⁻₁`, and that of
the marked sum `𝒜⁻`, are the size-biased law `r a(r) dr`), assuming only the frozen statement
`Theorem1_1`; Theorem 1.2 is proved from this lemma, which therefore does not use `Theorem1_2`.
`lemma3_1_of` adds the tail clause from `Theorem1_2` (the tail constant).

Route (source, proof of Lemma 3.1): the spinal decomposition under the area-tilted law `𝒜 𝒫₁`
(dependency: `ExistsAreaTiltedLaw`, `Proposition4_6`, `Theorem4_7` of
`GrowthFragmentationMartingales`, in its `Results.lean`): under `𝒜 𝒫₁` the tagged (spine) cell
follows `(Φ⁻, α)` and the cells born from it are independent copies under `𝒫`, so the law of the
cell system under `𝒜 𝒫₁` is that of `sysWithEve α (cellProcess α 1 η⁻ ζη) ξ ζ` (`𝒬⁻₁`), whence
`𝒬⁻₁(𝒜 ∈ dr) = r 𝒫₁(𝒜 ∈ dr)`, and `= r a(r) dr` by Theorem 1.1. The marked sum `𝒜⁻` is the
smoothing transform of `𝒜` under `𝒬⁻₁` (`E:smoothA-`): `𝒜 = ∑_t |Δ e^{η⁻}(t)|^{ω₋} 𝒜_t`
with `𝒜_t` the areas of the daughters (i.i.d. with law `𝒫₁`-law of `𝒜`, by `map_genLimit_smoothing`-type
arguments as in N2). The tail clause: `𝒬⁻₁(𝒜 > r) = ∫_r^∞ s a(s) ds` and Theorem 1.2(i).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

theorem lemma3_1_law_of (h11 : Theorem1_1) :
  ∀ (c cm : Characteristics) (ωm ωp α : ℝ), IsStanding c ωm ωp → cm.IsShiftOf c ωm →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (ξ : Ω → Ulam → Path)
      (ζ : Ω → Ulam → ℝ≥0∞) (η : Ω → Path) (ζη : Ω → ℝ≥0∞),
      IsCellDriving c ξ ζ μ → IsDriver cm η ζη μ →
      IndepFun (fun ω => (η ω, ζη ω)) (fun ω => (ξ ω, ζ ω)) μ →
      let Aq : Ω → ℝ := fun ω =>
        sysArea ωm (sysWithEve α (cellProcess α 1 (η ω) (ζη ω)) (ξ ω) (ζ ω))
      let biased : Measure ℝ :=
        volume.withDensity fun r => ENNReal.ofReal (r * areaDensity α ωm μ ξ ζ r)
      μ.map Aq = biased ∧
      (∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η' : Ω' → Path) (ζ' : Ω' → ℝ≥0∞)
          (Z : Ω' → ℕ → ℝ), IsAreaMarked cm μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) η' ζ' Z ν →
        ν.map (fun w => (markedSum (expPath (η' w)) ωm (Z w) univ).toReal) = biased) := by
  intro c cm ωm ωp α hc hshift Ω _ μ ξ ζ η ζη hξ hη hind Aq biased
  let := hη.isProbabilityMeasure
  have he : (fun w => area α 1 ωm (ξ w) (ζ w)) =ᵐ[μ]
      fun w => area 0 1 ωm (ξ w) (ζ w) :=
    (C67.ae_genLimit_index_eq hξ α 0 1 ωm).mono fun _ hw => congrArg ENNReal.toReal hw
  have hd : areaDensity α ωm μ ξ ζ = areaDensity 0 ωm μ ξ ζ :=
    congrArg distDensity (Measure.map_congr he)
  have hmarks :
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (ν : Measure Ω') (η' : Ω' → Path) (ζ' : Ω' → ℝ≥0∞)
        (Z : Ω' → ℕ → ℝ), IsAreaMarked cm μ (fun w => area α 1 ωm (ξ w) (ζ w)) η' ζ' Z ν →
          ν.map (fun w => (markedSum (expPath (η' w)) ωm (Z w) univ).toReal) = biased := by
    intro Ω' _ ν η' ζ' Z hZ
    have hzlaw :
        (Measure.infinitePi fun _ : ℕ => μ).map (fun w j => area α 1 ωm (ξ (w j)) (ζ (w j))) =
        (Measure.infinitePi fun _ : ℕ => μ).map (fun w j => area 0 1 ωm (ξ (w j)) (ζ (w j))) := by
      have hh := fun j : ℕ => Measure.infinitePi_map_eval (fun _ : ℕ => μ) j
      have hp (j : ℕ) : ∀ᵐ w ∂(Measure.infinitePi fun _ : ℕ => μ).map (fun w => w j),
          area α 1 ωm (ξ w) (ζ w) = area 0 1 ωm (ξ w) (ζ w) := by
        rwa [hh]
      exact Measure.map_congr ((ae_all_iff.mpr fun j =>
        ae_of_ae_map (measurable_pi_apply j).aemeasurable (hp j)).mono fun _ fp => funext fp)
    have hZ0 : IsAreaMarked cm μ (fun w => area 0 1 ωm (ξ w) (ζ w)) η' ζ' Z ν :=
      { hZ with law_marks := hZ.law_marks.trans hzlaw }
    simpa only [biased, hd] using N6.map_markedSum_eq_biased_zero h11 hc hshift hξ hZ0
  obtain ⟨Z, hZ, heq⟩ := N6.exists_eve_marked_area hc hshift hξ hη hind (α := α)
  exact ⟨(Measure.map_congr heq).trans (hmarks Ω μ η ζη Z hZ), hmarks⟩

theorem lemma3_1_of (h11 : Theorem1_1) (h12 : Theorem1_2) : Lemma3_1 := by
  intro c cm ωm ωp α hc hshift Ω _ μ ξ ζ η ζη hξ hη hind Aq biased
  obtain ⟨hlaw, hmarks⟩ := lemma3_1_law_of h11 c cm ωm ωp α hc hshift
    Ω μ ξ ζ η ζη hξ hη hind
  refine ⟨hlaw, hmarks, ?_⟩
  have hm : AEMeasurable Aq μ := by
    let := hη.isProbabilityMeasure
    by_contra hn
    have hh := Measure.map_of_not_aemeasurable_of_ne_zero hn (by exact MeasureTheory.IsProbabilityMeasure.ne_zero μ)
    rw [show μ.map Aq = biased from hlaw] at hh
    have hzero (x : ℝ) : biased {x} = 0 := by
      change (volume.withDensity _) {x} = _
      rw [withDensity_apply _ (measurableSet_singleton x)]
      simp
    have h := congrArg (fun m : Measure ℝ => m {Classical.ofNonempty}) hh
    rw [hzero, Measure.dirac_apply' _ (measurableSet_singleton _)] at h
    simp at h
  intro C hC
  have ht := (h12 c ωm ωp α hc Ω μ ξ ζ hξ).2.1 C hC
  have hp : 1 < ωp / ωm := (lt_div_iff₀ hc.pos).mpr (by simpa using hc.lt)
  have he := N6.tendsto_weightedDensity_tail hp
    (N6.measurable_areaDensity_of_standing (α := α) h11 hc hξ)
    (N6.areaDensity_nonneg_of_standing (α := α) hc hξ) ht
  change Tendsto (fun r : ℝ => (biased (Ioi r)).toReal / r ^ (1 - ωp / ωm))
    atTop (𝓝 (C * (ωp / ωm) / (ωp / ωm - 1))) at he
  have hexp : 1 - ωp / ωm = -((ωp - ωm) / ωm) := by
    rw [sub_div, div_self hc.pos.ne']
    ring
  have hconst : C * (ωp / ωm) / (ωp / ωm - 1) = C * (ωp / (ωp - ωm)) := by
    field_simp [hc.pos.ne', (ne_of_gt (sub_pos.mpr hc.lt))]
  rw [hexp, hconst] at he
  convert he using 1
  funext r
  rw [← show μ.map Aq = biased from hlaw, Measure.map_apply_of_aemeasurable hm measurableSet_Ioi]
  rfl

end GrowthFragmentationArea
