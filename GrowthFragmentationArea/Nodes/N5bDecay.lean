/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N2Area
public import GrowthFragmentationArea.Nodes.N3MomB
public import GrowthFragmentationArea.Nodes.N5aFourier
public import GrowthFragmentationArea.Nodes.N5b.Smoothing
public import GrowthFragmentationArea.Nodes.N5b.Bootstrap
public import GrowthFragmentationArea.Nodes.N5b.Vanishing
public import GrowthFragmentationArea.Nodes.N5b.AreaLaw
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import GrowthFragmentationArea.Statements.Sections13

/-!
# Node N5b: decay of the characteristic function of the area, and Theorem 1.1

The characteristic function `φ(θ) = 𝓔₁(e^{iθ𝒜})` satisfies `φ(θ) = O(|θ|^{-b})` for every
`b > 0` (proof of Theorem 1.1, after Liu's Theorem 2.1). With node N5a this gives Theorem 1.1.

The positive tail constant gives two distinct support points and a strict bound near zero.
The first two Eve weights have expected sum strictly below one, since the total has mean one and
the third weight is positive almost surely. The two-factor smoothing inequality then propagates
the bound to a uniform gap below one. Geometric iteration gives vanishing, and the negative
moments in N3 give decay of every polynomial order via the bootstrap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales
open N5b

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

theorem IsStanding.areaLaw_Iio (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    areaLaw α ωm μ ξ ζ (Iio 0) = 0 := by
  rw [areaLaw, Measure.map_apply (measurable_area hξ) measurableSet_Iio]
  have hpos : ∀ᵐ ω ∂μ, 0 < area α 1 ωm (ξ ω) (ζ ω) := by
    filter_upwards [h.ae_genLimit_pos hξ, h.ae_genLimit_lt_top hξ] with ω hp ht
    exact ENNReal.toReal_pos hp.ne' ht.ne
  refine measure_mono_null (fun ω hω => ?_) hpos
  simp only [Set.mem_preimage, Set.mem_Iio] at hω
  change ¬ (0 < area α 1 ωm (ξ ω) (ζ ω))
  linarith

/-- Negative moments of the largest birth weight `γ₀ = |Δ₀|^{ω₋}` of the Eve cell. -/
lemma IsStanding.lintegral_eveWeight_rpow_neg_lt_top (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, ENNReal.ofReal (eveWeight α ωm (ξ ω) (ζ ω) 0 ^ (-r)) ∂μ < ⊤ := by
  have hbase : ∫⁻ ω, ENNReal.ofReal (negJumpSize (cell α 1 (ξ ω) (ζ ω) []) 0) ^ (-(r * ωm)) ∂μ < ⊤ :=
    h.lintegral_largestJump_rpow_neg_lt_top hξ (b := r * ωm) (mul_pos hr h.pos)
  have heq : (fun ω => ENNReal.ofReal (eveWeight α ωm (ξ ω) (ζ ω) 0 ^ (-r))) =ᵐ[μ]
      fun ω => ENNReal.ofReal (negJumpSize (cell α 1 (ξ ω) (ζ ω) []) 0) ^ (-(r * ωm)) := by
    filter_upwards [h.ae_negJumpSize_pos hξ] with ω hω
    have hxpos : 0 < negJumpSize (cell α 1 (ξ ω) (ζ ω) []) 0 := hω 0
    unfold eveWeight
    rw [← Real.rpow_mul hxpos.le ωm (-r)]
    have harg : ωm * -r = -(r * ωm) := by ring
    rw [harg]
    exact (ENNReal.ofReal_rpow_of_pos hxpos).symm
  rw [lintegral_congr_ae heq]
  exact hbase

/-- The characteristic function of the intrinsic area vanishes at infinity. -/
theorem IsStanding.charFun_areaLaw_tendsto_zero (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) :
    Tendsto (fun θ : ℝ => ‖charFun (areaLaw α ωm μ ξ ζ) θ‖) (cocompact ℝ) (𝓝 0) := by
  let ν := areaLaw α ωm μ ξ ζ
  let f : ℝ → ℝ := fun t => ‖charFun ν t‖
  let G : Ω → ℝ := fun ω => eveWeight α ωm (ξ ω) (ζ ω) 0
  let H : Ω → ℝ := fun ω => eveWeight α ωm (ξ ω) (ζ ω) 1
  have n5bProbability : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have n5bAreaProbability : IsProbabilityMeasure ν := h.isProbabilityMeasure_areaLaw hξ
  obtain ⟨x, y, hx, hxy, hxs, hys⟩ := exists_two_areaLaw_support_points (α := α) h hξ
  have hlocal := exists_local_norm_charFun_lt_one hx hxy hxs hys
  have hG : Measurable G := measurable_eveWeight hξ h.pos α 0
  have hH : Measurable H := measurable_eveWeight hξ h.pos α 1
  have hGp : ∀ᵐ ω ∂μ, 0 < G ω := ae_eveWeight_pos h hξ 0
  have hHp : ∀ᵐ ω ∂μ, 0 < H ω := ae_eveWeight_pos h hξ 1
  have hf0 : ∀ t, 0 ≤ f t := fun _ => norm_nonneg _
  have hf1 : ∀ t, f t ≤ 1 := norm_charFun_le_one (μ := ν)
  have hsm (t : ℝ) : f t ≤ ∫ ω, f (G ω * t) * f (H ω * t) ∂μ :=
    charFun_two_factor_bound h hξ t
  obtain ⟨hint, hmean⟩ := integrable_add_eveWeight_lt_one (α := α) h hξ
  obtain ⟨q, T, hq0, hq1, hT, hgap⟩ := exists_uniform_gap_of_two_factor_bound
    hG hH hGp hHp hf0 hf1 hsm continuous_charFun.norm hint hmean hlocal
  have hlim := tendsto_zero_of_uniform_gap hG hH hGp hHp hf0 hf1 hsm hq0 hq1 hT hgap
  have heven : Function.Even f := fun t => by simp only [f, charFun_neg, Complex.norm_conj]
  refine (hlim.comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr (fun t => ?_)
  change f ‖t‖ = f t
  rw [Real.norm_eq_abs]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, heven t]

theorem IsStanding.charFun_areaLaw_decay (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ, ‖charFun (areaLaw α ωm μ ξ ζ) θ‖ ≤ C * (1 + |θ|) ^ (-b) := by
  intro b
  by_cases hb : 0 < b
  · have hμ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
    have hν : IsProbabilityMeasure (areaLaw α ωm μ ξ ζ) := h.isProbabilityMeasure_areaLaw hξ
    let γ : Ω → ℕ → ℝ := fun ω j => eveWeight α ωm (ξ ω) (ζ ω) j
    have hγmeas : ∀ j, Measurable fun ω => γ ω j := fun j =>
      measurable_eveWeight hξ h.pos α j
    have hγnonneg : ∀ j, ∀ᵐ ω ∂μ, 0 ≤ γ ω j := by
      intro j
      filter_upwards with ω
      exact eveWeight_nonneg α ωm (ξ ω) (ζ ω) j
    have hγpos : ∀ j, ∀ᵐ ω ∂μ, 0 < γ ω j := by
      intro j
      filter_upwards [h.ae_negJumpSize_pos hξ] with ω hω
      exact Real.rpow_pos_of_pos (hω j) ωm
    have hγ0mom : ∀ r : ℝ, 0 < r → ∫⁻ ω, ENNReal.ofReal (γ ω 0 ^ (-r)) ∂μ < ⊤ := by
      intro r hr
      simpa [γ] using h.lintegral_eveWeight_rpow_neg_lt_top hξ hr
    have hbound : ∀ θ : ℝ, ‖charFun (areaLaw α ωm μ ξ ζ) θ‖ ≤
        ∫ ω, ‖charFun (areaLaw α ωm μ ξ ζ) (γ ω 0 * θ)‖ *
          ‖charFun (areaLaw α ωm μ ξ ζ) (γ ω 1 * θ)‖ ∂μ := by
      intro θ
      simpa [γ] using charFun_two_factor_bound h hξ θ
    exact @decay_of_two_factor_bound Ω _ μ hμ (areaLaw α ωm μ ξ ζ) hν γ hγmeas hγnonneg
      (hγpos 0) (hγpos 1) hγ0mom hbound (h.charFun_areaLaw_tendsto_zero hξ) b hb
  · refine ⟨1, fun θ => ?_⟩
    have hineq : ‖charFun (areaLaw α ωm μ ξ ζ) θ‖ ≤ 1 := by
      exact @norm_charFun_le_one ℝ _ (areaLaw α ωm μ ξ ζ) _ _ (h.isProbabilityMeasure_areaLaw hξ) θ
    have hbase : 1 ≤ (1 + |θ|) ^ (-b) := by
      have h1 : 1 ≤ 1 + |θ| := by linarith [abs_nonneg θ]
      have h2 : (1 + |θ|) ^ (0 : ℝ) ≤ (1 + |θ|) ^ (-b) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      simpa using h2
    simpa using hineq.trans hbase

/-- Theorem 1.1. -/
theorem theorem1_1_proof : Theorem1_1 := by
  intro c ωm ωp α h Ω _ μ ξ ζ hξ
  have hdecay : ∀ b : ℝ, ∃ C : ℝ, ∀ θ : ℝ,
      ‖charFun (areaLaw α ωm μ ξ ζ) θ‖ ≤ C * (1 + |θ|) ^ (-b) := h.charFun_areaLaw_decay hξ
  have hν : areaLaw α ωm μ ξ ζ (Iio 0) = 0 := h.areaLaw_Iio hξ
  have hres := @smoothDensity_of_charFun_decay' (areaLaw α ωm μ ξ ζ)
    (h.isProbabilityMeasure_areaLaw hξ) hν hdecay
  refine ⟨h.isProbabilityMeasure_areaLaw hξ, ?_, ?_, ?_, ?_⟩
  · simpa [areaDensity] using hres.1
  · intro r hr
    simpa [areaDensity] using hres.2.1 r hr
  · simpa [areaDensity] using hres.2.2.1
  · intro n
    simpa [areaDensity] using hres.2.2.2 n

end GrowthFragmentationArea
