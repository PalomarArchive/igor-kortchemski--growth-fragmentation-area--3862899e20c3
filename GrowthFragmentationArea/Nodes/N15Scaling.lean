/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N2Area
public import GrowthFragmentationArea.Nodes.N15.Scaling
public import GrowthFragmentationArea.Nodes.N15.Drift
public import GrowthFragmentationArea.Nodes.N15.Joint
public import GrowthFragmentationArea.Statements.Section4

/-!
# Node N15: Lemma 4.3 and Corollary 4.4 (conditioning and rescaling)

`lemma4_3_proof` is unconditional; `corollary4_4_of` takes the frozen statement `Corollary4_2`
(proved in another node) as hypothesis, and `Results.lean` discharges it.

Route (source, Section 4.1, proofs of Lemma 4.3 and Corollary 4.4).
* Lemma 4.3: pathwise self-similarity `cellSys α x (ξ ω) (ζ ω) = scaleSys α x (cellSys α 1 (ξ ω) (ζ ω))`
  for `x > 0`; `birthMasses n (scaleSys α b 𝒳) = b • birthMasses n 𝒳`; the scaling of densities
  `a(b x, r) = b^{-ω₋} a(x, b^{-ω₋} r)` (from `𝒜_{b x} = b^{ω₋} 𝒜_x` and `distDensity` being a
  derivative of the distribution function: `deriv_comp_mul_left`); `scaleSys α x` is measurable and
  pulls `𝒢(n)` back into `𝒢(n)`; then the definition `condLaw` and `IsAreaConditioning` at
  `r x^{-ω₋}` give the formula.
* Corollary 4.4: by Corollary 4.2 extended to jointly measurable `H(𝒳, r) ≥ 0` (monotone class,
  using the measurability of `r ↦ K r B`), with `H(𝒳, r) = G(scaleSys α (r^{-1/ω₋}) 𝒳)` and the
  identity `𝒜 = sysArea` of the cell system, then the change of variables `x = r^{-1/ω₋}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

theorem lemma4_3_proof : Lemma4_3 := by
  intro c ωm ωp α h Ω _ μ ξ ζ hξ K hK x r hx hr n B hB
  have hxpow : 0 < x ^ ωm := Real.rpow_pos_of_pos hx ωm
  have hrx : 0 < r * x ^ (-ωm) := mul_pos hr (Real.rpow_pos_of_pos hx _)
  have hB' : MeasurableSet B := measurableSet_sysGen_le n B hB
  have hpre : MeasurableSet[sysGen n] (scaleSys α x ⁻¹' B) :=
    (measurable_scaleSys_sysGen α x n) hB
  unfold condLaw
  rw [Measure.map_apply (measurable_scaleSys α x) hB']
  rw [(hK (r * x ^ (-ωm)) hrx).2 n (scaleSys α x ⁻¹' B) hpre]
  have hset : (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' (scaleSys α x ⁻¹' B) =
      (fun ω => cellSys α x (ξ ω) (ζ ω)) ⁻¹' B := by
    ext ω
    simp only [mem_preimage]
    rw [cellSys_eq_scaleSys α hx]
  rw [hset]
  have hmeas_area : Measurable fun ω => area α 1 ωm (ξ ω) (ζ ω) := measurable_area hξ
  have hAinst : IsFiniteMeasure (areaLaw α ωm μ ξ ζ) := by
    have hprob := h.isProbabilityMeasure_areaLaw (α := α) hξ
    infer_instance
  have hdensity : ∀ ω,
      ENNReal.ofReal (weightedDensity α ωm μ ξ ζ
        (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) (r * x ^ (-ωm))) =
      ENNReal.ofReal (x ^ ωm) * ENNReal.ofReal (weightedDensity α ωm μ ξ ζ
        (birthMasses n (cellSys α x (ξ ω) (ζ ω))) r) := by
    intro ω
    have hbirth := birthMasses_cellSys_scale α hx n (ξ ω) (ζ ω)
    have hb : ∀ p, 0 ≤ birthMasses n (cellSys α 1 (ξ ω) (ζ ω)) p :=
      fun p => birthMasses_nonneg n _ p
    have hdens := weightedDensity_scale (μ := μ) (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ)
      hmeas_area (x := x) hx (b := birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) hb (r := r)
    have hscale : weightedDensity α ωm μ ξ ζ
        (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) (r * x ^ (-ωm)) =
        x ^ ωm * weightedDensity α ωm μ ξ ζ
          (birthMasses n (cellSys α x (ξ ω) (ζ ω))) r := by
      rw [hbirth]
      rw [mul_comm (x ^ (-ωm)) r] at hdens
      rw [hdens, ← mul_assoc, ← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hscale, ENNReal.ofReal_mul (Real.rpow_nonneg hx.le ωm)]
  rw [lintegral_congr fun ω => hdensity ω]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hpref : ENNReal.ofReal (1 / areaDensity α ωm μ ξ ζ (r * x ^ (-ωm))) *
      ENNReal.ofReal (x ^ ωm) =
      ENNReal.ofReal (x ^ ωm / areaDensity α ωm μ ξ ζ (r * x ^ (-ωm))) := by
    rw [← ENNReal.ofReal_mul (one_div_nonneg.mpr (areaDensity_nonneg μ α ωm ξ ζ hAinst _))]
    congr 1
    rw [one_div_mul_eq_div]
  rw [← mul_assoc, hpref]

theorem corollary4_4_of (h42 : Corollary4_2) : Corollary4_4 := by
  intro c ωm ωp α h Ω _ μ ξ ζ hξ K hK G hG
  let _ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let A : Ω → ℝ := fun ω => area α 1 ωm (ξ ω) (ζ ω)
  have hA : Measurable A := measurable_area hξ
  have hKprob : ∀ r, 0 < r → IsProbabilityMeasure (K r) := fun r hr => (hK r hr).1
  have h42K := h42 c ωm ωp α h Ω μ ξ ζ hξ
  have hKmeas : ∀ B : Set CellSys, MeasurableSet B → Measurable fun r : Ioi (0 : ℝ) => K r B :=
    h42K.2.1 K hK
  have hdis := h42K.2.2 K hK
  have ha : Measurable (areaDensity α ωm μ ξ ζ) := measurable_areaDensity μ α ωm ξ ζ
  let X : Ω → CellSys := fun ω => cellSys α 1 (ξ ω) (ζ ω)
  have hXae : AEMeasurable X μ := h.aemeasurable_cellSys hξ α
  let X' : Ω → CellSys := hXae.mk X
  have hX'm : Measurable X' := hXae.measurable_mk
  have hXeq : X' =ᵐ[μ] X := hXae.ae_eq_mk.symm
  have hdis' : ∀ (f : ℝ → ℝ≥0∞) (G : CellSys → ℝ≥0∞), Measurable f → Measurable G →
      ∫⁻ ω, G (X' ω) * f (A ω) ∂μ =
        ∫⁻ r in Ioi 0, (∫⁻ 𝒳, G 𝒳 ∂K r) * f r * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) := by
    intro f G hf hG'
    rw [← hdis f G hf hG']
    refine lintegral_congr_ae ?_
    filter_upwards [hXeq] with ω hω
    simp only [X', X, A, hω]
  let H : CellSys × ℝ → ℝ≥0∞ := fun p => G (scaleSys α (p.2 ^ (-1 / ωm)) p.1)
  have hH : Measurable H := by
    apply hG.comp
    have hpow : Measurable fun p : CellSys × ℝ => p.2 ^ (-1 / ωm) := by fun_prop
    exact measurable_scaleSys_param α |>.comp (measurable_fst.prodMk hpow)
  have hmain := disintegration_joint X' hX'm A hA K (areaDensity α ωm μ ξ ζ) ha
    hKprob hKmeas hdis' H hH
  have hLHS : ∫⁻ ω, H (X' ω, A ω) ∂μ =
      ∫⁻ ω, G (scaleSys α (A ω ^ (-1 / ωm)) (X ω)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hXeq] with ω hω
    simp only [H, hω]
  rw [hLHS] at hmain
  let F : ℝ → ℝ≥0∞ := fun r =>
    (∫⁻ 𝒳, H (𝒳, r) ∂K r) * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r)
  have hF_eq : ∀ x : ℝ, 0 < x →
      F (x ^ (-ωm)) =
        (∫⁻ 𝒳, G 𝒳 ∂condLaw α ωm K x 1) *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ (x ^ (-ωm))) := by
    intro x hx
    have hxinv : (x ^ (-ωm)) ^ (-1 / ωm) = x := by
      rw [← Real.rpow_mul hx.le]
      have h1 : (-ωm) * (-1 / ωm) = 1 := by
        field_simp [h.pos.ne']
      rw [h1, Real.rpow_one]
    have hcond : condLaw α ωm K x 1 = (K (x ^ (-ωm))).map (scaleSys α x) := by
      unfold condLaw
      simp
    have hInt : (∫⁻ 𝒳, H (𝒳, x ^ (-ωm)) ∂K (x ^ (-ωm))) =
        ∫⁻ 𝒳, G 𝒳 ∂condLaw α ωm K x 1 := by
      rw [hcond, lintegral_map hG (measurable_scaleSys α x)]
      refine lintegral_congr fun 𝒳 => ?_
      simp only [H, hxinv]
    simp only [F]
    rw [hInt]
  have hchange : ∫⁻ r in Ioi (0 : ℝ), F r =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (ωm * x ^ (-1 - ωm)) * F (x ^ (-ωm)) := by
    have himg : (fun x : ℝ => x ^ (-ωm)) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext y
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact Real.rpow_pos_of_pos hx _
      · intro hy
        refine ⟨y ^ (1 / (-ωm)), Real.rpow_pos_of_pos hy _, ?_⟩
        rw [← Real.rpow_mul hy.le]
        have h1 : (1 / (-ωm)) * (-ωm) = 1 := by
          field_simp [h.pos.ne']
        rw [h1, Real.rpow_one]
    have hderiv : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ => x ^ (-ωm)) ((-ωm) * x ^ (-ωm - 1)) (Ioi (0 : ℝ)) x := by
      intro x hx
      exact (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')).hasDerivWithinAt
    have hinj : InjOn (fun x : ℝ => x ^ (-ωm)) (Ioi (0 : ℝ)) :=
      (Real.rpow_left_injOn (by linarith [h.pos] : -ωm ≠ 0)).mono (fun x hx => le_of_lt hx)
    have hcv := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj F
    rw [himg] at hcv
    rw [hcv]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := hx
    have hexp : -ωm - 1 = -1 - ωm := by ring
    have hval : |(-ωm) * x ^ (-ωm - 1)| = ωm * x ^ (-1 - ωm) := by
      rw [hexp, abs_mul, abs_neg, abs_of_pos h.pos,
        abs_of_pos (Real.rpow_pos_of_pos hxpos _)]
    rw [hval]
  rw [hchange] at hmain
  refine hmain.trans ?_
  have hfun : (fun x : ℝ => ENNReal.ofReal (ωm * x ^ (-1 - ωm)) * F (x ^ (-ωm))) =
      fun x : ℝ => ENNReal.ofReal ωm *
        (ENNReal.ofReal (x ^ (-1 - ωm)) * F (x ^ (-ωm))) := by
    funext x
    rw [ENNReal.ofReal_mul h.pos.le, mul_assoc]
  rw [hfun]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : 0 < x := hx
  rw [hF_eq x hxpos]
  ac_rfl

end GrowthFragmentationArea
