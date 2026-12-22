/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.DefsSystems
public import GrowthFragmentationArea.Nodes.N15.Scaling
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import BGW.Skorokhod.DLocBasic

/-!
# Node N15: disintegration for jointly measurable functionals

Corollary 4.2 (`hdis`) is extended from products `G(𝒳) f(r)` to every jointly measurable
`H(𝒳, r) ≥ 0`: the measure `μ.map (A, X)` equals `η ⊗ₘ κ`, where `η = a(r) dr` on `Ioi 0`
and `κ r = K r` for `r > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

private theorem measurable_ite_Ioi {f : ℝ → ℝ≥0∞}
    (hf : Measurable fun r : Ioi (0 : ℝ) => f (r : ℝ)) :
    Measurable fun r : ℝ => if 0 < r then f r else 0 := by
  classical
  let S : Set ℝ := Ioi (0 : ℝ)
  let T : Type := {x : ℝ // x ∉ S}
  have hS : MeasurableSet S := measurableSet_Ioi
  have h₁ : Measurable (Set.domRestrict S (fun r : ℝ => if 0 < r then f r else 0)) := by
    change Measurable fun r : S => if 0 < (r : ℝ) then f (r : ℝ) else 0
    rw [show (fun r : S => if 0 < (r : ℝ) then f (r : ℝ) else 0) =
        fun r : S => f (r : ℝ) by funext r; exact ite_eq_left (show 0 < (r : ℝ) from r.2)]
    exact hf
  have h₂ : Measurable (Set.domRestrict Sᶜ (fun r : ℝ => if 0 < r then f r else 0)) := by
    change Measurable fun r : T => if 0 < (r : ℝ) then f (r : ℝ) else 0
    rw [show (fun r : T => if 0 < (r : ℝ) then f (r : ℝ) else 0) =
        (fun _ : T => (0 : ℝ≥0∞)) by funext r; exact ite_eq_right (fun h => r.2 h)]
    exact measurable_const
  exact measurable_of_restrict_of_restrict_compl hS h₁ h₂

private theorem measurable_ite_Ioi_measure (K : ℝ → Measure CellSys)
    (hKmeas : ∀ B : Set CellSys, MeasurableSet B → Measurable fun r : Ioi (0 : ℝ) => K r B) :
    Measurable fun r : ℝ => (if 0 < r then K r else (0 : Measure CellSys)) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have hfun : (fun r : ℝ => (if 0 < r then K r else (0 : Measure CellSys)) B) =
      fun r : ℝ => if 0 < r then K r B else 0 := by
    funext r
    by_cases hr : 0 < r <;> simp [hr]
  rw [hfun]
  exact measurable_ite_Ioi (hKmeas B hB)

theorem disintegration_joint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → CellSys) (hX : Measurable X) (A : Ω → ℝ) (hA : Measurable A)
    (K : ℝ → Measure CellSys) (a : ℝ → ℝ) (ha : Measurable a)
    (hKprob : ∀ r, 0 < r → IsProbabilityMeasure (K r))
    (hKmeas : ∀ B : Set CellSys, MeasurableSet B → Measurable fun r : Ioi (0 : ℝ) => K r B)
    (hdis : ∀ (f : ℝ → ℝ≥0∞) (G : CellSys → ℝ≥0∞), Measurable f → Measurable G →
      ∫⁻ ω, G (X ω) * f (A ω) ∂μ =
        ∫⁻ r in Ioi 0, (∫⁻ 𝒳, G 𝒳 ∂K r) * f r * ENNReal.ofReal (a r))
    (H : CellSys × ℝ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ ω, H (X ω, A ω) ∂μ =
      ∫⁻ r in Ioi 0, (∫⁻ 𝒳, H (𝒳, r) ∂K r) * ENNReal.ofReal (a r) := by
  classical
  let κ : Kernel ℝ CellSys :=
    ⟨fun r : ℝ => if 0 < r then K r else 0, measurable_ite_Ioi_measure K hKmeas⟩
  have hκval : ∀ r : ℝ, κ r = if 0 < r then K r else 0 := fun r => rfl
  have nodeN15FiniteKernel : IsFiniteKernel κ := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun r => ?_⟩⟩
    by_cases hr : 0 < r
    · rw [hκval r, ite_eq_left hr]
      exact (hKprob r hr).measure_univ.le
    · rw [hκval r, ite_eq_right hr]
      simp
  let η : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun r => ENNReal.ofReal (a r)
  have hηmeas : Measurable fun r : ℝ => ENNReal.ofReal (a r) := ENNReal.measurable_ofReal.comp ha
  have hκmeas : ∀ B : Set CellSys, MeasurableSet B → Measurable fun r : ℝ => κ r B := by
    intro B hB
    have hfun : (fun r : ℝ => κ r B) = fun r : ℝ => if 0 < r then K r B else 0 := by
      funext r
      by_cases hr : 0 < r <;> simp [κ, hr]
    rw [hfun]
    exact measurable_ite_Ioi (hKmeas B hB)
  let ν' : Measure (ℝ × CellSys) := μ.map fun ω => (A ω, X ω)
  have hpair : Measurable fun ω => (A ω, X ω) := hA.prodMk hX
  have hν'eq : ν' = η ⊗ₘ κ := by
    let C : Set (Set (ℝ × CellSys)) :=
      Set.image2 (· ×ˢ ·) {D : Set ℝ | MeasurableSet D} {B : Set CellSys | MeasurableSet B}
    refine Measure.ext_of_generateFrom_of_iUnion C (fun n : ℕ => Iic (n : ℝ) ×ˢ univ)
      generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
    · ext p
      constructor
      · intro _; trivial
      · intro _
        obtain ⟨n, hn⟩ := exists_nat_ge p.1
        exact mem_iUnion.mpr ⟨n, hn, trivial⟩
    · intro n
      exact ⟨Iic (n : ℝ), by measurability, univ, by measurability, rfl⟩
    · intro n
      exact measure_ne_top ν' _
    · rintro s ⟨D, hD, B, hB, rfl⟩
      have hD' : MeasurableSet D := hD
      have hB' : MeasurableSet B := hB
      rw [Measure.map_apply hpair (hD'.prod hB'), Measure.compProd_apply_prod hD' hB']
      have hL : μ ((fun ω => (A ω, X ω)) ⁻¹' (D ×ˢ B)) =
          ∫⁻ ω, (B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω)) *
            (D.indicator (fun _ => (1 : ℝ≥0∞)) (A ω)) ∂μ := by
        rw [← lintegral_indicator_one (hpair (hD'.prod hB'))]
        congr 1
        funext ω
        by_cases hx : X ω ∈ B <;> by_cases ha : A ω ∈ D <;> simp [hx, ha]
      have hR : ∫⁻ r in D, κ r B ∂η =
          ∫⁻ r in Ioi 0, (∫⁻ 𝒳, B.indicator (fun _ => (1 : ℝ≥0∞)) 𝒳 ∂K r) *
            (D.indicator (fun _ => (1 : ℝ≥0∞)) r) * ENNReal.ofReal (a r) := by
        rw [show η = (volume.restrict (Ioi (0 : ℝ))).withDensity
            (fun r => ENNReal.ofReal (a r)) from rfl]
        rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hηmeas (hκmeas B hB') hD']
        have h1 : ∫⁻ r in D, ((fun r => ENNReal.ofReal (a r)) * fun r => κ r B) r
              ∂(volume.restrict (Ioi (0 : ℝ))) =
            ∫⁻ r in D, ENNReal.ofReal (a r) * K r B ∂(volume.restrict (Ioi (0 : ℝ))) := by
          rw [Measure.restrict_restrict hD']
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (hD'.inter measurableSet_Ioi)] with r hr
          have hr0 : 0 < (r : ℝ) := hr.2
          simp only [Pi.mul_apply, hκval r, ite_eq_left hr0]
        rw [h1, Measure.restrict_restrict hD']
        have h2 : D ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) ∩ D := Set.inter_comm _ _
        rw [h2]
        rw [show ∫⁻ r in Ioi (0 : ℝ) ∩ D, ENNReal.ofReal (a r) * K r B ∂volume =
            ∫⁻ r in Ioi (0 : ℝ), (D.indicator (fun _ => (1 : ℝ≥0∞)) r) *
              (ENNReal.ofReal (a r) * K r B) ∂volume by
          rw [← lintegral_indicator measurableSet_Ioi,
            ← lintegral_indicator (measurableSet_Ioi.inter hD')]
          congr 1
          funext r
          by_cases hi : r ∈ Ioi (0 : ℝ) <;> by_cases hd : r ∈ D <;>
            simp [Set.indicator, hi, hd]]
        refine lintegral_congr fun r => ?_
        have hint : (∫⁻ 𝒳, B.indicator (fun _ => (1 : ℝ≥0∞)) 𝒳 ∂K r) = K r B :=
          lintegral_indicator_one hB'
        rw [hint]
        ring
      rw [hL, hR]
      exact hdis (D.indicator (fun _ => (1 : ℝ≥0∞))) (B.indicator (fun _ => (1 : ℝ≥0∞)))
        (measurable_const.indicator hD') (measurable_const.indicator hB')
  calc
    ∫⁻ ω, H (X ω, A ω) ∂μ
        = ∫⁻ p, H (p.2, p.1) ∂(μ.map fun ω => (A ω, X ω)) := by
            exact (lintegral_map (hH.comp measurable_swap) hpair).symm
    _ = ∫⁻ p, H (p.2, p.1) ∂(η ⊗ₘ κ) := by rw [← hν'eq]
    _ = ∫⁻ r, (∫⁻ 𝒳, H (𝒳, r) ∂κ r) ∂η := by
            exact Measure.lintegral_compProd
              (f := fun p : ℝ × CellSys => H (p.2, p.1))
              (hH.comp measurable_swap)
    _ = ∫⁻ r, (∫⁻ 𝒳, H (𝒳, r) ∂κ r) * ENNReal.ofReal (a r) ∂(volume.restrict (Ioi (0 : ℝ))) := by
            rw [show η = (volume.restrict (Ioi (0 : ℝ))).withDensity
              (fun r => ENNReal.ofReal (a r)) from rfl]
            have hg : Measurable fun r : ℝ => ∫⁻ 𝒳, H (𝒳, r) ∂κ r :=
              hH.lintegral_kernel_prod_left' (κ := κ)
            rw [lintegral_withDensity_eq_lintegral_mul _ hηmeas hg]
            exact lintegral_congr fun r => mul_comm _ _
    _ = ∫⁻ r in Ioi 0, (∫⁻ 𝒳, H (𝒳, r) ∂K r) * ENNReal.ofReal (a r) := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
            have hr0 : 0 < (r : ℝ) := hr
            simp only [hκval r, ite_eq_left hr0]

theorem measurable_eval_CPath : Measurable fun p : CPath × ℝ≥0 => p.1.1 p.2 := by
  have hinst : (inferInstance : MeasurableSpace CPath) = BGW.Skorokhod.DLoc.instMeasurableSpace := by
    change MeasurableSpace.comap (Subtype.val : CPath → (ℝ≥0 → ℝ)) MeasurableSpace.pi = _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, BGW.Skorokhod.DLoc.instMeasurableSpace]
    congr 1
    funext t
    rw [MeasurableSpace.comap_comp]
    rfl
  have h := BGW.Skorokhod.DLoc.measurable_eval₂
  rw [← hinst] at h
  exact h

theorem measurable_scaleSys_param (α : ℝ) :
    Measurable fun p : CellSys × ℝ => scaleSys α p.2 p.1 := by
  rw [measurable_pi_iff]
  intro u
  apply Measurable.subtype_mk
  rw [measurable_pi_iff]
  intro s
  have heq : (fun p : CellSys × ℝ => (scaleSys α p.2 p.1 u).1 s) =
      fun p : CellSys × ℝ => p.2 * (p.1 u).1 (((p.2 ^ α).toNNReal) * s) := by
    funext p
    rw [show scaleSys α p.2 p.1 = fun u => scaleCPath p.2 ((p.2 ^ α).toNNReal) (p.1 u) from
      scaleSys_eq_scaleCPath α p.2 p.1]
    rfl
  change Measurable fun p : CellSys × ℝ => (scaleSys α p.2 p.1 u).1 s
  rw [heq]
  have hval : Measurable fun p : CellSys × ℝ => (p.1 u).1 (((p.2 ^ α).toNNReal) * s) := by
    have htime : Measurable fun p : CellSys × ℝ => (((p.2 ^ α).toNNReal) * s : ℝ≥0) := by
      fun_prop
    have hcp : Measurable fun p : CellSys × ℝ => p.1 u :=
      (measurable_pi_apply u).comp measurable_fst
    exact measurable_eval_CPath.comp (hcp.prodMk htime)
  exact measurable_snd.mul hval

end GrowthFragmentationArea
