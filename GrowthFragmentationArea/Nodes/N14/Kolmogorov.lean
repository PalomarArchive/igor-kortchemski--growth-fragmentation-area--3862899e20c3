/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N14.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Node N14: Kolmogorov extension for countable products of a standard Borel space

Given compatible probability measures `μ n` on `Π i : Iic n, X` for a standard Borel space `X`,
we build a probability measure `P` on `ℕ → X` whose restriction to the first `n + 1`
coordinates is `μ n`. The construction uses the Ionescu-Tulcea theorem with conditional
kernels obtained by disintegration (`Measure.condKernel`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology Preorder
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N14

/-- Splitting the first `n + 2` coordinates into the first `n + 1` and the last one. -/
private noncomputable def splitEquiv (X : Type*) [MeasurableSpace X] (n : ℕ) :
    (Π _ : Finset.Iic (n + 1), X) ≃ᵐ (Π _ : Finset.Iic n, X) × X where
  toFun x := (frestrictLe₂ (π := fun _ : ℕ => X) (Nat.le_succ n) x,
    x ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
  invFun p := fun i =>
    if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
  left_inv x := by
    funext i
    by_cases h : i.1 ≤ n
    · simp [h]
    · have hi : i.1 = n + 1 := by
        have hi_le : i.1 ≤ n + 1 := Finset.mem_Iic.mp i.2
        omega
      change (if h' : i.1 ≤ n then x ⟨i.1, _⟩ else x ⟨n + 1, _⟩) = x i
      rw [dite_eq_right h]
      exact congrArg x (Subtype.ext hi.symm)
  right_inv p := by
    apply Prod.ext
    · funext i
      have h : i.1 ≤ n := Finset.mem_Iic.mp i.2
      simp [h]
    · simp
  measurable_toFun :=
    Measurable.prodMk (measurable_frestrictLe₂ (X := fun _ : ℕ => X) (Nat.le_succ n))
      (measurable_pi_apply _)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    change Measurable fun p : (Π _ : Finset.Iic n, X) × X =>
      if h : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2
    by_cases h : i.1 ≤ n
    · have he : (fun p : (Π _ : Finset.Iic n, X) × X =>
          if h' : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h'⟩ else p.2) =
          fun p => p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ := by
        funext p
        exact dite_eq_left h
      rw [he]
      exact (measurable_pi_apply _).comp measurable_fst
    · have he : (fun p : (Π _ : Finset.Iic n, X) × X =>
          if h' : i.1 ≤ n then p.1 ⟨i.1, Finset.mem_Iic.mpr h'⟩ else p.2) =
          fun p => p.2 := by
        funext p
        exact dite_eq_right h
      rw [he]
      exact measurable_snd

/-- General Kolmogorov extension theorem for a countable product of a standard Borel space. -/
theorem exists_projective_limit {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : (n : ℕ) → Measure (Π _ : Finset.Iic n, X))
    [∀ n, IsProbabilityMeasure (μ n)]
    (hcompat : ∀ a b (hab : a ≤ b),
      (μ b).map (frestrictLe₂ (π := fun _ : ℕ => X) hab) = μ a) :
    ∃ P : Measure (ℕ → X), IsProbabilityMeasure P ∧
      ∀ n, P.map (frestrictLe (π := fun _ : ℕ => X) n) = μ n := by
  classical
  let splitFun : (n : ℕ) → (Π _ : Finset.Iic (n + 1), X) → (Π _ : Finset.Iic n, X) × X :=
    fun n a => (frestrictLe₂ (π := fun _ : ℕ => X) (Nat.le_succ n) a,
      a ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
  have hsplitFun_eq (n : ℕ) : (splitEquiv X n).toFun = splitFun n := rfl
  have hsplitFun_meas (n : ℕ) : Measurable (splitFun n) := by
    unfold splitFun
    exact Measurable.prodMk (measurable_frestrictLe₂ (X := fun _ : ℕ => X) (Nat.le_succ n))
      (measurable_pi_apply _)
  let ρ : (n : ℕ) → Measure ((Π _ : Finset.Iic n, X) × X) := fun n =>
    (μ (n + 1)).map (splitFun n)
  have hρ_prob (n : ℕ) : IsProbabilityMeasure (ρ n) := by
    unfold ρ
    infer_instance
  let κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, (fun _ : ℕ => X) i) ((fun _ : ℕ => X) (n + 1)) :=
    fun n => (ρ n).condKernel
  have hκ_markov (n : ℕ) : IsMarkovKernel (κ n) := by
    unfold κ
    infer_instance
  have hρ_fst (n : ℕ) : (ρ n).fst = μ n := by
    unfold ρ
    change ((μ (n + 1)).map (fun a : (Π _ : Finset.Iic (n + 1), X) =>
      (frestrictLe₂ (π := fun _ : ℕ => X) (Nat.le_succ n) a,
        a ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩))).fst = μ n
    rw [Measure.fst_map_prodMk]
    · exact hcompat n (n + 1) (Nat.le_succ n)
    · exact measurable_frestrictLe₂ (X := fun _ : ℕ => X) (Nat.le_succ n)
    · exact measurable_pi_apply _
  have hρ_disint (n : ℕ) : μ n ⊗ₘ κ n = ρ n := by
    have h := (inferInstance : (ρ n).IsCondKernel (ρ n).condKernel).disintegrate
    change (ρ n).fst ⊗ₘ κ n = ρ n at h
    rwa [hρ_fst n] at h
  let P : Measure (ℕ → X) := (Kernel.traj (X := fun _ : ℕ => X) κ 0) ∘ₘ (μ 0)
  have hP_prob : IsProbabilityMeasure P := by
    unfold P
    infer_instance
  have hmap_frestrictLe_split (a : ℕ) (ν : Measure (Π _ : Finset.Iic 0, X)) [IsFiniteMeasure ν] :
      (((Kernel.traj (X := fun _ : ℕ => X) κ 0) ∘ₘ ν).map
          (frestrictLe (π := fun _ : ℕ => X) a)) ⊗ₘ κ a =
        ((Kernel.traj (X := fun _ : ℕ => X) κ 0) ∘ₘ ν).map
          (fun x : ℕ → X => (frestrictLe (π := fun _ : ℕ => X) a x, x (a + 1))) := by
    rw [Measure.compProd_eq_comp_prod, Measure.map_comp _ _ (by fun_prop),
      Kernel.traj_map_frestrictLe, Measure.comp_assoc, Measure.map_comp _ _ (by fun_prop)]
    congr with x₀ : 1
    rw [Kernel.comp_apply, ← Measure.compProd_eq_comp_prod, Kernel.map_apply _ (by fun_prop),
      Kernel.partialTraj_compProd_eq_map_traj zero_le]
  have hP0 : P.map (frestrictLe (π := fun _ : ℕ => X) 0) = μ 0 := by
    unfold P
    rw [Measure.map_comp _ _ (measurable_frestrictLe (X := fun _ : ℕ => X) 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
    simp
  have hPsucc : ∀ n : ℕ, P.map (frestrictLe (π := fun _ : ℕ => X) n) = μ n →
      P.map (frestrictLe (π := fun _ : ℕ => X) (n + 1)) = μ (n + 1) := by
    intro n ih
    have hjoint : P.map (fun x : ℕ → X =>
        (frestrictLe (π := fun _ : ℕ => X) n x, x (n + 1))) = ρ n := by
      rw [← hmap_frestrictLe_split n (μ 0), ih, hρ_disint]
    have hsplit : (fun x : ℕ → X =>
        (frestrictLe (π := fun _ : ℕ => X) n x, x (n + 1))) =
        splitFun n ∘ frestrictLe (π := fun _ : ℕ => X) (n + 1) := by
      funext x
      apply Prod.ext
      · exact (frestrictLe₂_comp_frestrictLe (Nat.le_succ n)) ▸ rfl
      · rfl
    have hmap_eq : (P.map (frestrictLe (π := fun _ : ℕ => X) (n + 1))).map (splitFun n) =
        (μ (n + 1)).map (splitFun n) := by
      rw [Measure.map_map (hsplitFun_meas n)
        (measurable_frestrictLe (X := fun _ : ℕ => X) (n + 1))]
      rw [← hsplit]
      simpa [ρ] using hjoint
    have hsplitFun_eq_toFun : splitFun n = (splitEquiv X n).toFun := (hsplitFun_eq n).symm
    rw [hsplitFun_eq_toFun] at hmap_eq
    exact MeasurableEmbedding.map_injective (splitEquiv X n).measurableEmbedding hmap_eq
  refine ⟨P, hP_prob, ?_⟩
  intro n
  induction n with
  | zero => exact hP0
  | succ n ih => exact hPsucc n ih

end GrowthFragmentationArea.N14
