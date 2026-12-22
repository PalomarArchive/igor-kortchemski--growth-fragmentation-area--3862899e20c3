/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N12.Scaling
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Independence.Process.Basic

/-! Splitting one coordinate from an infinite product. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal MeasureTheory

namespace GrowthFragmentationArea.N12

open GrowthFragmentationArea

lemma indepFun_eval_compl {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (j : ι) :
    IndepFun (fun w : ι → Ω => w j) (fun w (i : {i : ι // i ∈ {i | i ≠ j}}) => w i)
      (Measure.infinitePi fun _ : ι => μ) := by
  let I : Set ι := {j}
  let J : Set ι := {i | i ≠ j}
  have hIJ : Disjoint I J := by
    rw [Set.disjoint_left]
    intro i hiI hiJ
    simp only [I, mem_singleton_iff] at hiI
    simp only [J, mem_ofPred_eq] at hiJ
    exact hiJ hiI
  have h := (iIndepFun_infinitePi (P := fun _ : ι => μ) (X := fun _ w => w)
    (by fun_prop)).indepFun_set I J hIJ (fun i => measurable_pi_apply i)
  have hc := h.comp (measurable_pi_apply (⟨j, by simp [I]⟩ : I)) measurable_id
  dsimp only [I, J] at hc
  exact hc

lemma weightedSum_eq_add_compl {ι : Type*} [DecidableEq ι] (m : ℝ)
    (x z : ι → ℝ) (j : ι) (hxj : 0 ≤ x j) (hzj : 0 ≤ z j)
    (hfin : (∑' i, ENNReal.ofReal (x i ^ m) * ENNReal.ofReal (z i)) ≠ ∞) :
    weightedSum m x z = x j ^ m * z j +
      weightedSum m (fun i : {i : ι // i ∈ {i | i ≠ j}} => x i)
      (fun i => z i) := by
  let f : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (x i ^ m) * ENNReal.ofReal (z i)
  have hsum := ENNReal.sum_add_tsum_compl ({j} : Finset ι) f
  have hsets : (({j} : Finset ι) : Set ι)ᶜ = {i | i ≠ j} := by
    ext i
    simp
  rw [hsets] at hsum
  have hrest : (∑' i : {i : ι // i ∈ {i | i ≠ j}}, f i) ≠ ∞ := by
    apply ne_top_of_le_ne_top hfin
    rw [← hsum]
    exact le_add_left le_rfl
  unfold weightedSum
  change (∑' i, f i).toReal = _ + (∑' i : {i : ι // i ∈ {i | i ≠ j}}, f i).toReal
  rw [← hsum]
  simp only [Finset.sum_singleton]
  rw [ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hrest]
  congr 1
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hxj m), ENNReal.toReal_ofReal]
  exact mul_nonneg (Real.rpow_nonneg hxj m) hzj

lemma measurable_weightedSum {ι : Type*} [Countable ι] (m : ℝ) (x : ι → ℝ) :
    Measurable (fun z : ι → ℝ => weightedSum m x z) := by
  apply ENNReal.measurable_toReal.comp
  apply Measurable.tsum
  intro i
  exact (ENNReal.measurable_ofReal.comp measurable_const).mul
    (ENNReal.measurable_ofReal.comp (measurable_pi_apply i))

lemma weightedLaw_eq_conv {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] [Countable ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ) (m : ℝ) (x : ι → ℝ) (j : ι)
    (hA : Measurable A) (hxj : 0 ≤ x j) (hAj : ∀ w, 0 ≤ A w)
    (hfin : ∀ w : ι → Ω,
      (∑' i, ENNReal.ofReal (x i ^ m) * ENNReal.ofReal (A (w i))) ≠ ∞) :
    weightedLaw μ A m x = (μ.map A).map (fun r => x j ^ m * r) ∗
      weightedLaw μ A m (fun i : {i : ι // i ∈ {i | i ≠ j}} => x i) := by
  let J : Set ι := {i | i ≠ j}
  let P : Measure (ι → Ω) := Measure.infinitePi fun _ : ι => μ
  let X : (ι → Ω) → ℝ := fun w => x j ^ m * A (w j)
  let Y : (ι → Ω) → ℝ := fun w =>
    weightedSum m (fun i : J => x i) (fun i => A (w i))
  have hR : Measurable (fun w : ι → Ω => (fun i : J => w i)) := by fun_prop
  have hAR : Measurable (fun w : ι → Ω => (fun i : J => A (w i))) := by
    exact measurable_pi_iff.mpr fun i => hA.comp (measurable_pi_apply (i : ι))
  have hX : Measurable X := measurable_const_mul _ |>.comp (hA.comp (measurable_pi_apply j))
  have hY : Measurable Y := (measurable_weightedSum m (fun i : J => x i)).comp hAR
  have hind : IndepFun X Y P := by
    have h := (indepFun_eval_compl μ j).comp
      ((measurable_const_mul (x j ^ m)).comp hA)
      ((measurable_weightedSum m (fun i : J => x i)).comp
        (measurable_pi_iff.mpr fun i => hA.comp (measurable_pi_apply i)))
    exact h
  have hPX : P.map X = (μ.map A).map (fun r => x j ^ m * r) := by
    calc
      P.map X = (P.map (fun w : ι → Ω => A (w j))).map (fun r => x j ^ m * r) :=
        (Measure.map_map (measurable_const_mul _) (hA.comp (measurable_pi_apply j))).symm
      _ = _ := by
        congr 1
        calc
          P.map (fun w : ι → Ω => A (w j)) = (P.map (fun w : ι → Ω => w j)).map A :=
            (Measure.map_map hA (measurable_pi_apply j)).symm
          _ = _ := by rw [show P = Measure.infinitePi (fun _ : ι => μ) from rfl,
            Measure.infinitePi_map_eval]
  have hPY : P.map Y = weightedLaw μ A m (fun i : J => x i) := by
    calc
      P.map Y = (P.map (fun w : ι → Ω => (fun i : J => w i))).map
          (fun z : J → Ω => weightedSum m (fun i : J => x i) (fun i => A (z i))) :=
        (Measure.map_map ((measurable_weightedSum m (fun i : J => x i)).comp
          (measurable_pi_iff.mpr fun i => hA.comp (measurable_pi_apply i))) hR).symm
      _ = _ := by
        rw [show P = Measure.infinitePi (fun _ : ι => μ) from rfl]
        rw [show (fun w : ι → Ω => (fun i : J => w i)) = J.domRestrict from rfl,
          Measure.infinitePi_map_restrict']
        rfl
  unfold weightedLaw
  change P.map (fun w => weightedSum m x fun i => A (w i)) = _
  have hpoint : (fun w : ι → Ω => weightedSum m x fun i => A (w i)) = fun w => X w + Y w := by
    funext w
    exact weightedSum_eq_add_compl m x (fun i => A (w i)) j hxj (hAj (w j)) (hfin w)
  rw [hpoint]
  calc
    P.map (fun w => X w + Y w) = (P.map (fun w => (X w, Y w))).map (fun q : ℝ × ℝ => q.1 + q.2) :=
      (Measure.map_map measurable_add (hX.prodMk hY)).symm
    _ = ((P.map X).prod (P.map Y)).map (fun q : ℝ × ℝ => q.1 + q.2) := by
      rw [hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    _ = _ := by rw [hPX, hPY]; rfl

lemma weightedSum_tsum_ne_top_of_finite {ι : Type*} (m : ℝ) (x z : ι → ℝ)
    (hm : 0 < m) (hxnonneg : ∀ i, 0 ≤ x i) (hx : {i | 0 < x i}.Finite) :
    (∑' i, ENNReal.ofReal (x i ^ m) * ENNReal.ofReal (z i)) ≠ ∞ := by
  rw [tsum_eq_sum (s := hx.toFinset)]
  · exact ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · intro i hi
    have hxi : x i = 0 := by
      apply le_antisymm _ (hxnonneg i)
      by_contra hpos
      exact hi (hx.mem_toFinset.mpr (lt_of_not_ge hpos))
    rw [hxi, Real.zero_rpow hm.ne']
    simp


lemma weightedSum_update_eq_compl {ι : Type*} [DecidableEq ι] (m : ℝ)
    (x z : ι → ℝ) (j : ι) (hm : 0 < m) :
    weightedSum m (Function.update x j 0) z =
      weightedSum m (fun i : {i : ι // i ∈ {i | i ≠ j}} => x i) (fun i => z i) := by
  unfold weightedSum
  let F : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (x i ^ m) * ENNReal.ofReal (z i)
  change (∑' i, ENNReal.ofReal (Function.update x j 0 i ^ m) * ENNReal.ofReal (z i)).toReal =
    (∑' i : {i : ι // i ∈ {i | i ≠ j}}, F i).toReal
  congr 1
  have hleft : (∑' i, ENNReal.ofReal (Function.update x j 0 i ^ m) * ENNReal.ofReal (z i)) =
      ∑' i, if i = j then 0 else F i := by
    apply tsum_congr
    intro i
    by_cases hi : i = j
    · subst i
      simp [F, Real.zero_rpow hm.ne']
    · simp [F, hi]
  rw [hleft]
  calc
    _ = ∑' i, {i : ι | i ≠ j}.indicator F i := by
      apply tsum_congr
      intro i
      by_cases hi : i = j <;> simp [Set.indicator, hi]
    _ = _ := (tsum_subtype (s := {i : ι | i ≠ j}) (f := F)).symm

lemma weightedSum_eq_add_update {ι : Type*} [DecidableEq ι] (m : ℝ)
    (x z : ι → ℝ) (j : ι) (hm : 0 < m) (hxj : 0 ≤ x j) (hzj : 0 ≤ z j)
    (hfin : (∑' i, ENNReal.ofReal (x i ^ m) * ENNReal.ofReal (z i)) ≠ ∞) :
    weightedSum m x z = x j ^ m * z j + weightedSum m (Function.update x j 0) z := by
  rw [weightedSum_update_eq_compl m x z j hm]
  exact weightedSum_eq_add_compl m x z j hxj hzj hfin

lemma weightedLaw_eq_conv_update {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] [Countable ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ) (m : ℝ) (x : ι → ℝ) (j : ι)
    (hA : Measurable A) (hm : 0 < m) (hxj : 0 ≤ x j) (hAj : ∀ w, 0 ≤ A w)
    (hfin : ∀ w : ι → Ω,
      (∑' i, ENNReal.ofReal (x i ^ m) * ENNReal.ofReal (A (w i))) ≠ ∞) :
    weightedLaw μ A m x = (μ.map A).map (fun r => x j ^ m * r) ∗
      weightedLaw μ A m (Function.update x j 0) := by
  let J : Set ι := {i | i ≠ j}
  let P : Measure (ι → Ω) := Measure.infinitePi fun _ : ι => μ
  let X : (ι → Ω) → ℝ := fun w => x j ^ m * A (w j)
  let Y : (ι → Ω) → ℝ := fun w => weightedSum m (Function.update x j 0) (fun i => A (w i))
  have hR : Measurable (fun w : ι → Ω => (fun i : J => w i)) := by fun_prop
  have hAR : Measurable (fun w : ι → Ω => (fun i : J => A (w i))) :=
    measurable_pi_iff.mpr fun i => hA.comp (measurable_pi_apply (i : ι))
  have hX : Measurable X := measurable_const_mul _ |>.comp (hA.comp (measurable_pi_apply j))
  have hY : Measurable Y := (measurable_weightedSum m _).comp
    (measurable_pi_iff.mpr fun i => hA.comp (measurable_pi_apply i))
  have hYc : (fun w : ι → Ω => weightedSum m (fun i : J => x i) (fun i => A (w i))) = Y := by
    funext w
    exact (weightedSum_update_eq_compl m x (fun i => A (w i)) j hm).symm
  have hind : IndepFun X Y P := by
    have h := (indepFun_eval_compl μ j).comp
      ((measurable_const_mul (x j ^ m)).comp hA)
      ((measurable_weightedSum m (fun i : J => x i)).comp
        (measurable_pi_iff.mpr fun i => hA.comp (measurable_pi_apply i)))
    exact h.congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun w => congrFun hYc w)
  have hPX : P.map X = (μ.map A).map (fun r => x j ^ m * r) := by
    calc
      P.map X = (P.map (fun w : ι → Ω => A (w j))).map (fun r => x j ^ m * r) :=
        (Measure.map_map (measurable_const_mul _) (hA.comp (measurable_pi_apply j))).symm
      _ = _ := by
        congr 1
        calc
          P.map (fun w : ι → Ω => A (w j)) = (P.map (fun w : ι → Ω => w j)).map A :=
            (Measure.map_map hA (measurable_pi_apply j)).symm
          _ = _ := by rw [show P = Measure.infinitePi (fun _ : ι => μ) from rfl,
            Measure.infinitePi_map_eval]
  have hPY : P.map Y = weightedLaw μ A m (Function.update x j 0) := rfl
  unfold weightedLaw
  change P.map (fun w => weightedSum m x fun i => A (w i)) = _
  have hpoint : (fun w : ι → Ω => weightedSum m x fun i => A (w i)) = fun w => X w + Y w := by
    funext w
    exact weightedSum_eq_add_update m x (fun i => A (w i)) j hm hxj (hAj (w j)) (hfin w)
  rw [hpoint]
  calc
    P.map (fun w => X w + Y w) = (P.map (fun w => (X w, Y w))).map (fun q : ℝ × ℝ => q.1 + q.2) :=
      (Measure.map_map measurable_add (hX.prodMk hY)).symm
    _ = ((P.map X).prod (P.map Y)).map (fun q : ℝ × ℝ => q.1 + q.2) := by
      rw [hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    _ = _ := by rw [hPX, hPY]; rfl

end GrowthFragmentationArea.N12
