/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N9.RestartLaw
public import Mathlib.MeasureTheory.Function.Floor

/-! # Restart at the last grid level below the supremum -/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N9

open GrowthFragmentationMartingales GrowthFragmentationArea.N7
open GrowthFragmentationMartingales.N17 (upperPassage)
open BGW.Skorokhod (DLoc)

noncomputable def gridIndex (x s : ℝ) : ℕ := ⌈s / x⌉₊ - 1

theorem gridIndex_eq_iff {x s : ℝ} (hx : 0 < x) (hs : 0 < s) {k : ℕ} :
    gridIndex x s = k ↔ s ∈ Ioc ((k : ℝ) * x) ((k : ℝ) * x + x) := by
  have hn := Nat.ceil_pos.mpr (div_pos hs hx)
  have he : gridIndex x s = k ↔ ⌈s / x⌉₊ = k + 1 := by unfold gridIndex; omega
  have hk : ⌈s / x⌉₊ = k + 1 ↔ k < ⌈s / x⌉₊ ∧ ⌈s / x⌉₊ ≤ k + 1 := by omega
  rw [he, hk, Nat.lt_ceil, Nat.ceil_le, lt_div_iff₀ hx, div_le_iff₀ hx,
    Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  rfl

theorem measurable_gridIndex (x : ℝ) : Measurable (gridIndex x) :=
  (measurable_of_countable (fun n : ℕ => n - 1)).comp
    (Nat.measurable_ceil.comp (measurable_id.div_const x))

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {c cm cp : Characteristics} {q p : ℝ} {μ : Measure Ω} {ν : Measure X} {νp : Measure Y}
  {A : Ω → ℝ} {η : X → Path} {ηp : Y → Path} {ζ : X → ℝ≥0∞} {ζp : Y → ℝ≥0∞}
  {Z : X → Marks}

noncomputable def gridDriver (hη : IsDriver cm η ζ ν) (x : ℝ) (w : X) : DLoc :=
  let k := gridIndex x (pathSup (η w))
  if k = 0 then GrowthFragmentationMartingales.N4.driverPath hη w else restartAt hη (k * x) w

theorem measurable_gridDriver (hη : IsDriver cm η ζ ν) {x : ℝ} (hx : 0 < x) :
    Measurable (gridDriver hη x) := by
  let k (w : X) := gridIndex x (pathSup (η w))
  have hk : Measurable k := (measurable_gridIndex x).comp
    (measurable_pathSup hη.cadlag hη.measurable)
  let F (i : ℕ) (w : X) :=
    if i = 0 then GrowthFragmentationMartingales.N4.driverPath hη w else restartAt hη (i * x) w
  have hF (i : ℕ) : Measurable (F i) := by
    by_cases hi : i = 0
    · simpa only [F, ite_eq_left hi] using GrowthFragmentationMartingales.N4.measurable_driverPath hη
    · simpa only [F, ite_eq_right hi] using measurable_restartAt hη (show 0 < (i : ℝ) * x by positivity)
  have hf : Measurable (Function.uncurry F) := measurable_from_prod_countable_right hF
  exact hf.comp (hk.prodMk measurable_id)

theorem measure_gridDriver_conditional (h : IsStanding c q p) (hcm : cm.IsShiftOf c q)
    (hcp : cp.IsShiftOf c p) (hm : IsAreaMarked cm μ A η ζ Z ν) (hp : IsDriver cp ηp ζp νp)
    (hA : Measurable A) [IsProbabilityMeasure μ] {x : ℝ} (hx : 0 < x)
    {T : Set (DLoc × Marks)} (hT : MeasurableSet T) :
    ν {w | (gridDriver hm.isDriver x w, Z w) ∈ T} * ν {w | pathSup (η w) ≤ x} =
      ν {w | (GrowthFragmentationMartingales.N4.driverPath hm.isDriver w, Z w) ∈ T ∧
        pathSup (η w) ≤ x} := by
  let hη := hm.isDriver
  let : IsProbabilityMeasure ν := hη.isProbabilityMeasure
  let D := GrowthFragmentationMartingales.N4.driverPath hη
  let K (w : X) := gridIndex x (pathSup (η w))
  let J (w : X) := (gridDriver hη x w, Z w)
  let S : Set X := {w | pathSup (η w) ≤ x}
  let liftSet (U : Set (DLoc × Marks)) : Set (DLoc × Marks) :=
    {v | v ∈ U ∧ pathSup v.1.1 ≤ x}
  let T' := liftSet T
  let m (i : ℕ) := if i = 0 then 1 else ν {w | passageAbove (η w) (i * x) < ⊤}
  have hJ : Measurable J := (measurable_gridDriver hη hx).prodMk hm.measurable_marks
  have hK : Measurable K := (measurable_gridIndex x).comp (measurable_pathSup hη.cadlag hη.measurable)
  have hD := (GrowthFragmentationMartingales.N4.measurable_driverPath hη).prodMk hm.measurable_marks
  have hbin (U : Set (DLoc × Marks)) (hU : MeasurableSet U) (i : ℕ) :
      ν {w | J w ∈ U ∧ K w = i} = m i * ν ((fun w => (D w, Z w)) ⁻¹' liftSet U) := by
    have hT' : MeasurableSet (liftSet U) := hU.inter (measurableSet_le
      ((measurable_pathSup (fun f : DLoc => f.2) DLoc.measurable_eval).comp measurable_fst)
      measurable_const)
    by_cases hi : i = 0
    · subst i
      have he : {w | J w ∈ U ∧ K w = 0} =ᵐ[ν] (fun w => (D w, Z w)) ⁻¹' liftSet U := by
        filter_upwards [ae_pathSup_pos h hcm hη] with w hw
        have hk : K w = 0 ↔ pathSup (η w) ≤ x := by
          simpa [K, hw] using (gridIndex_eq_iff hx hw (k := 0))
        have hj (h0 : K w = 0) : gridDriver hη x w = D w := ite_eq_left h0
        apply propext
        change ((gridDriver hη x w, Z w) ∈ U ∧ K w = 0) ↔
          ((D w, Z w) ∈ U ∧ pathSup (η w) ≤ x)
        exact ⟨fun ⟨ht, hk'⟩ => ⟨hj hk' ▸ ht, hk.mp hk'⟩,
          fun ⟨ht, hs⟩ => ⟨(hj (hk.mpr hs)).symm ▸ ht, hk.mpr hs⟩⟩
      rw [measure_congr he]
      simp [m]
    · let a : ℝ := i * x
      have ha : 0 < a := by dsimp [a]; positivity
      let E : Set X := {w | passageAbove (η w) a < ⊤}
      let R (w : X) := (restartAt hη a w, Z w)
      have hR : Measurable R := (measurable_restartAt hη ha).prodMk hm.measurable_marks
      have he : {w | J w ∈ U ∧ K w = i} =ᵐ[ν] (R ⁻¹' liftSet U ∩ E) := by
        filter_upwards [ae_pathSup_pos h hcm hη, ae_lower_path h hcm hη,
          h.ae_eq_at_passageAbove_lower hcm hη ha] with w hw hb hh
        have hE : w ∈ E ↔ a < pathSup (η w) := by
          change passageAbove (η w) a < ⊤ ↔ _
          rw [passageAbove_eq_upperPassage (hη.zero w) ha,
            upperPassage_lt_top_iff_lt_sup hb.1]
        have hS (hE' : w ∈ E) : pathSup (R w).1.1 = pathSup (η w) - a := by
          have hτ : upperPassage a (η w) = passageAbove (η w) a :=
            (passageAbove_eq_upperPassage (hη.zero w) ha).symm
          have hf' : upperPassage a (D w).1 < ⊤ := by
            change upperPassage a (η w) < ⊤
            rwa [hτ]
          have hh' : (D w).1 (upperPassage a (D w).1).toNNReal = a := by
            change η w (upperPassage a (η w)).toNNReal = a
            rw [hτ]
            exact hh hE'
          have hshift := pathSup_shift_at_passage (f := D w) hb.1 hf' hh'
          change pathSup (DLoc.shift (passageAbove (η w) a).toNNReal (D w)).1 =
            pathSup (η w) - a
          rw [← hτ]
          exact hshift
        have hk : K w = i ↔ w ∈ E ∧ pathSup (η w) ≤ a + x := by
          change gridIndex x (pathSup (η w)) = i ↔ _
          rw [gridIndex_eq_iff hx hw, hE]
          rfl
        have hj (hk' : K w = i) : J w = R w := by
          have h' : gridDriver hη x w = restartAt hη a w := by
            change (if K w = 0 then D w else restartAt hη ((K w : ℝ) * x) w) = _
            rw [hk', ite_eq_right hi]
          exact Prod.ext h' rfl
        apply propext
        change (J w ∈ U ∧ K w = i) ↔ ((R w ∈ U ∧ pathSup (R w).1.1 ≤ x) ∧ w ∈ E)
        constructor
        · rintro ⟨ht, hk'⟩
          obtain ⟨he', hs⟩ := hk.mp hk'
          refine ⟨⟨?_, ?_⟩, he'⟩
          · rwa [← hj hk']
          · rw [hS he']
            linarith
        · rintro ⟨⟨ht, hs⟩, he'⟩
          have hk' := hk.mpr ⟨he', by rw [hS he'] at hs; linarith⟩
          exact ⟨(hj hk').symm ▸ ht, hk'⟩
      rw [measure_congr he, ← Measure.restrict_apply (hR hT'), ← Measure.map_apply hR hT',
        map_restart_marks h hcm hcp hm hp hA ha, Measure.smul_apply, smul_eq_mul,
        Measure.map_apply hD hT']
      simp only [m, ite_eq_right hi, a, D]
  have hsum : ν (J ⁻¹' T) = (∑' i, m i) * ν ((fun w => (D w, Z w)) ⁻¹' T') := by
    have hu : J ⁻¹' T = ⋃ i, {w | J w ∈ T ∧ K w = i} := by ext w; simp
    rw [hu, measure_iUnion (f := fun i : ℕ => {w | J w ∈ T ∧ K w = i})]
    · simp_rw [hbin T hT]
      rw [ENNReal.tsum_mul_right]
    · intro i j hij
      exact disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
    · exact fun _ => (hJ hT).inter (measurableSet_eq_fun hK measurable_const)
  have hone : (∑' i, m i) * ν S = 1 := by
    have hcall := measure_iUnion (μ := ν) (f := fun i : ℕ => {w | J w ∈ (univ : Set _) ∧ K w = i})
      (fun i j hij => disjoint_left.mpr fun w hi hj => hij (hi.2.symm.trans hj.2))
      (fun _ => MeasurableSet.univ.inter (measurableSet_eq_fun hK measurable_const))
    have hmass (i : ℕ) : ν {w | J w ∈ (univ : Set _) ∧ K w = i} = m i * ν S := by
      have he : (fun w => (D w, Z w)) ⁻¹' liftSet univ = S := by
        ext w
        change (True ∧ pathSup (η w) ≤ x) ↔ _
        simp [S]
      rw [hbin univ MeasurableSet.univ, he]
    have hu : (⋃ i, {w | J w ∈ (univ : Set _) ∧ K w = i}) = univ := by ext w; simp
    rw [hu, measure_univ] at hcall
    simp_rw [hmass, ENNReal.tsum_mul_right] at hcall
    exact hcall.symm
  change ν (J ⁻¹' T) * ν S = ν ((fun w => (D w, Z w)) ⁻¹' T')
  rw [hsum, mul_right_comm, hone, one_mul]

end GrowthFragmentationArea.N9
