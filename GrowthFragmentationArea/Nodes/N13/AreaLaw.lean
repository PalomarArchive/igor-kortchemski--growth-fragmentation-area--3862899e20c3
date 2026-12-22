/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N13.Generation
public import GrowthFragmentationArea.Nodes.N13.MonotoneDeriv
public import GrowthFragmentationArea.Nodes.N11Series
public import GrowthFragmentationArea.Nodes.N15Scaling

/-!
# Node N13: laws of generation-decomposed areas

This file proves the generation decomposition of the intrinsic area, the joint law of the
generation-`n` prefix and the unit areas of the generation-`n` subtrees, and the resulting
conditional expectation formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N13

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 GrowthFragmentationMartingales.N20

/-- The unit intrinsic area associated with a driver array. -/
noncomputable def blockArea (α ωm : ℝ) (D : DrivingArray) : ℝ :=
  area α 1 ωm (fun v => (D v).1.1) (fun v => (D v).2)

private theorem measurable_cell_eval_drivingArray (α : ℝ) (u : Ulam) (t : ℝ≥0) :
    Measurable fun D : DrivingArray =>
      cell α 1 (fun v => (D v).1.1) (fun v => (D v).2) u t := by
  have hsize (u : Ulam) : Measurable fun D : DrivingArray =>
      initialSize α 1 (fun v => (D v).1.1) (fun v => (D v).2) u :=
    N20.measurable_initialSize_array measurable_const measurable_id α u
  cases u with
  | nil =>
      change Measurable fun D : DrivingArray =>
        cellProcess α 1 (D []).1.1 (D []).2 t
      exact measurable_cellProcess_eval measurable_const
        ((measurable_pi_apply ([] : Ulam)).fst)
        ((measurable_pi_apply ([] : Ulam)).snd) measurable_const α
  | cons j u =>
      change Measurable fun D : DrivingArray =>
        cellProcess α (initialSize α 1 (fun v => (D v).1.1) (fun v => (D v).2) (j :: u))
          (D (j :: u)).1.1 (D (j :: u)).2 t
      exact measurable_cellProcess_eval (hsize (j :: u))
        ((measurable_pi_apply (j :: u)).fst)
        ((measurable_pi_apply (j :: u)).snd) measurable_const α

theorem measurable_genSum_array (α q : ℝ) (n : ℕ) :
    Measurable fun D : DrivingArray =>
      genSum α 1 (fun v => (D v).1.1) (fun v => (D v).2) q n := by
  unfold genSum
  refine Measurable.tsum fun u => ?_
  have hm := measurable_cell_eval_drivingArray α u.1 0
  exact Measurable.ite (measurableSet_lt measurable_const hm)
    (ENNReal.measurable_ofReal.comp (hm.pow_const q)) measurable_const

theorem measurable_genLimit_array (α q : ℝ) :
    Measurable fun D : DrivingArray =>
      genLimit α 1 (fun v => (D v).1.1) (fun v => (D v).2) q := by
  unfold genLimit genMartingale
  exact Measurable.liminf fun n => measurable_genSum_array α q (n + 1)

theorem measurable_blockArea (α ωm : ℝ) : Measurable (blockArea α ωm) := by
  unfold blockArea area
  exact ENNReal.measurable_toReal.comp (measurable_genLimit_array α ωm)

theorem blockArea_drivingArray {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (α ωm : ℝ) (ω : Ω) :
    blockArea α ωm (drivingArray h ω) = area α 1 ωm (ξ ω) (ζ ω) := by
  rfl

/-- The array of drivers is an i.i.d. product. -/
theorem map_drivingArray_eq_infinitePi {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) :
    μ.map (drivingArray h) =
      Measure.infinitePi (fun _ : Ulam => μ.map (fun ω => drivingArray h ω [])) := by
  have : IsProbabilityMeasure μ := (h.isDriver []).isProbabilityMeasure
  have hD : Measurable (drivingArray h) := measurable_drivingArray h
  have hI : iIndepFun (fun u ω => drivingArray h ω u) μ := iIndepFun_drivingArray h
  have hmap := hI.map_fun_eq_infinitePi_map (fun u => (measurable_pi_apply u).comp hD)
  refine hmap.trans ?_
  congr 1
  funext u
  exact N6.killedDriverLaw_eq (h.isDriver u) (h.isDriver [])

/-- The prefix drivers up to generation `m` have the product law. -/
theorem map_previous_eq_infinitePi {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsCellDriving c ξ ζ μ) (m : ℕ) :
    μ.map (N26.previous h m) =
      Measure.infinitePi (fun _ : {v : Ulam // v.length < m} =>
        μ.map (fun ω => drivingArray h ω [])) := by
  have : IsProbabilityMeasure μ := (h.isDriver []).isProbabilityMeasure
  have hD : Measurable (drivingArray h) := measurable_drivingArray h
  have hproj : Measurable fun (D : Ulam → KilledDriver) (s : {v : Ulam // v.length < m}) =>
      D s.1 := measurable_pi_iff.mpr fun s => measurable_pi_apply s.1
  calc
    μ.map (N26.previous h m) = (μ.map (drivingArray h)).map
        (fun (D : Ulam → KilledDriver) (s : {v : Ulam // v.length < m}) => D s.1) := by
      change Measure.map ((fun (D : Ulam → KilledDriver)
        (s : {v : Ulam // v.length < m}) => D s.1) ∘ drivingArray h) μ = _
      rw [Measure.map_map hproj hD]
    _ = (Measure.infinitePi (fun _ : Ulam =>
          μ.map (fun ω => drivingArray h ω []))).map
        (fun (D : Ulam → KilledDriver) (s : {v : Ulam // v.length < m}) => D s.1) := by
      rw [map_drivingArray_eq_infinitePi h]
    _ = _ := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Ulam => μ.map (fun ω => drivingArray h ω []))
      (f := Subtype.val) Subtype.val_injective

end GrowthFragmentationArea.N13

namespace GrowthFragmentationArea.N13

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 GrowthFragmentationMartingales.N20 GrowthFragmentationMartingales.N26

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The equivalence `ℕ × {u // |u| = m} ≃ {v // |v| = m + 1}` by prepending a letter. -/
noncomputable def consLevelEquiv (m : ℕ) :
    ℕ × {u : Ulam // u.length = m} ≃ {v : Ulam // v.length = m + 1} where
  toFun p := ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
  invFun v :=
    match h : v.1 with
    | [] => (0, ⟨[], by have := v.2; rw [h] at this; simp at this⟩)
    | j :: u => (j, ⟨u, by have := v.2; rw [h] at this; simpa using this⟩)
  left_inv := by
    rintro ⟨j, ⟨u, hu⟩⟩
    rfl
  right_inv := by
    rintro ⟨v, hv⟩
    cases v with
    | nil => simp at hv
    | cons j u => rfl

theorem tsum_genLevel_succ (m : ℕ) (F : Ulam → ℝ≥0∞) :
    (∑' v : {v : Ulam // v.length = m + 1}, F v.1) =
      ∑' j : ℕ, ∑' u : {u : Ulam // u.length = m}, F (j :: u.1) := by
  rw [← (consLevelEquiv m).tsum_eq (fun v : {v : Ulam // v.length = m + 1} => F v.1)]
  calc
    (∑' c : ℕ × {u : Ulam // u.length = m}, F ((consLevelEquiv m) c).1)
        = ∑' c : ℕ × {u : Ulam // u.length = m}, F (c.1 :: c.2.1) := by
          apply tsum_congr
          rintro ⟨j, u⟩
          rfl
    _ = ∑' j : ℕ, ∑' u : {u : Ulam // u.length = m}, F (j :: u.1) :=
        ENNReal.tsum_prod (f := fun j (u : {u : Ulam // u.length = m}) => F (j :: u.1))

theorem ae_unitBirthLimit_subtree_eq_genLimit {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hξ : IsCellDriving c ξ ζ μ) (α ωm : ℝ) (u : Ulam) :
    ∀ᵐ ω ∂μ, N26.unitBirthLimit α ωm
        (fun v => drivingArray hξ ω (v ++ u)) =
      genLimit α 1 (fun v => ξ ω (v ++ u)) (fun v => ζ ω (v ++ u)) ωm := by
  filter_upwards [N26.ae_generationBirthMass_eq_genSum (isCellDriving_subtree hξ u) α ωm] with ω hω
  have hDA : drivingArray (isCellDriving_subtree hξ u) ω =
      fun v => drivingArray hξ ω (v ++ u) := rfl
  unfold N26.unitBirthLimit genLimit genMartingale
  rw [← hDA]
  change liminf (fun n => generationBirthMass α 1 ωm
      (drivingArray (isCellDriving_subtree hξ u) ω) n) atTop = _
  have hfun : (fun n => generationBirthMass α 1 ωm
      (drivingArray (isCellDriving_subtree hξ u) ω) n) =
      fun n => genSum α 1 (fun v => ξ ω (v ++ u)) (fun v => ζ ω (v ++ u)) ωm n :=
    funext (hω 1)
  rw [hfun]
  rw [liminf_nat_add]

theorem ae_descendantMass_eq_birthWeight_unitLimit {c : Characteristics} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) (α : ℝ) (u : Ulam) :
    ∀ᵐ ω ∂μ, N26.descendantMass α 1 ωm (ξ ω) (ζ ω) u =
      N20.birthWeight ωm (N6.initialSize α 1 (ξ ω) (ζ ω) u) *
        N26.unitBirthLimit α ωm (fun v => drivingArray hξ ω (v ++ u)) := by
  have hsub := isCellDriving_subtree hξ u
  have hroot : c.IsRoot ωm := ⟨h.isLowerRoot.1.le, h.isLowerRoot.2.2.1⟩
  filter_upwards [N26.ae_generationBirthMass_tendsto hsub hroot (by rw [h.levy_Iio]; exact ENNReal.top_ne_zero) α,
    N26.ae_generationBirthMass_eq_genSum hsub α ωm] with ω hω he
  have hz : 0 ≤ N6.initialSize α 1 (ξ ω) (ζ ω) u := N26.initialSize_nonneg zero_le_one (ξ ω) (ζ ω) u
  have ht : Tendsto (fun n => genSum α (N6.initialSize α 1 (ξ ω) (ζ ω) u)
      (fun v => ξ ω (v ++ u)) (fun v => ζ ω (v ++ u)) ωm n) atTop
      (𝓝 (N20.birthWeight ωm (N6.initialSize α 1 (ξ ω) (ζ ω) u) *
        N26.unitBirthLimit α ωm (fun v => drivingArray hξ ω (v ++ u)))) :=
    (hω.2 _ hz).congr (fun n => he (N6.initialSize α 1 (ξ ω) (ζ ω) u) n)
  exact ht.liminf_eq

theorem ae_genLimit_eq_sum_genLevel (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    (α : ℝ) (m : ℕ) :
    ∀ᵐ ω ∂μ, genLimit α 1 (ξ ω) (ζ ω) ωm =
      ∑' u : {u : Ulam // u.length = m}, N26.descendantMass α 1 ωm (ξ ω) (ζ ω) u.1 := by
  have hroot : c.IsRoot ωm := ⟨h.isLowerRoot.1.le, h.isLowerRoot.2.2.1⟩
  filter_upwards [N26.ae_descendantMass_spec hξ hroot (by rw [h.levy_Iio]; exact ENNReal.top_ne_zero) zero_lt_one α] with ω hω
  have hlim : genLimit α 1 (ξ ω) (ζ ω) ωm =
      N26.descendantMass α 1 ωm (ξ ω) (ζ ω) [] := by
    unfold N26.descendantMass genLimit genMartingale
    have heq : (fun n => genSum α (N6.initialSize α 1 (ξ ω) (ζ ω) [])
        (fun v => ξ ω (v ++ [])) (fun v => ζ ω (v ++ [])) ωm n) =
        fun n => genSum α 1 (ξ ω) (ζ ω) ωm n := by
      funext n
      simp [N6.initialSize]
    rw [heq]
    exact liminf_nat_add (fun n => genSum α 1 (ξ ω) (ζ ω) ωm n) 1
  rw [hlim]
  induction m with
  | zero =>
    have hsingle : (∑' u : {u : Ulam // u.length = 0},
        N26.descendantMass α 1 ωm (ξ ω) (ζ ω) u.1) =
        N26.descendantMass α 1 ωm (ξ ω) (ζ ω) [] := by
      apply tsum_eq_single (⟨[], rfl⟩ : {u : Ulam // u.length = 0})
      intro u hu
      exact (hu (Subtype.ext (List.length_eq_zero_iff.mp u.2))).elim
    exact hsingle.symm
  | succ m ih =>
    rw [ih]
    simp_rw [fun (u : {u : Ulam // u.length = m}) =>
      (hω u.1).2.2]
    rw [ENNReal.tsum_comm]
    exact (tsum_genLevel_succ m (fun v => N26.descendantMass α 1 ωm (ξ ω) (ζ ω) v)).symm

theorem weightedSum_eq_tsum {ι : Type*} [Countable ι] (m : ℝ) {x z : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i) :
    weightedSum m x z = ∑' i, x i ^ m * z i := by
  unfold weightedSum
  rw [ENNReal.tsum_toReal_eq (fun i => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  congr 1
  funext i
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (hx i) m),
    ENNReal.toReal_ofReal (hz i)]

theorem sizeWeight_toReal (q z : ℝ) (hq : 0 < q) (hz : 0 ≤ z) :
    (N19.sizeWeight q z).toReal = z ^ q := by
  unfold N19.sizeWeight
  rcases hz.eq_or_lt with h | h
  · rw [← h]
    simp [Real.zero_rpow hq.ne']
  · simp only [h, ite_true]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg h.le q)

theorem ae_area_eq_weightedSum_genLevel (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    (α : ℝ) (m : ℕ) :
    ∀ᵐ ω ∂μ, area α 1 ωm (ξ ω) (ζ ω) =
      weightedSum ωm
        (fun u : {u : Ulam // u.length = m} => N6.initialSize α 1 (ξ ω) (ζ ω) u.1)
        (fun u : {u : Ulam // u.length = m} =>
          area α 1 ωm (fun v => ξ ω (v ++ u.1)) (fun v => ζ ω (v ++ u.1))) := by
  have hfin := h.ae_genLimit_lt_top hξ (α := α)
  have hsum := ae_genLimit_eq_sum_genLevel h hξ α m
  have hdesc : ∀ᵐ ω ∂μ, ∀ u : {u : Ulam // u.length = m},
      N26.descendantMass α 1 ωm (ξ ω) (ζ ω) u.1 =
        N20.birthWeight ωm (N6.initialSize α 1 (ξ ω) (ζ ω) u.1) *
          N26.unitBirthLimit α ωm (fun v => drivingArray hξ ω (v ++ u.1)) :=
    ae_all_iff.mpr fun u => ae_descendantMass_eq_birthWeight_unitLimit h hξ α u.1
  have hlim : ∀ᵐ ω ∂μ, ∀ u : {u : Ulam // u.length = m},
      N26.unitBirthLimit α ωm (fun v => drivingArray hξ ω (v ++ u.1)) =
        genLimit α 1 (fun v => ξ ω (v ++ u.1)) (fun v => ζ ω (v ++ u.1)) ωm :=
    ae_all_iff.mpr fun u => ae_unitBirthLimit_subtree_eq_genLimit hξ α ωm u.1
  have hlimtop : ∀ᵐ ω ∂μ, ∀ u : {u : Ulam // u.length = m},
      genLimit α 1 (fun v => ξ ω (v ++ u.1)) (fun v => ζ ω (v ++ u.1)) ωm < ⊤ :=
    ae_all_iff.mpr fun u => h.ae_genLimit_lt_top (isCellDriving_subtree hξ u.1) (α := α)
  filter_upwards [hfin, hsum, hdesc, hlim, hlimtop] with ω hfinω hsumω hdescω hlimω hlimtopω
  have hne_top : ∀ u : {u : Ulam // u.length = m},
      N26.descendantMass α 1 ωm (ξ ω) (ζ ω) u.1 ≠ ⊤ := by
    intro u
    rw [hdescω u, hlimω u]
    exact ENNReal.mul_ne_top (by
      unfold N20.birthWeight
      split_ifs <;> simp) (hlimtopω u).ne
  have hget : ∀ u : {u : Ulam // u.length = m},
      (N26.descendantMass α 1 ωm (ξ ω) (ζ ω) u.1).toReal =
        (N6.initialSize α 1 (ξ ω) (ζ ω) u.1) ^ ωm *
          area α 1 ωm (fun v => ξ ω (v ++ u.1)) (fun v => ζ ω (v ++ u.1)) := by
    intro u
    rw [hdescω u, hlimω u, ENNReal.toReal_mul]
    have hbw : (N20.birthWeight ωm (N6.initialSize α 1 (ξ ω) (ζ ω) u.1)) =
        N19.sizeWeight ωm (N6.initialSize α 1 (ξ ω) (ζ ω) u.1) := rfl
    rw [hbw, sizeWeight_toReal _ _ h.pos (N26.initialSize_nonneg zero_le_one (ξ ω) (ζ ω) u.1)]
    rfl
  have htsum : area α 1 ωm (ξ ω) (ζ ω) =
      ∑' u : {u : Ulam // u.length = m},
        (N6.initialSize α 1 (ξ ω) (ζ ω) u.1) ^ ωm *
          area α 1 ωm (fun v => ξ ω (v ++ u.1)) (fun v => ζ ω (v ++ u.1)) := by
    unfold area
    rw [hsumω, ENNReal.tsum_toReal_eq hne_top]
    exact tsum_congr hget
  rw [htsum]
  symm
  exact weightedSum_eq_tsum ωm (fun u => N26.initialSize_nonneg zero_le_one (ξ ω) (ζ ω) u.1)
    (fun u => ENNReal.toReal_nonneg)

end GrowthFragmentationArea.N13

namespace GrowthFragmentationArea.N13

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 GrowthFragmentationMartingales.N20 GrowthFragmentationMartingales.N26

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The unit areas of the subtrees rooted at generation `m`. -/
noncomputable def subtreeArea (α ωm : ℝ) (_hξ : IsCellDriving c ξ ζ μ) (m : ℕ) (ω : Ω) :
    {u : Ulam // u.length = m} → ℝ :=
  fun u => area α 1 ωm (fun v => ξ ω (v ++ u.1)) (fun v => ζ ω (v ++ u.1))

theorem map_infinitePi_blockArea (hξ : IsCellDriving c ξ ζ μ) (α ωm : ℝ) :
    (Measure.infinitePi (fun _ : Ulam =>
        μ.map (fun ω => drivingArray hξ ω []))).map (blockArea α ωm) =
      areaLaw α ωm μ ξ ζ := by
  have : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  calc
    (Measure.infinitePi (fun _ : Ulam => μ.map (fun ω => drivingArray hξ ω []))).map
        (blockArea α ωm)
        = (μ.map (drivingArray hξ)).map (blockArea α ωm) := by
          rw [map_drivingArray_eq_infinitePi hξ]
    _ = μ.map (fun ω => blockArea α ωm (drivingArray hξ ω)) := by
          simpa [Function.comp_def] using
            (Measure.map_map (measurable_blockArea α ωm) (measurable_drivingArray hξ))
    _ = μ.map (fun ω => area α 1 ωm (ξ ω) (ζ ω)) := by
          congr 1
    _ = areaLaw α ωm μ ξ ζ := rfl

theorem map_previous_subtreeAreas (_h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) (m : ℕ) :
    μ.map (fun ω => (N26.previous hξ m ω, subtreeArea α ωm hξ m ω)) =
      (μ.map (N26.previous hξ m)).prod
        (Measure.infinitePi (fun _ : {u : Ulam // u.length = m} => areaLaw α ωm μ ξ ζ)) := by
  have : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let S := {v : Ulam // v.length < m}
  let I := {u : Ulam // u.length = m}
  let ν := μ.map (fun ω => drivingArray hξ ω [])
  let T1 : (Ulam → KilledDriver) → (S → KilledDriver) × (I → Ulam → KilledDriver) :=
    fun D => (fun s : S => D s.1, fun (u : I) (w : Ulam) => D (w ++ u.1))
  let g : (I → Ulam → KilledDriver) → (I → ℝ) := fun Z u => blockArea α ωm (Z u)
  let T2 : (S → KilledDriver) × (I → Ulam → KilledDriver) → (S → KilledDriver) × (I → ℝ) :=
    fun p => (p.1, g p.2)
  let T : (Ulam → KilledDriver) → (S → KilledDriver) × (I → ℝ) := T2 ∘ T1
  have hD : Measurable (drivingArray hξ) := measurable_drivingArray hξ
  have hT1 : Measurable T1 :=
    (measurable_pi_iff.mpr fun s : S => measurable_pi_apply s.1).prodMk
      (measurable_pi_iff.mpr fun u : I => measurable_pi_iff.mpr fun w : Ulam =>
        measurable_pi_apply (w ++ u.1))
  have hg : Measurable g := measurable_pi_iff.mpr fun u : I =>
    (measurable_blockArea α ωm).comp (measurable_pi_apply u)
  have hT2 : Measurable T2 := measurable_fst.prodMk (hg.comp measurable_snd)
  have hT : Measurable T := hT2.comp hT1
  have hcomp : (fun ω => (N26.previous hξ m ω, subtreeArea α ωm hξ m ω)) =
      T ∘ drivingArray hξ := by
    funext ω
    apply Prod.ext
    · rfl
    · funext u
      rfl
  have hbase : μ.map (drivingArray hξ) =
      Measure.infinitePi (fun _ : Ulam => ν) := map_drivingArray_eq_infinitePi hξ
  have hT1law : (Measure.infinitePi (fun _ : Ulam => ν)).map T1 =
      (Measure.infinitePi (fun _ : S => ν)).prod
        (Measure.infinitePi (fun _ : I => Measure.infinitePi (fun _ : Ulam => ν))) := by
    simpa [T1, S, I, ν] using (map_infinitePi_genIndex ν m)
  have hglaw : (Measure.infinitePi (fun _ : I => Measure.infinitePi (fun _ : Ulam => ν))).map g =
      Measure.infinitePi (fun _ : I => areaLaw α ωm μ ξ ζ) := by
    rw [Measure.infinitePi_map_pi (μ := fun _ : I => Measure.infinitePi (fun _ : Ulam => ν)) (f := fun _ : I => blockArea α ωm) (fun _ => measurable_blockArea α ωm)]
    congr 1
    funext u
    exact map_infinitePi_blockArea hξ α ωm
  have hT2law : ((Measure.infinitePi (fun _ : S => ν)).prod
        (Measure.infinitePi (fun _ : I => Measure.infinitePi (fun _ : Ulam => ν)))).map T2 =
      (Measure.infinitePi (fun _ : S => ν)).prod
        (Measure.infinitePi (fun _ : I => areaLaw α ωm μ ξ ζ)) := by
    rw [show T2 = Prod.map id g from rfl]
    rw [← Measure.map_prod_map (Measure.infinitePi (fun _ : S => ν))
      (Measure.infinitePi (fun _ : I => Measure.infinitePi (fun _ : Ulam => ν)))
      measurable_id hg, Measure.map_id, hglaw]
  calc
    μ.map (fun ω => (N26.previous hξ m ω, subtreeArea α ωm hξ m ω))
        = (μ.map (drivingArray hξ)).map T := by
          rw [hcomp, Measure.map_map hT hD]
    _ = (Measure.infinitePi (fun _ : Ulam => ν)).map T := by rw [hbase]
    _ = ((Measure.infinitePi (fun _ : Ulam => ν)).map T1).map T2 := by
          rw [show T = T2 ∘ T1 from rfl, Measure.map_map hT2 hT1]
    _ = ((Measure.infinitePi (fun _ : S => ν)).prod
          (Measure.infinitePi (fun _ : I => Measure.infinitePi (fun _ : Ulam => ν)))).map T2 := by
          rw [hT1law]
    _ = (Measure.infinitePi (fun _ : S => ν)).prod
          (Measure.infinitePi (fun _ : I => areaLaw α ωm μ ξ ζ)) := hT2law
    _ = (μ.map (N26.previous hξ m)).prod
          (Measure.infinitePi (fun _ : I => areaLaw α ωm μ ξ ζ)) := by
          rw [map_previous_eq_infinitePi hξ m]

end GrowthFragmentationArea.N13
