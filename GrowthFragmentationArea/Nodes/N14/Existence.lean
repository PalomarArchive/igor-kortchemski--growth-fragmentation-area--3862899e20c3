/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N14.Construction

/-!
# Node N14: existence of the area-conditioned laws

We enumerate the Ulam tree by `ℕ`, construct compatible finite-dimensional laws from the tilted
measures `tiltedCellMeasure`, apply the Kolmogorov extension theorem, and identify the values on
the generation σ-algebras `sysGen n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology Preorder
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N14

open GrowthFragmentationMartingales
open GrowthFragmentationArea.N13
open N6 N20 N26

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- A fixed enumeration of the Ulam tree by `ℕ`. -/
noncomputable def eUlam : ℕ ≃ Ulam := Equiv.listNatEquivNat.symm

@[simp] lemma eUlam_symm_apply (u : Ulam) : eUlam (eUlam.symm u) = u := eUlam.apply_symm_apply u
@[simp] lemma eUlam_apply_symm (i : ℕ) : eUlam.symm (eUlam i) = i := eUlam.symm_apply_apply i

/-- The largest generation appearing among the first `m + 1` coordinates. -/
noncomputable def genBound (m : ℕ) : ℕ := (Finset.Iic m).sup (fun i : ℕ => (eUlam i).length)

lemma le_genBound {m i : ℕ} (hi : i ≤ m) : (eUlam i).length ≤ genBound m := by
  unfold genBound
  exact Finset.le_sup (f := fun j : ℕ => (eUlam j).length) (Finset.mem_Iic.mpr hi)

lemma genBound_mono : Monotone genBound := by
  intro a b hab
  unfold genBound
  refine Finset.sup_le fun i hi => ?_
  exact Finset.le_sup (f := fun j : ℕ => (eUlam j).length)
    (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans hab))

/-- The finite-dimensional law of the first `m + 1` coordinates under the tilted measure. -/
noncomputable def finiteCellMeasure (r : ℝ) (m : ℕ) :
    Measure (Π _ : Finset.Iic m, CPath) :=
  (tiltedCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r (genBound m)).map
    (fun 𝒳 : CellSys => fun i : Finset.Iic m => 𝒳 (eUlam i.1))

private lemma measurable_proj_m (m : ℕ) :
    Measurable (fun 𝒳 : CellSys => fun i : Finset.Iic m => 𝒳 (eUlam i.1)) := by
  exact Measurable.of_eval fun i => measurable_pi_apply (eUlam i.1)

private lemma measurable_proj_m_sysGen (m : ℕ) :
    Measurable[sysGen (genBound m), inferInstance]
      (fun 𝒳 : CellSys => fun i : Finset.Iic m => 𝒳 (eUlam i.1)) := by
  refine @Measurable.of_eval CellSys (Finset.Iic m) (fun _ => CPath)
    (sysGen (genBound m)) _ (fun 𝒳 i => 𝒳 (eUlam i.1)) ?_
  intro i
  apply Measurable.of_comap_le
  unfold sysGen
  exact le_iSup₂_of_le (eUlam i.1) (le_genBound (m := m) (i := i.1) (Finset.mem_Iic.mp i.2)) le_rfl

lemma isProbabilityMeasure_finiteCellMeasure (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (r : ℝ) (hr : 0 < r) (m : ℕ) :
    IsProbabilityMeasure (finiteCellMeasure (α := α) (ωm := ωm) (μ := μ)
      (ξ := ξ) (ζ := ζ) r m) := by
  have hprob := isProbabilityMeasure_tiltedCellMeasure (α := α) h41 h hξ r hr (genBound m)
  refine ⟨?_⟩
  unfold finiteCellMeasure
  rw [Measure.map_apply (measurable_proj_m m) MeasurableSet.univ, preimage_univ]
  exact hprob.measure_univ

lemma finiteCellMeasure_compat (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (r : ℝ) (hr : 0 < r) :
    ∀ a b (hab : a ≤ b),
      (finiteCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r b).map
          (frestrictLe₂ (π := fun _ : ℕ => CPath) hab) =
        finiteCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r a := by
  intro a b hab
  let proj_a : CellSys → (Π _ : Finset.Iic a, CPath) :=
    fun 𝒳 i => 𝒳 (eUlam i.1)
  have hcomp : (frestrictLe₂ (π := fun _ : ℕ => CPath) hab) ∘
      (fun 𝒳 : CellSys => fun i : Finset.Iic b => 𝒳 (eUlam i.1)) = proj_a := by
    funext 𝒳 i
    simp [proj_a]
  unfold finiteCellMeasure
  rw [Measure.map_map (measurable_frestrictLe₂ (X := fun _ : ℕ => CPath) hab)
    (measurable_proj_m b), hcomp]
  ext S hS
  rw [Measure.map_apply (measurable_proj_m a) hS, Measure.map_apply (measurable_proj_m a) hS]
  have hB : MeasurableSet[sysGen (genBound a)] (proj_a ⁻¹' S) :=
    measurable_proj_m_sysGen a hS
  exact tiltedCellMeasure_congr_of_le (α := α) h41 h hξ r hr (genBound_mono hab) hB

/-- The measurable equivalence reindexing `ℕ → CPath` to `CellSys`. -/
noncomputable def natUlamEquiv : (ℕ → CPath) ≃ᵐ CellSys :=
  MeasurableEquiv.piCongrLeft (fun _ : Ulam => CPath) eUlam

/-- The projection onto the coordinates of generation at most `n`. -/
noncomputable def projU (n : ℕ) : CellSys → ({u : Ulam // u.length ≤ n} → CPath) :=
  fun 𝒳 u => 𝒳 u.1

private lemma measurable_projU (n : ℕ) : Measurable (projU n) :=
  measurable_pi_iff.mpr fun u => measurable_pi_apply u.1

private lemma measurable_projU_sysGen (n : ℕ) :
    Measurable[sysGen n, inferInstance] (projU n) := by
  rw [sysGen_eq_comap_proj n]
  exact Measurable.of_comap_le le_rfl

/-- The marginal of `P ∘ natUlamEquiv` on the first `n` generations. -/
noncomputable def QP (P : Measure (ℕ → CPath)) (n : ℕ) :
    Measure ({u : Ulam // u.length ≤ n} → CPath) :=
  P.map (fun x : ℕ → CPath => fun u : {u : Ulam // u.length ≤ n} => x (eUlam.symm u.1))

/-- The marginal of the tilted measure at generation `n` on the first `n` generations. -/
noncomputable def QT (r : ℝ) (n : ℕ) :
    Measure ({u : Ulam // u.length ≤ n} → CPath) :=
  (tiltedCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n).map (projU n)

private lemma measurable_proj_finset {n : ℕ} (I : Finset {u : Ulam // u.length ≤ n}) :
    Measurable (fun 𝒳 : CellSys => fun u : I => 𝒳 u.1.1) :=
  Measurable.of_eval fun u => measurable_pi_apply u.1.1

private lemma measurable_proj_finset_sysGen {n k : ℕ}
    (I : Finset {u : Ulam // u.length ≤ n}) (hk : ∀ u ∈ I, u.1.length ≤ k) :
    Measurable[sysGen k, inferInstance] (fun 𝒳 : CellSys => fun u : I => 𝒳 u.1.1) := by
  refine @Measurable.of_eval CellSys I (fun _ => CPath) (sysGen k) _
    (fun 𝒳 u => 𝒳 u.1.1) ?_
  intro u
  apply Measurable.of_comap_le
  unfold sysGen
  exact le_iSup₂_of_le u.1.1 (hk u.1 u.2) le_rfl

/-- The finite-dimensional marginals of `QP P n` and `QT r n` agree on every finite set of
coordinates. -/
private lemma marginal_eq (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (r : ℝ) (hr : 0 < r)
    (P : Measure (ℕ → CPath))
    (hP : ∀ m, P.map (frestrictLe (π := fun _ : ℕ => CPath) m) =
      finiteCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r m)
    (n : ℕ) (I : Finset {u : Ulam // u.length ≤ n}) :
    (QP P n).map (I.restrict (π := fun _ : {u : Ulam // u.length ≤ n} => CPath)) =
      (QT (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n).map (I.restrict (π := fun _ : {u : Ulam // u.length ≤ n} => CPath)) := by
  let U := {u : Ulam // u.length ≤ n}
  let F : Finset ℕ := I.image (fun u : U => eUlam.symm u.1)
  let m : ℕ := F.sup id
  have hle_m : ∀ u : U, u ∈ I → eUlam.symm u.1 ≤ m := by
    intro u hu
    exact Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  let projNat : (ℕ → CPath) → (U → CPath) :=
    fun x u => x (eUlam.symm u.1)
  let Φ : (Π _ : Finset.Iic m, CPath) → (I → CPath) :=
    fun y u => y ⟨eUlam.symm u.1.1, Finset.mem_Iic.mpr (hle_m u.1 u.2)⟩
  have hprojNat : Measurable projNat :=
    Measurable.of_eval fun u => measurable_pi_apply _
  have hI : Measurable (I.restrict (π := fun _ : U => CPath)) :=
    Finset.measurable_restrict (X := fun _ : U => CPath) I
  have hΦ : Measurable Φ :=
    Measurable.of_eval fun u => measurable_pi_apply _
  have hcomp1 : (I.restrict (π := fun _ : U => CPath)) ∘ projNat =
      Φ ∘ frestrictLe (π := fun _ : ℕ => CPath) m := by
    funext x u
    simp [projNat, Φ, frestrictLe, Finset.restrict]
  have hQP : (QP P n).map (I.restrict (π := fun _ : U => CPath)) =
      (finiteCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r m).map Φ := by
    unfold QP
    rw [Measure.map_map hI hprojNat, hcomp1,
      ← Measure.map_map hΦ (measurable_frestrictLe (X := fun _ : ℕ => CPath) m), hP m]
  have hQT : (QT (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n).map (I.restrict (π := fun _ : U => CPath)) =
      (tiltedCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n).map
        (fun 𝒳 : CellSys => fun u : I => 𝒳 u.1.1) := by
    unfold QT
    rw [Measure.map_map hI (measurable_projU n)]
    rfl
  have hΦproj : Φ ∘ (fun 𝒳 : CellSys => fun i : Finset.Iic m => 𝒳 (eUlam i.1)) =
      fun 𝒳 : CellSys => fun u : I => 𝒳 u.1.1 := by
    funext 𝒳 u
    simp [Φ]
  let k : ℕ := I.sup (fun u : U => u.1.length)
  have hk_mem : ∀ u ∈ I, u.1.length ≤ k := fun u hu =>
    Finset.le_sup (f := fun u : U => u.1.length) hu
  have hk_n : k ≤ n := by
    unfold k
    exact Finset.sup_le fun u _ => u.2
  have hk_gen : k ≤ genBound m := by
    unfold k
    refine Finset.sup_le fun u hu => ?_
    have hlen : (eUlam (eUlam.symm u.1)).length = u.1.length := by rw [eUlam_symm_apply]
    rw [← hlen]
    exact le_genBound (hle_m u hu)
  have hmap_eq : (tiltedCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ)
        r (genBound m)).map (fun 𝒳 : CellSys => fun u : I => 𝒳 u.1.1) =
      (tiltedCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n).map
        (fun 𝒳 : CellSys => fun u : I => 𝒳 u.1.1) := by
    ext S hS
    rw [Measure.map_apply (measurable_proj_finset I) hS,
      Measure.map_apply (measurable_proj_finset I) hS]
    have hB : MeasurableSet[sysGen k]
        ((fun 𝒳 : CellSys => fun u : I => 𝒳 u.1.1) ⁻¹' S) :=
      measurable_proj_finset_sysGen I hk_mem hS
    exact (tiltedCellMeasure_congr_of_le (α := α) h41 h hξ r hr hk_gen hB).trans
      (tiltedCellMeasure_congr_of_le (α := α) h41 h hξ r hr hk_n hB).symm
  calc
    (QP P n).map (I.restrict (π := fun _ : U => CPath))
        = (finiteCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r m).map Φ := hQP
    _ = (tiltedCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r (genBound m)).map
          (fun 𝒳 : CellSys => fun u : I => 𝒳 u.1.1) := by
          unfold finiteCellMeasure
          rw [Measure.map_map hΦ (measurable_proj_m m), hΦproj]
    _ = (tiltedCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n).map
          (fun 𝒳 : CellSys => fun u : I => 𝒳 u.1.1) := hmap_eq
    _ = (QT (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n).map (I.restrict (π := fun _ : U => CPath)) := hQT.symm

/-- The whole marginals on the first `n` generations agree. -/
private lemma QP_eq_QT (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (r : ℝ) (hr : 0 < r)
    (P : Measure (ℕ → CPath))
    (hP : ∀ m, P.map (frestrictLe (π := fun _ : ℕ => CPath) m) =
      finiteCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r m)
    (n : ℕ) : QP P n = QT (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n := by
  have hQTprob : IsProbabilityMeasure (QT (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n) := by
    refine ⟨?_⟩
    unfold QT
    rw [Measure.map_apply (measurable_projU n) MeasurableSet.univ, preimage_univ]
    exact (isProbabilityMeasure_tiltedCellMeasure (α := α) h41 h hξ r hr n).measure_univ
  let P_I : ∀ I : Finset {u : Ulam // u.length ≤ n}, Measure (Π u : I, CPath) :=
    fun I => (QT (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n).map
      (I.restrict (π := fun _ : {u : Ulam // u.length ≤ n} => CPath))
  have hPlim : IsProjectiveLimit (QP P n) P_I := fun I =>
    marginal_eq (α := α) h41 h hξ r hr P hP n I
  have hTlim : IsProjectiveLimit (QT (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n) P_I :=
    fun _ => rfl
  exact IsProjectiveLimit.unique hPlim hTlim

/-- Existence of a probability kernel `K` satisfying `IsAreaConditioning`. -/
theorem exists_isAreaConditioning (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) :
    ∃ K : ℝ → Measure CellSys, IsAreaConditioning α ωm μ ξ ζ K := by
  classical
  have hex (r : ℝ) (hr : 0 < r) :
      ∃ P : Measure (ℕ → CPath), IsProbabilityMeasure P ∧
        ∀ m, P.map (frestrictLe (π := fun _ : ℕ => CPath) m) =
          finiteCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r m := by
    have : ∀ m, IsProbabilityMeasure (finiteCellMeasure (α := α) (ωm := ωm) (μ := μ)
        (ξ := ξ) (ζ := ζ) r m) := fun m =>
      isProbabilityMeasure_finiteCellMeasure (α := α) h41 h hξ r hr m
    exact exists_projective_limit (X := CPath)
      (μ := fun m => finiteCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r m)
      (finiteCellMeasure_compat (α := α) h41 h hξ r hr)
  let P : (r : ℝ) → 0 < r → Measure (ℕ → CPath) := fun r hr => Classical.choose (hex r hr)
  have hP_prob (r : ℝ) (hr : 0 < r) : IsProbabilityMeasure (P r hr) :=
    (Classical.choose_spec (hex r hr)).1
  have hP_map (r : ℝ) (hr : 0 < r) :
      ∀ m, (P r hr).map (frestrictLe (π := fun _ : ℕ => CPath) m) =
        finiteCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r m :=
    (Classical.choose_spec (hex r hr)).2
  let K : ℝ → Measure CellSys := fun r =>
    if hr : 0 < r then (P r hr).map natUlamEquiv else 0
  refine ⟨K, ?_⟩
  intro r hr
  have hKprob : IsProbabilityMeasure (K r) := by
    refine ⟨?_⟩
    unfold K
    rw [dite_eq_left hr, Measure.map_apply natUlamEquiv.measurable MeasurableSet.univ,
      preimage_univ]
    exact (hP_prob r hr).measure_univ
  refine ⟨hKprob, ?_⟩
  intro n B hB
  have hK : K r B = tiltedCellMeasure (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) r n B := by
    unfold K
    rw [dite_eq_left hr]
    rw [sysGen_eq_comap_proj n] at hB
    obtain ⟨S, hS, rfl⟩ := (MeasurableSpace.measurableSet_comap).mp hB
    have hmeas_proj : Measurable (fun 𝒳 : CellSys =>
        fun u : {u : Ulam // u.length ≤ n} => 𝒳 u.1) := measurable_projU n
    rw [Measure.map_apply natUlamEquiv.measurable (hmeas_proj hS)]
    have hpre_fun : (fun x : ℕ → CPath =>
          fun u : {u : Ulam // u.length ≤ n} => (natUlamEquiv x) u.1) =
        (fun x : ℕ → CPath => fun u : {u : Ulam // u.length ≤ n} => x (eUlam.symm u.1)) := by
      funext x u
      have h := MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Ulam => CPath) eUlam x (eUlam.symm u.1)
      simpa [natUlamEquiv] using h
    have hpre : natUlamEquiv ⁻¹' ((fun 𝒳 : CellSys =>
          fun u : {u : Ulam // u.length ≤ n} => 𝒳 u.1) ⁻¹' S) =
        (fun x : ℕ → CPath => fun u : {u : Ulam // u.length ≤ n} => x (eUlam.symm u.1)) ⁻¹' S := by
      rw [← hpre_fun]
      rfl
    rw [hpre]
    have hmeas_nat : Measurable (fun x : ℕ → CPath =>
        fun u : {u : Ulam // u.length ≤ n} => x (eUlam.symm u.1)) :=
      Measurable.of_eval fun u => measurable_pi_apply _
    have hqp : (P r hr) ((fun x : ℕ → CPath =>
          fun u : {u : Ulam // u.length ≤ n} => x (eUlam.symm u.1)) ⁻¹' S) =
        QP (P r hr) n S := by
      unfold QP
      exact (Measure.map_apply hmeas_nat hS).symm
    rw [hqp, QP_eq_QT (α := α) h41 h hξ r hr (P r hr) (hP_map r hr) n]
    unfold QT
    exact Measure.map_apply hmeas_proj hS
  rw [hK]
  exact tiltedCellMeasure_apply_sysGen (α := α) hξ r n hB

end GrowthFragmentationArea.N14
