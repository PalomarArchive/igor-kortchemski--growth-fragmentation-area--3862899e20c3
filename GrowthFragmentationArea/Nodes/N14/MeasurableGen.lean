/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N14.Basic

/-!
# Node N14: a measurable version of `cellSys` adapted to each generation

For each generation `n`, we replace the coordinates beyond `n` by `0` and keep the first
generations unchanged. The resulting map is measurable from `genFiltration n` to `sysGen n`
and has the same preimages of `sysGen n`-measurable sets as `cellSys`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N14

open GrowthFragmentationMartingales
open PlanarMapsGrowthFragmentations (CadlagPath)

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The σ-algebra `sysGen n` is the pullback of the product σ-algebra on the coordinates of
generation at most `n`. -/
theorem sysGen_eq_comap_proj (n : ℕ) :
    sysGen n = MeasurableSpace.comap
      (fun 𝒳 : CellSys => fun u : {u : Ulam // u.length ≤ n} => 𝒳 u.1) inferInstance := by
  unfold sysGen
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [iSup_subtype']
  refine iSup_congr fun u : {u : Ulam // u.length ≤ n} => ?_
  rw [MeasurableSpace.comap_comp]
  rfl

/-- A right-continuous function on `ℝ≥0` is determined by its values on `ℚ≥0`. -/
private theorem eq_of_rightContinuous_evalRat {f g : Path}
    (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    (h : CadlagPath.evalRat f = CadlagPath.evalRat g) : f = g := by
  funext t
  let R : Set ℝ≥0 := range fun q : ℚ => Real.toNNReal q
  have hne : (𝓝[>] t ⊓ 𝓟 R).NeBot := by
    refine inf_principal_neBot_iff.mpr fun U hU => ?_
    obtain ⟨v, htv, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
    obtain ⟨q, _, hq, hq'⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp htv
    exact ⟨_, hv ⟨hq, hq'⟩, q, rfl⟩
  have hf' := (hf t).tendsto.mono_left (inf_le_left (b := 𝓟 R))
  have hg' := (hg t).tendsto.mono_left (inf_le_left (b := 𝓟 R))
  refine tendsto_nhds_unique hf' (hg'.congr' ?_)
  filter_upwards [mem_inf_of_right (mem_principal_self R)] with s hs
  obtain ⟨q, rfl⟩ := hs
  exact (congrFun h q).symm

/-- For `|u| ≤ n`, the event that the cell path `𝒳_u` is càdlàg is `genFiltration n`-measurable. -/
private theorem measurableSet_isCadlag_cell (hξ : IsCellDriving c ξ ζ μ) (n : ℕ)
    {u : Ulam} (hu : u.length ≤ n) :
    MeasurableSet[genFiltration α 1 ξ ζ n] {ω | IsCadlag (cell α 1 (ξ ω) (ζ ω) u)} := by
  let X (w : Ω) := cell α 1 (ξ w) (ζ w) u
  let S : Set (ℚ → ℝ) := range fun f : CadlagPath ℝ => CadlagPath.evalRat f
  have hmeas : Measurable[genFiltration α 1 ξ ζ n] fun w => CadlagPath.evalRat (X w) :=
    @Measurable.of_eval Ω ℚ (fun _ => ℝ) (genFiltration α 1 ξ ζ n) _
      (fun w => CadlagPath.evalRat (X w))
      (fun q => @N21.measurable_cell_eval_generation Ω _ α 1 ξ ζ n u hu (Real.toNNReal q))
  have hpre : MeasurableSet[genFiltration α 1 ξ ζ n]
      ((fun w => CadlagPath.evalRat (X w)) ⁻¹' S) :=
    hmeas CadlagPath.measurableEmbedding_evalRat.measurableSet_range
  have hset : ((fun w => CadlagPath.evalRat (X w)) ⁻¹' S) =
      {ω | IsCadlag (X ω)} := by
    ext w
    constructor
    · rintro ⟨f, hf⟩
      have hXf : X w = f := eq_of_rightContinuous_evalRat
        (fun t => N28.isRightContinuous_cell_all (fun v => (hξ.isDriver v).cadlag w) u t)
        f.isCadlag.isRightContinuous hf.symm
      change IsCadlag (X w)
      rw [hXf]
      exact f.isCadlag
    · intro hw
      exact ⟨⟨X w, hw⟩, rfl⟩
  rwa [hset] at hpre

/-- Evaluations of `toCPath` of a cell path are `genFiltration n`-measurable. -/
private theorem measurable_eval_toCPath_cell (hξ : IsCellDriving c ξ ζ μ) (n : ℕ)
    {u : Ulam} (hu : u.length ≤ n) (t : ℝ≥0) :
    Measurable[genFiltration α 1 ξ ζ n]
      (fun ω => (toCPath (cell α 1 (ξ ω) (ζ ω) u)).1 t) := by
  classical
  have hS := measurableSet_isCadlag_cell (α := α) hξ n hu
  have h1 : Measurable[genFiltration α 1 ξ ζ n]
      (fun ω => cell α 1 (ξ ω) (ζ ω) u t) :=
    @N21.measurable_cell_eval_generation Ω _ α 1 ξ ζ n u hu t
  have hm : Measurable[genFiltration α 1 ξ ζ n]
      (fun ω => if IsCadlag (cell α 1 (ξ ω) (ζ ω) u) then
        cell α 1 (ξ ω) (ζ ω) u t else 0) :=
    Measurable.ite hS h1 measurable_const
  convert hm using 1
  funext ω
  by_cases hω : IsCadlag (cell α 1 (ξ ω) (ζ ω) u) <;> simp [toCPath, hω]

/-- The map `ω ↦ 𝒳_u` into `CPath` is `genFiltration n`-measurable for `|u| ≤ n`. -/
private theorem measurable_toCPath_cell (hξ : IsCellDriving c ξ ζ μ) (n : ℕ)
    {u : Ulam} (hu : u.length ≤ n) :
    Measurable[genFiltration α 1 ξ ζ n]
      (fun ω => toCPath (cell α 1 (ξ ω) (ζ ω) u)) := by
  have hval : Measurable[genFiltration α 1 ξ ζ n]
      (fun ω => (toCPath (cell α 1 (ξ ω) (ζ ω) u)).1) :=
    @Measurable.of_eval Ω ℝ≥0 (fun _ => ℝ) (genFiltration α 1 ξ ζ n) _
      (fun ω => (toCPath (cell α 1 (ξ ω) (ζ ω) u)).1)
      (fun t => measurable_eval_toCPath_cell (α := α) hξ n hu t)
  exact hval.subtype_mk (h := fun ω => (toCPath (cell α 1 (ξ ω) (ζ ω) u)).2)

/-- The measurable version of `cellSys` that leaves the first `n` generations unchanged and
sets the later generations to `0`. -/
noncomputable def cellSysMod (α : ℝ) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (n : ℕ) : Ω → CellSys :=
  fun ω u =>
    if u.length ≤ n then cellSys α 1 (ξ ω) (ζ ω) u else ⟨fun _ => 0, IsCadlag.const⟩

omit [MeasurableSpace Ω] in
/-- On coordinates of generation at most `n`, `cellSysMod` agrees with `cellSys`. -/
theorem cellSysMod_apply_of_le (n : ℕ) (ω : Ω) {u : Ulam} (hu : u.length ≤ n) :
    cellSysMod α ξ ζ n ω u = cellSys α 1 (ξ ω) (ζ ω) u := by
  simp [cellSysMod, hu]


/-- `cellSysMod n` is measurable for the ambient product σ-algebra on `CellSys`. -/
theorem measurable_cellSysMod_ambient (hξ : IsCellDriving c ξ ζ μ) (n : ℕ) :
    Measurable[genFiltration α 1 ξ ζ n] (cellSysMod α ξ ζ n) := by
  refine @Measurable.of_eval Ω Ulam (fun _ => CPath) (genFiltration α 1 ξ ζ n) _
    (cellSysMod α ξ ζ n) ?_
  intro u
  by_cases hu : u.length ≤ n
  · have heq : (fun ω => cellSysMod α ξ ζ n ω u) =
        fun ω => toCPath (cell α 1 (ξ ω) (ζ ω) u) := by
      funext ω
      simp [cellSysMod, cellSys, hu]
    rw [heq]
    exact measurable_toCPath_cell (α := α) hξ n hu
  · have heq : (fun ω => cellSysMod α ξ ζ n ω u) =
        fun _ => (⟨fun _ => 0, IsCadlag.const⟩ : CPath) := by
      funext ω
      simp only [cellSysMod, hu, ↓reduceIte]
      rfl
    rw [heq]
    exact measurable_const

/-- `cellSysMod n` is measurable from `genFiltration n` to `sysGen n`. -/
theorem measurable_cellSysMod (hξ : IsCellDriving c ξ ζ μ) (n : ℕ) :
    Measurable[genFiltration α 1 ξ ζ n, sysGen n] (cellSysMod α ξ ζ n) := by
  rw [sysGen_eq_comap_proj]
  rw [measurable_iff_comap_le, MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  refine @Measurable.of_eval Ω {u : Ulam // u.length ≤ n} (fun _ => CPath)
    (genFiltration α 1 ξ ζ n) _
    (fun ω => fun u : {u : Ulam // u.length ≤ n} => cellSysMod α ξ ζ n ω u.1) ?_
  intro u
  have heq : (fun ω => cellSysMod α ξ ζ n ω u.1) =
      fun ω => toCPath (cell α 1 (ξ ω) (ζ ω) u.1) := by
    funext ω
    simp only [cellSysMod_apply_of_le (α := α) n ω u.2]
    rfl
  rw [heq]
  exact measurable_toCPath_cell (α := α) hξ n u.2

omit [MeasurableSpace Ω] in
/-- For `B ∈ sysGen n`, the preimage under `cellSysMod n` is the same as under `cellSys`. -/
theorem preimage_cellSysMod_eq {n : ℕ} {B : Set CellSys} (hB : MeasurableSet[sysGen n] B) :
    cellSysMod α ξ ζ n ⁻¹' B = (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B := by
  rw [sysGen_eq_comap_proj] at hB
  obtain ⟨S, _hS, rfl⟩ := (MeasurableSpace.measurableSet_comap).mp hB
  change ((fun 𝒳 : CellSys => fun u : {u : Ulam // u.length ≤ n} => 𝒳 u.1) ∘
      cellSysMod α ξ ζ n) ⁻¹' S =
    ((fun 𝒳 : CellSys => fun u : {u : Ulam // u.length ≤ n} => 𝒳 u.1) ∘
      (fun ω => cellSys α 1 (ξ ω) (ζ ω))) ⁻¹' S
  congr 1
  funext ω u
  exact cellSysMod_apply_of_le (α := α) n ω u.2

end GrowthFragmentationArea.N14
