/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.DefsSystems
public import GrowthFragmentationMartingales.Proofs.S42.SystemScaling
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Node N15: scaling of cell systems, birth masses and densities

Self-similarity of the cell system started from `x > 0` (`N28.cell_scale`), scaling of the
birth masses and of the densities `a(x, ·)` (`distDensity` of a push-forward by `z ↦ x^{ω₋} z`),
and measurability of `scaleSys` with respect to the generation σ-fields `𝒢(n)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

/-! ## Paths and scaling of càdlàg paths -/

theorem toCPath_eq_of_cadlag {f : Path} (h : IsCadlag f) : toCPath f = ⟨f, h⟩ := by
  unfold toCPath
  simp [h]
  rfl

theorem toCPath_eq_zero_of_not_cadlag {f : Path} (h : ¬ IsCadlag f) :
    toCPath f = ⟨0, IsCadlag.const⟩ := by
  unfold toCPath
  simp [h]
  rfl

theorem toCPath_val_of_cadlag {f : Path} (h : IsCadlag f) : (toCPath f).1 = f := by
  rw [toCPath_eq_of_cadlag h]

theorem toCPath_val_of_not_cadlag {f : Path} (h : ¬ IsCadlag f) : (toCPath f).1 = 0 := by
  rw [toCPath_eq_zero_of_not_cadlag h]

theorem isCadlag_mul_comp {f : Path} {a : ℝ} {c : ℝ≥0} (hf : IsCadlag f) (hc : 0 < c) :
    IsCadlag (fun s : ℝ≥0 => a * f (c * s)) := by
  have hmono' : ∀ s : ℝ≥0, Tendsto (fun u : ℝ≥0 => c * u) (𝓝[>] s) (𝓝[>] (c * s)) := by
    intro s
    refine tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_const.mul continuous_id).tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_lt_mul_of_pos_left hu hc
  have hmono'' : ∀ s : ℝ≥0, Tendsto (fun u : ℝ≥0 => c * u) (𝓝[<] s) (𝓝[<] (c * s)) := by
    intro s
    refine tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_const.mul continuous_id).tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact mul_lt_mul_of_pos_left hu hc
  refine ⟨fun s => ?_, fun s => ?_⟩
  · have h1 : Tendsto (fun u : ℝ≥0 => f (c * u)) (𝓝[>] s) (𝓝 (f (c * s))) :=
      (hf.isRightContinuous (c * s)).tendsto.comp (hmono' s)
    exact h1.const_mul a
  · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (c * s)
    exact ⟨a * l, (hl.comp (hmono'' s)).const_mul a⟩

theorem isCadlag_of_mul_comp {f : Path} {a : ℝ} {c : ℝ≥0} (hc : 0 < c) (ha : a ≠ 0)
    (hg : IsCadlag (fun s : ℝ≥0 => a * f (c * s))) : IsCadlag f := by
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  have heq : f = fun s : ℝ≥0 => a⁻¹ * (fun u : ℝ≥0 => a * f (c * u)) (c⁻¹ * s) := by
    funext s
    simp only
    rw [show c * (c⁻¹ * s) = (c * c⁻¹) * s by ring, mul_inv_cancel₀ hc.ne', one_mul,
      inv_mul_cancel_left₀ ha]
  rw [heq]
  exact isCadlag_mul_comp hg hcinv

theorem isCadlag_toCPath_comp_mul {f : Path} {a : ℝ} {c : ℝ≥0} (hc : 0 < c) :
    IsCadlag (fun s : ℝ≥0 => a * (toCPath f).1 (c * s)) := by
  by_cases h : IsCadlag f
  · rw [toCPath_val_of_cadlag h]
    exact isCadlag_mul_comp h hc
  · rw [toCPath_val_of_not_cadlag h]
    have : (fun s : ℝ≥0 => a * (0 : ℝ≥0 → ℝ) (c * s)) = fun _ => 0 := by funext s; simp
    rw [this]
    exact IsCadlag.const

/-! ## Pointwise self-similarity of cell systems -/

theorem cellSys_eq_scaleSys (α : ℝ) {x : ℝ} (hx : 0 < x) (y : Ulam → Path)
    (ζ : Ulam → ℝ≥0∞) :
    cellSys α x y ζ = scaleSys α x (cellSys α 1 y ζ) := by
  funext u
  have hc : 0 < (x ^ α).toNNReal := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hx α)
  have hcell : cell α x y ζ u = fun r => x * cell α 1 y ζ u ((x ^ α).toNNReal * r) := by
    simpa only [mul_one] using N28.cell_scale (α := α) (m := x) hx 1 y ζ u
  simp only [cellSys, scaleSys]
  by_cases h : IsCadlag (cell α 1 y ζ u)
  · have h1 := toCPath_val_of_cadlag h
    have hg : IsCadlag (fun s : ℝ≥0 => x * cell α 1 y ζ u ((x ^ α).toNNReal * s)) :=
      isCadlag_mul_comp h hc
    have hg' : IsCadlag (cell α x y ζ u) := by rw [hcell]; exact hg
    apply Subtype.ext
    rw [h1, toCPath_val_of_cadlag hg, toCPath_val_of_cadlag hg']
    exact hcell
  · have h1 := toCPath_val_of_not_cadlag h
    have hncx : ¬ IsCadlag (cell α x y ζ u) := by
      intro hcx
      apply h
      refine isCadlag_of_mul_comp hc hx.ne' ?_
      rwa [← hcell]
    have h2 := toCPath_val_of_not_cadlag hncx
    apply Subtype.ext
    rw [h1, h2]
    rw [show (fun s : ℝ≥0 => x * (0 : ℝ≥0 → ℝ) ((x ^ α).toNNReal * s)) = 0 by
      funext s; simp]
    exact (toCPath_val_of_cadlag (f := 0) IsCadlag.const).symm

/-! ## Scaling of birth masses -/

theorem birthMasses_scaleSys (α : ℝ) {x : ℝ} (hx : 0 < x) (n : ℕ) (𝒳 : CellSys) :
    birthMasses n (scaleSys α x 𝒳) = fun p => x * birthMasses n 𝒳 p := by
  funext p
  obtain ⟨u, j⟩ := p
  have hc : 0 < (x ^ α).toNNReal := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hx α)
  have hval : ((scaleSys α x 𝒳) u.1).1 =
      fun s => x * (𝒳 u.1).1 ((x ^ α).toNNReal * s) := by
    unfold scaleSys
    rw [toCPath_val_of_cadlag (isCadlag_mul_comp (𝒳 u.1).2 hc)]
  change negJumpSize (((scaleSys α x 𝒳) u.1).1) j = x * negJumpSize ((𝒳 u.1).1) j
  rw [hval, (N28.negJumpTime_scale (𝒳 u.1).1 hx hc j).2]

theorem birthMasses_cellSys_scale (α : ℝ) {x : ℝ} (hx : 0 < x) (n : ℕ) (y : Ulam → Path)
    (ζ : Ulam → ℝ≥0∞) :
    birthMasses n (cellSys α x y ζ) = fun p => x * birthMasses n (cellSys α 1 y ζ) p := by
  rw [cellSys_eq_scaleSys α hx, birthMasses_scaleSys α hx]

/-! ## Scaling of weighted sums, laws and densities -/

theorem weightedSum_scale {ι : Type*} {m x : ℝ} (hx : 0 ≤ x) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (z : ι → ℝ) :
    weightedSum m (fun i => x * b i) z = x ^ m * weightedSum m b z := by
  unfold weightedSum
  rw [← ENNReal.toReal_ofReal (Real.rpow_nonneg hx m), ← ENNReal.toReal_mul, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun i => ?_
  rw [Real.mul_rpow hx (hb i), ENNReal.ofReal_mul (Real.rpow_nonneg hx m)]
  ring

theorem measurable_weightedSum {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {m : ℝ}
    {A : Ω → ℝ} (hA : Measurable A) (b : ι → ℝ) :
    Measurable (fun w : ι → Ω => weightedSum m b (fun i => A (w i))) := by
  unfold weightedSum
  exact ENNReal.measurable_toReal.comp
    (Measurable.tsum fun i =>
      measurable_const.mul (ENNReal.measurable_ofReal.comp (hA.comp (measurable_pi_apply i))))

theorem weightedLaw_scale {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (μ : Measure Ω)
    {A : Ω → ℝ} (hA : Measurable A) {m x : ℝ} (hx : 0 ≤ x) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) :
    weightedLaw μ A m (fun i => x * b i) =
      (weightedLaw μ A m b).map (fun z => x ^ m * z) := by
  unfold weightedLaw
  have hF : (fun w : ι → Ω => weightedSum m (fun i => x * b i) (fun i => A (w i))) =
      (fun z => x ^ m * z) ∘ (fun w : ι → Ω => weightedSum m b (fun i => A (w i))) := by
    funext w
    exact weightedSum_scale hx hb (fun i => A (w i))
  rw [hF, Measure.map_map (measurable_const_mul (x ^ m)) (measurable_weightedSum hA b)]

theorem distDensity_map_mul (ν : Measure ℝ) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    distDensity (ν.map (fun z => a * z)) r = a⁻¹ * distDensity ν (a⁻¹ * r) := by
  unfold distDensity
  have hfun : (fun s : ℝ => ((ν.map (fun z => a * z)) (Iic s)).toReal) =
      fun s => (ν (Iic (a⁻¹ * s))).toReal := by
    funext s
    congr 1
    rw [Measure.map_apply (measurable_const_mul a) measurableSet_Iic]
    congr 1
    ext z
    simp only [mem_preimage, mem_Iic]
    rw [← div_eq_inv_mul, le_div_iff₀ ha, mul_comm]
  rw [hfun]
  have h := deriv_comp_mul_left (f := fun s : ℝ => (ν (Iic s)).toReal) (c := a⁻¹) (x := r)
  simpa only [smul_eq_mul] using h

theorem weightedDensity_scale {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (μ : Measure Ω)
    {α ωm : ℝ} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (hA : Measurable fun ω => area α 1 ωm (ξ ω) (ζ ω))
    {x : ℝ} (hx : 0 < x) {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (r : ℝ) :
    weightedDensity α ωm μ ξ ζ (fun i => x * b i) r =
      x ^ (-ωm) * weightedDensity α ωm μ ξ ζ b (x ^ (-ωm) * r) := by
  unfold weightedDensity
  have hxpow : 0 < x ^ ωm := Real.rpow_pos_of_pos hx ωm
  have hxinv : (x ^ ωm)⁻¹ = x ^ (-ωm) := (Real.rpow_neg hx.le ωm).symm
  rw [weightedLaw_scale μ hA hx.le hb, distDensity_map_mul _ hxpow r, hxinv]

theorem distDensity_nonneg {ν : Measure ℝ} [IsFiniteMeasure ν] (r : ℝ) : 0 ≤ distDensity ν r := by
  unfold distDensity
  apply Monotone.deriv_nonneg
  intro s t hst
  exact ENNReal.toReal_mono (measure_ne_top ν (Iic t)) (measure_mono (Iic_subset_Iic.mpr hst))

theorem weightedDensity_nonneg {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {α ωm : ℝ} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {b : ι → ℝ} (r : ℝ) :
    0 ≤ weightedDensity α ωm μ ξ ζ b r := by
  unfold weightedDensity
  exact @distDensity_nonneg _ (by unfold weightedLaw; infer_instance) r

theorem measurable_areaDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (α ωm : ℝ)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) :
    Measurable (areaDensity α ωm μ ξ ζ) :=
  measurable_deriv _

theorem areaDensity_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (α ωm : ℝ)
    (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) (hν : IsFiniteMeasure (areaLaw α ωm μ ξ ζ))
    (r : ℝ) : 0 ≤ areaDensity α ωm μ ξ ζ r :=
  @distDensity_nonneg (areaLaw α ωm μ ξ ζ) hν r

/-! ## Measurability of `scaleSys` -/

/-- Scaling all paths of a càdlàg path by `x` and their clocks by `c`. -/
noncomputable def scaleCPath (x : ℝ) (c : ℝ≥0) (f : CPath) : CPath :=
  ⟨fun s : ℝ≥0 => x * f.1 (c * s), by
    by_cases hc : 0 < c
    · exact isCadlag_mul_comp f.2 hc
    · have hc0 : c = 0 := le_antisymm (not_lt.mp hc) zero_le
      subst hc0
      have : (fun s : ℝ≥0 => x * f.1 (0 * s)) = fun _ => x * f.1 0 := by
        funext s; simp
      rw [this]
      exact IsCadlag.const⟩

@[simp] theorem scaleCPath_val (x : ℝ) (c : ℝ≥0) (f : CPath) (s : ℝ≥0) :
    (scaleCPath x c f).1 s = x * f.1 (c * s) := rfl

theorem measurable_scaleCPath (x : ℝ) (c : ℝ≥0) : Measurable (scaleCPath x c) := by
  apply Measurable.subtype_mk
  exact measurable_pi_iff.mpr fun s =>
    measurable_const.mul ((measurable_pi_apply (c * s)).comp measurable_subtype_coe)

theorem scaleSys_eq_scaleCPath (α x : ℝ) (𝒳 : CellSys) :
    scaleSys α x 𝒳 = fun u => scaleCPath x ((x ^ α).toNNReal) (𝒳 u) := by
  funext u
  by_cases hc : 0 < (x ^ α).toNNReal
  · apply Subtype.ext
    change (toCPath (fun s : ℝ≥0 => x * (𝒳 u).1 ((x ^ α).toNNReal * s))).1 =
      (scaleCPath x ((x ^ α).toNNReal) (𝒳 u)).1
    rw [toCPath_val_of_cadlag (isCadlag_mul_comp (𝒳 u).2 hc)]
    rfl
  · have hc0 : (x ^ α).toNNReal = 0 := le_antisymm (not_lt.mp hc) zero_le
    apply Subtype.ext
    change (toCPath (fun s : ℝ≥0 => x * (𝒳 u).1 ((x ^ α).toNNReal * s))).1 =
      (scaleCPath x ((x ^ α).toNNReal) (𝒳 u)).1
    rw [toCPath_val_of_cadlag]
    · funext s
      simp [hc0]
    · rw [hc0]
      have : (fun s : ℝ≥0 => x * (𝒳 u).1 (0 * s)) = fun _ => x * (𝒳 u).1 0 := by
        funext s; simp
      rw [this]
      exact IsCadlag.const

theorem measurable_scaleSys (α x : ℝ) : Measurable (scaleSys α x) := by
  rw [show scaleSys α x = fun 𝒳 u => scaleCPath x ((x ^ α).toNNReal) (𝒳 u) from
    funext (scaleSys_eq_scaleCPath α x)]
  exact measurable_pi_iff.mpr fun u => (measurable_scaleCPath _ _).comp (measurable_pi_apply u)

theorem measurableSet_sysGen_le (n : ℕ) :
    sysGen n ≤ (inferInstance : MeasurableSpace CellSys) := by
  unfold sysGen
  exact iSup₂_le fun u _ => (measurable_pi_apply (X := fun _ : Ulam => CPath) u).comap_le

theorem measurable_scaleSys_sysGen (α x : ℝ) (n : ℕ) :
    Measurable[sysGen n, sysGen n] (scaleSys α x) := by
  apply Measurable.of_comap_le
  rw [sysGen, MeasurableSpace.comap_iSup]
  refine iSup_le fun u => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hu => ?_
  rw [MeasurableSpace.comap_comp]
  have hcoord : Measurable[sysGen n] (fun 𝒳 : CellSys => 𝒳 u) := by
    apply Measurable.of_comap_le
    exact le_iSup₂_of_le u hu le_rfl
  have hcomp : Measurable[sysGen n] (fun 𝒳 : CellSys => scaleCPath x ((x ^ α).toNNReal) (𝒳 u)) :=
    (measurable_scaleCPath _ _).comp hcoord
  have hrew : ((fun 𝒳 : CellSys => 𝒳 u) ∘ scaleSys α x) =
      fun 𝒳 : CellSys => scaleCPath x ((x ^ α).toNNReal) (𝒳 u) := by
    funext 𝒳
    exact congrFun (scaleSys_eq_scaleCPath α x 𝒳) u
  rw [hrew]
  exact hcomp.comap_le

theorem negJump_nonneg (f : Path) (s : ℝ≥0) : 0 ≤ negJump f s := by
  unfold negJump
  split_ifs with h
  · exact sub_nonneg.mpr h.2.le
  · exact le_rfl

theorem negJumpSize_nonneg (f : Path) (j : ℕ) : 0 ≤ negJumpSize f j := by
  unfold negJumpSize
  split_ifs with h
  · exact negJump_nonneg f _
  · exact le_rfl

theorem birthMasses_nonneg (n : ℕ) (𝒳 : CellSys) (p) : 0 ≤ birthMasses n 𝒳 p :=
  negJumpSize_nonneg _ _

end GrowthFragmentationArea
