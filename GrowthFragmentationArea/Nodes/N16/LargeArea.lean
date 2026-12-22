/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N12Tails
public import GrowthFragmentationArea.Nodes.N13Martingale
public import GrowthFragmentationArea.Nodes.N15Scaling
public import GrowthFragmentationArea.Nodes.N2Area
public import GrowthFragmentationArea.Statements.Section4
public import GrowthFragmentationMartingales.Proofs.L23.Generations
public import GrowthFragmentationMartingales.Proofs.S42.FiniteCellSuprema
public import GrowthFragmentationMartingales.Proofs.Area.Genealogy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Node N16: Corollary 4.5 (conditioning on a large area), helper lemmas

This file collects the measure-theoretic reductions for `corollary4_5_of`: the identification
`∫⁻ 𝓜⁺(n) = 1`, the Scheffé lemma for the likelihood ratios, the passage to total variation on
`𝒢(n)`, and the consequences for bounded and nonnegative test functionals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N16

open GrowthFragmentationArea GrowthFragmentationMartingales

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {n : ℕ}

/-! ## Measurability of the cell system -/

private theorem eq_of_rightContinuous_evalRat {f g : Path}
    (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    (h : PlanarMapsGrowthFragmentations.CadlagPath.evalRat f =
      PlanarMapsGrowthFragmentations.CadlagPath.evalRat g) : f = g := by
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

omit [MeasurableSpace Ω] in
/-- For a right-continuous family of paths measurable in the evaluations, the set of parameters
for which the path is càdlàg is measurable. -/
theorem measurableSet_isCadlag_comp {m : MeasurableSpace Ω} (X : Ω → Path)
    (hX : ∀ t : ℝ≥0, Measurable[m] fun ω => X ω t)
    (hrc : ∀ ω, IsRightContinuous (X ω)) :
    MeasurableSet[m] {ω | IsCadlag (X ω)} := by
  let E : PlanarMapsGrowthFragmentations.CadlagPath ℝ → ℚ → ℝ :=
    fun f => PlanarMapsGrowthFragmentations.CadlagPath.evalRat f
  have hm : Measurable[m] fun ω => PlanarMapsGrowthFragmentations.CadlagPath.evalRat (X ω) :=
    measurable_pi_iff.mpr fun q => hX (Real.toNNReal q)
  have hset := hm (PlanarMapsGrowthFragmentations.CadlagPath.measurableEmbedding_evalRat
    (E := ℝ)).measurableSet_range
  convert hset using 1
  ext ω
  constructor
  · intro hω
    exact ⟨⟨X ω, hω⟩, rfl⟩
  · rintro ⟨g, hg⟩
    have hfg : X ω = g.1 := by
      apply eq_of_rightContinuous_evalRat (hrc ω) g.2.isRightContinuous
      exact hg.symm
    change IsCadlag (X ω)
    rw [hfg]
    exact g.2

/-- The càdlàg representative of the cell path of a fixed cell is measurable in the generation
filtration. -/
theorem measurable_cellSys_coord (hξ : IsCellDriving c ξ ζ μ) (α : ℝ) (n : ℕ) {u : Ulam}
    (hu : u.length ≤ n) :
    Measurable[genFiltration α 1 ξ ζ n] (fun ω => cellSys α 1 (ξ ω) (ζ ω) u) := by
  classical
  have hX : ∀ t : ℝ≥0, Measurable[genFiltration α 1 ξ ζ n]
      (fun ω => cell α 1 (ξ ω) (ζ ω) u t) :=
    fun t => N21.measurable_cell_eval_generation hu t
  have hrc : ∀ ω, IsRightContinuous (cell α 1 (ξ ω) (ζ ω) u) := fun ω =>
    N28.isRightContinuous_cell_all (fun v => (hξ.isDriver v).cadlag ω) u
  have hcad : MeasurableSet[genFiltration α 1 ξ ζ n]
      {ω | IsCadlag (cell α 1 (ξ ω) (ζ ω) u)} :=
    measurableSet_isCadlag_comp _ hX hrc
  have hval : Measurable[genFiltration α 1 ξ ζ n]
      (fun ω => (cellSys α 1 (ξ ω) (ζ ω) u).1) := by
    refine (@measurable_pi_iff Ω ℝ≥0 (fun _ : ℝ≥0 => ℝ) (genFiltration α 1 ξ ζ n) _
      (fun ω => (cellSys α 1 (ξ ω) (ζ ω) u).1)).mpr fun t => ?_
    have hfun : (fun ω => (cellSys α 1 (ξ ω) (ζ ω) u).1 t) =
        fun ω => if IsCadlag (cell α 1 (ξ ω) (ζ ω) u) then
          cell α 1 (ξ ω) (ζ ω) u t else 0 := by
      funext ω
      unfold cellSys toCPath
      by_cases h : IsCadlag (cell α 1 (ξ ω) (ζ ω) u) <;> simp [h]
    rw [hfun]
    exact Measurable.ite hcad (hX t) measurable_const
  exact hval.subtype_mk

/-- The cell system `ω ↦ cellSys α 1 (ξ ω) (ζ ω)` is measurable from the generation filtration to
`𝒢(n)`. -/
theorem measurable_cellSys_generation (hξ : IsCellDriving c ξ ζ μ) (α : ℝ) (n : ℕ) :
    Measurable[genFiltration α 1 ξ ζ n, sysGen n]
      (fun ω => cellSys α 1 (ξ ω) (ζ ω)) := by
  apply Measurable.of_comap_le
  unfold sysGen
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun u => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hu => ?_
  rw [MeasurableSpace.comap_comp]
  exact (measurable_cellSys_coord hξ α n hu).comap_le

/-- Measurability of the preimage of a `𝒢(n)`-event under `ω ↦ cellSys α 1 (ξ ω) (ζ ω)`. -/
theorem measurableSet_cellSys_preimage (hξ : IsCellDriving c ξ ζ μ) (α : ℝ) (n : ℕ)
    {B : Set CellSys} (hB : MeasurableSet[sysGen n] B) :
    MeasurableSet[genFiltration α 1 ξ ζ n]
      ((fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B) :=
  (measurable_cellSys_generation hξ α n) hB

/-! ## The expectation of the upper martingale -/

/-- Under the standing assumptions, `∫⁻ 𝓜⁺(n) = 1`. -/
theorem lintegral_genMartingale_eq_one (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    (n : ℕ) :
    ∫⁻ ω, genMartingale α 1 (ξ ω) (ζ ω) ωp n ∂μ = 1 := by
  have hroot : c.IsRoot ωp := ⟨(h.pos.trans h.lt).le, h.kappa_upper⟩
  have hneg : c.levy (Iio 0) ≠ 0 := by rw [h.levy_Iio]; exact ENNReal.top_ne_zero
  have hq := N19.lintegral_genSum hξ hroot hneg (x := 1) zero_lt_one α (n + 1)
  rw [Real.one_rpow, ENNReal.ofReal_one] at hq
  simpa only [genMartingale] using hq

/-- `𝓜⁺(n)` is finite almost surely. -/
theorem ae_genMartingale_lt_top (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    (n : ℕ) :
    ∀ᵐ ω ∂μ, genMartingale α 1 (ξ ω) (ζ ω) ωp n < ⊤ := by
  have hm : AEMeasurable (fun ω => genMartingale α 1 (ξ ω) (ζ ω) ωp n) μ :=
    (N26.measurable_genSum hξ α 1 ωp (n + 1)).aemeasurable
  refine ae_lt_top' hm ?_
  rw [lintegral_genMartingale_eq_one h hξ n]
  exact ENNReal.one_ne_top

/-- The real-valued upper martingale `𝓜⁺(n)` is integrable with expectation `1`. -/
theorem integrable_genMartingale_toReal (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    (n : ℕ) :
    Integrable (fun ω => (genMartingale α 1 (ξ ω) (ζ ω) ωp n).toReal) μ ∧
      ∫ ω, (genMartingale α 1 (ξ ω) (ζ ω) ωp n).toReal ∂μ = 1 := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hm : AEMeasurable (fun ω => genMartingale α 1 (ξ ω) (ζ ω) ωp n) μ :=
    (N26.measurable_genSum hξ α 1 ωp (n + 1)).aemeasurable
  have hlin : ∫⁻ ω, genMartingale α 1 (ξ ω) (ζ ω) ωp n ∂μ ≠ ⊤ := by
    rw [lintegral_genMartingale_eq_one h hξ n]
    exact ENNReal.one_ne_top
  refine ⟨integrable_toReal_of_lintegral_ne_top hm hlin, ?_⟩
  rw [integral_toReal hm (ae_genMartingale_lt_top h hξ n),
    lintegral_genMartingale_eq_one h hξ n]
  simp

/-! ## The likelihood ratios -/

/-- Notation: the cell system, its intrinsic area and the density of the area. -/
noncomputable def cellSysMap (α : ℝ) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞) : Ω → CellSys :=
  fun ω => cellSys α 1 (ξ ω) (ζ ω)

/-- The likelihood ratio `L r = a(ℬ(n), r) / a(r)`. -/
noncomputable def lik (α ωm : ℝ) (μ : Measure Ω) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (n : ℕ) (r : ℝ) (ω : Ω) : ℝ :=
  weightedDensity α ωm μ ξ ζ (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) r /
    areaDensity α ωm μ ξ ζ r

/-- The real-valued genealogical martingale `𝓜⁺(n)`. -/
noncomputable def upperMart (α ωp : ℝ) (ξ : Ω → Ulam → Path) (ζ : Ω → Ulam → ℝ≥0∞)
    (n : ℕ) (ω : Ω) : ℝ :=
  (genMartingale α 1 (ξ ω) (ζ ω) ωp n).toReal

theorem lik_nonneg (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    [IsProbabilityMeasure μ] (r : ℝ) (ω : Ω) :
    0 ≤ lik α ωm μ ξ ζ n r ω := by
  have : IsProbabilityMeasure (areaLaw α ωm μ ξ ζ) := h.isProbabilityMeasure_areaLaw hξ
  unfold lik
  exact div_nonneg (weightedDensity_nonneg μ r) (areaDensity_nonneg μ α ωm ξ ζ inferInstance r)

theorem lik_eq [IsProbabilityMeasure μ] (r : ℝ) (ω : Ω) :
    lik α ωm μ ξ ζ n r ω =
      (areaDensity α ωm μ ξ ζ r)⁻¹ *
        weightedDensity α ωm μ ξ ζ (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) r := by
  unfold lik
  rw [div_eq_inv_mul]

/-- The conditional law identity of `IsAreaConditioning` written as an integral of the likelihood
ratio. -/
theorem K_apply_eq_integral (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (K : ℝ → Measure CellSys)
    (hK : IsAreaConditioning α ωm μ ξ ζ K)
    {r : ℝ} (hr : 0 < r) {B : Set CellSys} (hB : MeasurableSet[sysGen n] B) :
    (K r B).toReal =
      ∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B,
        lik α ωm μ ξ ζ n r ω ∂μ := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let a := areaDensity α ωm μ ξ ζ r
  let f : Ω → ℝ := fun ω =>
    weightedDensity α ωm μ ξ ζ (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) r
  have ha : 0 < a := (h41 c ωm ωp α h Ω μ ξ ζ hξ r hr).2
  have hf_int : Integrable f μ := by
    obtain ⟨hfm, hfi, -, -⟩ := (h41 c ωm ωp α h Ω μ ξ ζ hξ r hr).1 n
    exact hfi
  have hf_nn : ∀ ω, 0 ≤ f ω := fun ω => weightedDensity_nonneg μ r
  have hpre : MeasurableSet[genFiltration α 1 ξ ζ n]
      ((fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B) :=
    measurableSet_cellSys_preimage hξ α n hB
  have hpre' : MeasurableSet ((fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B) :=
    N20.genFiltration_le hξ α 1 n _ hpre
  have hKf := (hK r hr).2 n B hB
  have hlin : ENNReal.ofReal (∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B, f ω ∂μ) =
      ∫⁻ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B, ENNReal.ofReal (f ω) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nn)
  have hKformula : K r B = ENNReal.ofReal (1 / a) * ENNReal.ofReal
      (∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B, f ω ∂μ) := by
    rw [hKf, hlin]
  have htoReal : (K r B).toReal =
      (1 / a) * ∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B, f ω ∂μ := by
    rw [hKformula, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun ω => hf_nn ω)]
  rw [htoReal]
  have hL : ∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B, lik α ωm μ ξ ζ n r ω ∂μ =
      (1 / a) * ∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B, f ω ∂μ := by
    have hfun : (fun ω => lik α ωm μ ξ ζ n r ω) = fun ω => a⁻¹ * f ω := by
      funext ω
      rw [lik_eq r ω]
    rw [hfun, integral_const_mul, one_div]
  exact hL.symm

/-- `L r` is integrable and has integral `1` for `r > 0`. -/
theorem integrable_lik (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) {r : ℝ} (hr : 0 < r) :
    Integrable (lik α ωm μ ξ ζ n r) μ ∧ ∫ ω, lik α ωm μ ξ ζ n r ω ∂μ = 1 := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let a := areaDensity α ωm μ ξ ζ r
  have ha := (h41 c ωm ωp α h Ω μ ξ ζ hξ r hr).2
  obtain ⟨-, hfi, -, hfint⟩ := (h41 c ωm ωp α h Ω μ ξ ζ hξ r hr).1 n
  have hL : lik α ωm μ ξ ζ n r = fun ω => a⁻¹ *
      weightedDensity α ωm μ ξ ζ (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) r := by
    funext ω
    exact lik_eq (α := α) (ωm := ωm) (μ := μ) (ξ := ξ) (ζ := ζ) (n := n) r ω
  rw [hL]
  refine ⟨hfi.const_mul a⁻¹, ?_⟩
  rw [integral_const_mul, hfint, inv_mul_cancel₀ ha.ne']

/-- Integrability of `L r - 𝓜⁺(n)`. -/
theorem integrable_lik_sub (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun ω => lik α ωm μ ξ ζ n r ω - upperMart α ωp ξ ζ n ω) μ := by
  exact (integrable_lik (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ) (n := n) h41 h hξ hr).1.sub
    (integrable_genMartingale_toReal h hξ n).1

/-! ## Scheffé's lemma and total variation bounds -/

/-- Scheffé's lemma: nonnegative integrable functions with integral `1` whose pointwise eventual
lower bounds dominate an integrable nonnegative function `M` with integral `1` converge to `M`
in `L¹`. -/
theorem tendsto_integral_abs_sub_of_liminf {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ι → Ω → ℝ} {M : Ω → ℝ}
    (hM : Integrable M P) (hM0 : 0 ≤ᵐ[P] M)
    (hFint : ∀ i, Integrable (F i) P) (hF0 : ∀ i, 0 ≤ᵐ[P] F i)
    (hFmean : ∀ i, ∫ ω, F i ω ∂P = 1) (hMmean : ∫ ω, M ω ∂P = 1)
    (hlim : ∀ᵐ ω ∂P, ∀ a : ℝ, a < M ω → ∀ᶠ i in l, a ≤ F i ω) :
    Tendsto (fun i => ∫ ω, |F i ω - M ω| ∂P) l (𝓝 0) := by
  -- pointwise convergence of `min (F i) M` to `M`
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun i => min (F i ω) (M ω)) l (𝓝 (M ω)) := by
    filter_upwards [hlim] with ω hω
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨a', ha', ha'M⟩ := exists_between ha
      filter_upwards [hω a' ha'M] with i hi
      exact lt_min (ha'.trans_le hi) ha
    · filter_upwards with i
      exact min_lt_of_right_lt hb
  have hmin_aesm (i : ι) : AEStronglyMeasurable (fun ω => min (F i ω) (M ω)) P :=
    continuous_min.comp_aestronglyMeasurable₂ (hFint i).aestronglyMeasurable
      hM.aestronglyMeasurable
  have hmin_int : ∀ i, Integrable (fun ω => min (F i ω) (M ω)) P := by
    intro i
    refine hM.mono' (hmin_aesm i) ?_
    filter_upwards [hM0, hF0 i] with ω hMω hFω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hFω hMω)]
    exact min_le_right _ _
  have hmin_lim : Tendsto (fun i => ∫ ω, min (F i ω) (M ω) ∂P) l (𝓝 (∫ ω, M ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence M
      (Eventually.of_forall fun i => hmin_aesm i) ?_ hM hconv
    filter_upwards with i
    filter_upwards [hM0, hF0 i] with ω hMω hFω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hFω hMω)]
    exact min_le_right _ _
  rw [hMmean] at hmin_lim
  have hmain : ∀ i, ∫ ω, |F i ω - M ω| ∂P =
      2 - 2 * ∫ ω, min (F i ω) (M ω) ∂P := by
    intro i
    have hsub : (fun ω => |F i ω - M ω|) =
        fun ω => (F i ω + M ω) - 2 * min (F i ω) (M ω) := by
      funext ω
      rcases le_total (F i ω) (M ω) with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        ring
    have h1 : ∫ ω, (F i ω + M ω - 2 * min (F i ω) (M ω)) ∂P =
        ∫ ω, (F i ω + M ω) ∂P - ∫ ω, 2 * min (F i ω) (M ω) ∂P :=
      integral_sub ((hFint i).add hM) ((hmin_int i).const_mul 2)
    have h2 : ∫ ω, (F i ω + M ω) ∂P = ∫ ω, F i ω ∂P + ∫ ω, M ω ∂P :=
      integral_add (hFint i) hM
    have h3 : ∫ ω, 2 * min (F i ω) (M ω) ∂P = 2 * ∫ ω, min (F i ω) (M ω) ∂P :=
      integral_const_mul 2 _
    rw [hsub, h1, h2, h3, hFmean i, hMmean]
    ring
  have hlim2 : Tendsto (fun i => 2 - 2 * ∫ ω, min (F i ω) (M ω) ∂P) l (𝓝 (2 - 2 * 1)) :=
    tendsto_const_nhds.sub (hmin_lim.const_mul 2)
  rw [show (2 : ℝ) - 2 * 1 = 0 by norm_num] at hlim2
  exact hlim2.congr fun i => (hmain i).symm

/-- A uniform grid approximation to a bounded measurable function by finite linear combinations of
indicators of the measurable sets `{G ≥ c_j}`. -/
private lemma grid_approx_bound {S : Type*} {G : S → ℝ} {C δ : ℝ} (hC : 0 ≤ C) (hδ0 : 0 < δ)
    {N : ℕ} (hN : 0 < N) (hδ : δ = 2 * C / N) (hG : ∀ s, |G s| ≤ C) (s : S) :
    |G s - (-C + δ * (∑ j ∈ Finset.Icc 1 N,
      ({x : S | -C + (j : ℝ) * δ ≤ G x}).indicator (fun _ => (1 : ℝ)) s))| ≤ δ := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hCpos : 0 < C := by
    by_contra hle
    have hC0 : C = 0 := le_antisymm (le_of_not_gt hle) hC
    rw [hC0] at hδ
    simp at hδ
    linarith
  have hsum_eq (x : S) :
      (∑ j ∈ Finset.Icc 1 N,
        ({y : S | -C + (j : ℝ) * δ ≤ G y}).indicator (fun _ => (1 : ℝ)) x) =
        (((Finset.Icc 1 N).filter (fun j : ℕ => -C + (j : ℝ) * δ ≤ G x)).card : ℝ) := by
    have hind : ∀ j : ℕ, ({y : S | -C + (j : ℝ) * δ ≤ G y}).indicator (fun _ => (1 : ℝ)) x =
        if -C + (j : ℝ) * δ ≤ G x then (1 : ℝ) else 0 := by
      intro j
      by_cases h : -C + (j : ℝ) * δ ≤ G x
      · rw [Set.indicator_of_mem (show x ∈ {y : S | -C + (j : ℝ) * δ ≤ G y} from h)]
        simp [h]
      · rw [Set.indicator_of_notMem (show x ∉ {y : S | -C + (j : ℝ) * δ ≤ G y} from h)]
        simp [h]
    simp_rw [hind]
    exact Finset.sum_boole _ _
  have hx := abs_le.mp (hG s)
  set r : ℝ := (G s + C) / δ with hr_def
  have hr0 : 0 ≤ r := div_nonneg (by linarith [hx.1]) hδ0.le
  have hrN : r ≤ N := by
    rw [hr_def, hδ]
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C)]
    nlinarith [hx.2, hNpos]
  have hcard : ((Finset.Icc 1 N).filter (fun j : ℕ => -C + (j : ℝ) * δ ≤ G s)).card =
      Nat.floor r := by
    have hset : (Finset.Icc 1 N).filter (fun j : ℕ => -C + (j : ℝ) * δ ≤ G s) =
        Finset.Icc 1 (Nat.floor r) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hj1, hjN⟩, hle⟩
        refine ⟨hj1, ?_⟩
        rw [Nat.le_floor_iff hr0, hr_def, le_div_iff₀ hδ0]
        linarith
      · rintro ⟨hj1, hjm⟩
        have hmN : Nat.floor r ≤ N := by
          simpa using (Nat.floor_mono hrN : Nat.floor r ≤ Nat.floor (N : ℝ))
        refine ⟨⟨hj1, hjm.trans hmN⟩, ?_⟩
        have hle : (j : ℝ) ≤ r := le_trans (by exact_mod_cast hjm) (Nat.floor_le hr0)
        rw [hr_def, le_div_iff₀ hδ0] at hle
        linarith
    rw [hset, Nat.card_Icc]
    omega
  have hfac : -C + δ * (∑ j ∈ Finset.Icc 1 N,
        ({x : S | -C + (j : ℝ) * δ ≤ G x}).indicator (fun _ => (1 : ℝ)) s) =
      -C + δ * (Nat.floor r : ℝ) := by
    rw [hsum_eq s]
    congr 2
    exact_mod_cast hcard
  rw [hfac]
  have hle1 : -C + δ * (Nat.floor r : ℝ) ≤ G s := by
    have := Nat.floor_le hr0
    rw [hr_def, le_div_iff₀ hδ0] at this
    linarith
  have hle2 : G s ≤ -C + δ * ((Nat.floor r : ℝ) + 1) := by
    have := Nat.lt_floor_add_one r
    rw [hr_def, div_lt_iff₀ hδ0] at this
    linarith
  rw [abs_of_nonneg (by linarith)]
  have hdist : δ * ((Nat.floor r : ℝ) + 1) = δ * (Nat.floor r : ℝ) + δ := by ring
  linarith


/-- If a uniform bound `ε i → 0` controls the differences of `νr i` and `ν` on all measurable
sets, then integrals of bounded measurable real functions converge. -/
theorem tendsto_integral_of_tv_bound {ι : Type*} {l : Filter ι} [l.NeBot]
    {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
    {νr : ι → Measure S} [∀ i, IsProbabilityMeasure (νr i)]
    {ε : ι → ℝ} (hε : Tendsto ε l (𝓝 0))
    (htv : ∀ i, ∀ B : Set S, MeasurableSet B → |((νr i) B).toReal - (ν B).toReal| ≤ ε i)
    {G : S → ℝ} (hG : Measurable G) (hGb : ∃ C, ∀ s, |G s| ≤ C) :
    Tendsto (fun i => ∫ s, G s ∂(νr i)) l (𝓝 (∫ s, G s ∂ν)) := by
  obtain ⟨C₀, hC₀⟩ := hGb
  set C : ℝ := max C₀ 1 with hCdef
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hGc : ∀ s, |G s| ≤ C := fun s => (hC₀ s).trans (le_max_left _ _)
  have hint : ∀ (μ : Measure S) [IsProbabilityMeasure μ], Integrable G μ := by
    intro μ _
    refine Integrable.mono' (integrable_const C) hG.aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs]
    exact hGc s
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨N, hN, hδsmall⟩ : ∃ N : ℕ, 0 < N ∧ 2 * C / N < η / 8 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (20 * C / η)
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn' : 20 * C / η < ((n + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    rw [div_lt_iff₀ hnpos]
    have hmul : 20 * C / η * η = 20 * C := by field_simp
    nlinarith [hCpos, hη, hn', hmul]
  set δ : ℝ := 2 * C / N with hδdef
  have hδ0 : 0 < δ := by
    rw [hδdef]
    exact div_pos (by positivity) (by exact_mod_cast hN)
  -- the grid approximation
  let sN : S → ℝ := fun s => -C + δ * (∑ j ∈ Finset.Icc 1 N,
    ({x : S | -C + (j : ℝ) * δ ≤ G x}).indicator (fun _ => (1 : ℝ)) s)
  have hmeas : ∀ j : ℕ, MeasurableSet {x : S | -C + (j : ℝ) * δ ≤ G x} := fun j =>
    measurableSet_le measurable_const hG
  have hsN_meas : Measurable sN := by
    refine measurable_const.add (measurable_const.mul ?_)
    exact Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator (hmeas j)
  have hsN_bound : ∀ s, |G s - sN s| ≤ δ := fun s =>
    grid_approx_bound hC hδ0 hN hδdef hGc s
  have hsN_bdd : ∀ s, |sN s| ≤ C + δ := by
    intro s
    have hb := hsN_bound s
    have hg := hGc s
    rw [abs_le] at hb hg ⊢
    constructor <;> linarith [hb.1, hb.2, hg.1, hg.2]
  have hsN_int : ∀ (μ : Measure S) [IsProbabilityMeasure μ], Integrable sN μ := by
    intro μ _
    refine Integrable.mono' (integrable_const (C + δ)) hsN_meas.aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs]
    exact hsN_bdd s
  -- integral of the grid approximation
  have hsN_integral : ∀ (μ : Measure S) [IsProbabilityMeasure μ],
      ∫ s, sN s ∂μ = -C + δ * (∑ j ∈ Finset.Icc 1 N,
        (μ {x : S | -C + (j : ℝ) * δ ≤ G x}).toReal) := by
    intro μ _
    have hsum_int : Integrable (fun s => ∑ j ∈ Finset.Icc 1 N,
        ({x : S | -C + (j : ℝ) * δ ≤ G x}).indicator (fun _ => (1 : ℝ)) s) μ := by
      refine integrable_finsetSum _ fun j hj => ?_
      exact (integrable_const (1 : ℝ)).indicator (hmeas j)
    have hsN_eq : (fun s => sN s) = fun s => -C + δ * (∑ j ∈ Finset.Icc 1 N,
        ({x : S | -C + (j : ℝ) * δ ≤ G x}).indicator (fun _ => (1 : ℝ)) s) := rfl
    rw [hsN_eq, integral_add (integrable_const _) (hsum_int.const_mul δ),
      integral_const_mul]
    have hconst : ∫ _ : S, (-C) ∂μ = -C := by
      rw [integral_const]
      simp
    rw [hconst]
    have hsum_eq : ∫ s, (∑ j ∈ Finset.Icc 1 N,
        ({x : S | -C + (j : ℝ) * δ ≤ G x}).indicator (fun _ => (1 : ℝ)) s) ∂μ =
        ∑ j ∈ Finset.Icc 1 N, (μ {x : S | -C + (j : ℝ) * δ ≤ G x}).toReal := by
      rw [integral_finsetSum _ (fun j hj => (integrable_const (1 : ℝ)).indicator (hmeas j))]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact integral_indicator_one (hmeas j)
    rw [hsum_eq]
  -- bound of the approximate integrals via total variation
  have htv_bound : ∀ i : ι,
      |∫ s, sN s ∂(νr i) - ∫ s, sN s ∂ν| ≤ 2 * C * ε i := by
    intro i
    rw [hsN_integral (νr i), hsN_integral ν]
    have hdiff : (-C + δ * (∑ j ∈ Finset.Icc 1 N,
          ((νr i) {x : S | -C + (j : ℝ) * δ ≤ G x}).toReal)) -
        (-C + δ * (∑ j ∈ Finset.Icc 1 N,
          (ν {x : S | -C + (j : ℝ) * δ ≤ G x}).toReal)) =
        δ * (∑ j ∈ Finset.Icc 1 N,
          (((νr i) {x : S | -C + (j : ℝ) * δ ≤ G x}).toReal -
            (ν {x : S | -C + (j : ℝ) * δ ≤ G x}).toReal)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hdiff, abs_mul, abs_of_pos hδ0]
    have hsum_le : |∑ j ∈ Finset.Icc 1 N,
        (((νr i) {x : S | -C + (j : ℝ) * δ ≤ G x}).toReal -
          (ν {x : S | -C + (j : ℝ) * δ ≤ G x}).toReal)| ≤
        ∑ j ∈ Finset.Icc 1 N, ε i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      exact htv i _ (hmeas j)
    have h1 : δ * |∑ j ∈ Finset.Icc 1 N,
        (((νr i) {x : S | -C + (j : ℝ) * δ ≤ G x}).toReal -
          (ν {x : S | -C + (j : ℝ) * δ ≤ G x}).toReal)| ≤ δ * (∑ j ∈ Finset.Icc 1 N, ε i) :=
      mul_le_mul_of_nonneg_left hsum_le hδ0.le
    have h2 : δ * (∑ j ∈ Finset.Icc 1 N, ε i) = δ * N * ε i := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : N + 1 - 1 = N := Nat.add_sub_cancel N 1
      rw [this]
      ring
    have h3 : δ * N * ε i = 2 * C * ε i := by
      rw [hδdef]
      field_simp
    linarith
  rw [Metric.tendsto_nhds] at hε
  filter_upwards [hε (η / (8 * C)) (by positivity)] with i hi
  rw [Real.dist_eq, sub_zero] at hi
  have hηi : ε i < η / (8 * C) := lt_of_le_of_lt (le_abs_self _) hi
  have h1 : |∫ s, G s ∂(νr i) - ∫ s, sN s ∂(νr i)| ≤ δ := by
    rw [← integral_sub (hint (νr i)) (hsN_int (νr i))]
    calc |∫ s, (G s - sN s) ∂(νr i)| ≤ ∫ s, |G s - sN s| ∂(νr i) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s, δ ∂(νr i) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun s => abs_nonneg _)
            (integrable_const δ) (Eventually.of_forall fun s => hsN_bound s)
      _ = δ := by simp
  have h3 : |∫ s, sN s ∂ν - ∫ s, G s ∂ν| ≤ δ := by
    rw [← integral_sub (hsN_int ν) (hint ν)]
    calc |∫ s, (sN s - G s) ∂ν| ≤ ∫ s, |sN s - G s| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ s, δ ∂ν := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun s => abs_nonneg _)
            (integrable_const δ) (Eventually.of_forall fun s => by
              dsimp only
              rw [abs_sub_comm]
              exact hsN_bound s)
      _ = δ := by simp
  have htvb := htv_bound i
  rw [Real.dist_eq]
  calc |∫ s, G s ∂(νr i) - ∫ s, G s ∂ν|
      = |(∫ s, G s ∂(νr i) - ∫ s, sN s ∂(νr i)) +
          (∫ s, sN s ∂(νr i) - ∫ s, sN s ∂ν) +
          (∫ s, sN s ∂ν - ∫ s, G s ∂ν)| := by ring_nf
    _ ≤ |∫ s, G s ∂(νr i) - ∫ s, sN s ∂(νr i)| +
          |∫ s, sN s ∂(νr i) - ∫ s, sN s ∂ν| +
          |∫ s, sN s ∂ν - ∫ s, G s ∂ν| := by
        have h12 := abs_add_le (∫ s, G s ∂(νr i) - ∫ s, sN s ∂(νr i))
          (∫ s, sN s ∂(νr i) - ∫ s, sN s ∂ν)
        have h123 := abs_add_le ((∫ s, G s ∂(νr i) - ∫ s, sN s ∂(νr i)) +
          (∫ s, sN s ∂(νr i) - ∫ s, sN s ∂ν)) (∫ s, sN s ∂ν - ∫ s, G s ∂ν)
        linarith
    _ ≤ δ + 2 * C * ε i + δ := by
        exact add_le_add (add_le_add h1 htvb) h3
    _ < η / 8 + 2 * C * (η / (8 * C)) + η / 8 := by
        have : 2 * C * ε i < 2 * C * (η / (8 * C)) := mul_lt_mul_of_pos_left hηi (by positivity)
        linarith [hδsmall]
    _ = η / 2 := by
        have hC0 : C ≠ 0 := hCpos.ne'
        field_simp [hC0]
        ring
    _ < η := by linarith


/-- For probability measures, the difference of the measures of a set is at most `1`. -/
theorem abs_measureReal_sub_le_one {S : Type*} [MeasurableSpace S]
    {μ ν : Measure S} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (B : Set S) :
    |μ.real B - ν.real B| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := μ) (s := B), measureReal_le_one (μ := μ) (s := B),
    measureReal_nonneg (μ := ν) (s := B), measureReal_le_one (μ := ν) (s := B)]

/-- An upper bound for the total variation supremum over measurable sets. -/
theorem tvSup_le {S : Type*} [MeasurableSpace S] {μ ν : Measure S} {a : ℝ}
    (h : ∀ B : Set S, MeasurableSet B → |μ.real B - ν.real B| ≤ a) :
    (⨆ (B : Set S) (_ : MeasurableSet B), |μ.real B - ν.real B|) ≤ a := by
  have hbdd : BddAbove (Set.range fun B : {B : Set S // MeasurableSet B} =>
      |μ.real B.1 - ν.real B.1|) := by
    refine ⟨a, ?_⟩
    rintro _ ⟨B, rfl⟩
    exact h B.1 B.2
  rw [cbiSup_eq_ciSup_subtype hbdd]
  · refine ciSup_le fun B => h B.1 B.2
  · rw [Real.sSup_empty]
    refine le_ciSup_of_le hbdd ⟨∅, MeasurableSet.empty⟩ ?_
    simp

/-- A lower bound by the total variation supremum over measurable sets. -/
theorem le_tvSup {S : Type*} [MeasurableSpace S] {μ ν : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {B : Set S} (hB : MeasurableSet B) :
    |μ.real B - ν.real B| ≤
      (⨆ (B : Set S) (_ : MeasurableSet B), |μ.real B - ν.real B|) := by
  have hbdd : BddAbove (Set.range fun B : {B : Set S // MeasurableSet B} =>
      |μ.real B.1 - ν.real B.1|) :=
    ⟨1, by rintro _ ⟨B, rfl⟩; exact abs_measureReal_sub_le_one B.1⟩
  have h0 : sSup ∅ ≤ ⨆ B : {B : Set S // MeasurableSet B}, |μ.real B.1 - ν.real B.1| := by
    rw [Real.sSup_empty]
    refine le_ciSup_of_le hbdd ⟨∅, MeasurableSet.empty⟩ ?_
    simp
  rw [cbiSup_eq_ciSup_subtype hbdd h0]
  exact le_ciSup hbdd ⟨B, hB⟩

/-- From `L¹` convergence of the likelihood ratios to `𝓜⁺(n)` we deduce the total-variation
convergence on `𝒢(n)` (clause (3) of Corollary 4.5). -/
theorem tendsto_sup_tv_of_l1 (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (K : ℝ → Measure CellSys)
    (hK : IsAreaConditioning α ωm μ ξ ζ K)
    (hconv : Tendsto (fun r => ∫ ω, |lik α ωm μ ξ ζ n r ω - upperMart α ωp ξ ζ n ω| ∂μ)
      atTop (𝓝 0)) :
    Tendsto (fun r => ⨆ (B : Set CellSys) (_ : MeasurableSet[sysGen n] B),
      |(K r B).toReal -
        ∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B,
          upperMart α ωp ξ ζ n ω ∂μ|) atTop (𝓝 0) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hbound : ∀ r : ℝ, 0 < r → ∀ (B : Set CellSys),
      MeasurableSet[sysGen n] B →
      |(K r B).toReal -
        ∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B,
          upperMart α ωp ξ ζ n ω ∂μ|
        ≤ ∫ ω, |lik α ωm μ ξ ζ n r ω - upperMart α ωp ξ ζ n ω| ∂μ := by
    intro r hr B hB
    have hKeq := K_apply_eq_integral (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ) (n := n)
      h41 h hξ K hK hr hB
    rw [hKeq]
    have hmeas : MeasurableSet[genFiltration α 1 ξ ζ n]
        ((fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B) :=
      measurableSet_cellSys_preimage hξ α n hB
    have hmeas' : MeasurableSet ((fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B) :=
      N20.genFiltration_le hξ α 1 n _ hmeas
    have hLint := (integrable_lik (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ) (n := n) h41 h hξ hr).1
    have hMint := (integrable_genMartingale_toReal (α := α) h hξ n).1
    have hsub : ∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B,
          lik α ωm μ ξ ζ n r ω ∂μ -
        ∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B,
          upperMart α ωp ξ ζ n ω ∂μ =
        ∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B,
          (lik α ωm μ ξ ζ n r ω - upperMart α ωp ξ ζ n ω) ∂μ :=
      (integral_sub hLint.integrableOn hMint.integrableOn).symm
    rw [hsub]
    calc |∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B,
            (lik α ωm μ ξ ζ n r ω - upperMart α ωp ξ ζ n ω) ∂μ|
        ≤ ∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B,
            |lik α ωm μ ξ ζ n r ω - upperMart α ωp ξ ζ n ω| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, |lik α ωm μ ξ ζ n r ω - upperMart α ωp ξ ζ n ω| ∂μ := by
          refine setIntegral_le_integral ((integrable_lik_sub h41 h hξ hr).abs)
            (Eventually.of_forall fun ω => abs_nonneg _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hconv' := (Metric.tendsto_nhds.mp hconv) ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hconv'] with r hr hconv_r
  rw [Real.dist_eq, sub_zero] at hconv_r ⊢
  let η : ℝ := ∫ ω, |lik α ωm μ ξ ζ n r ω - upperMart α ωp ξ ζ n ω| ∂μ
  have hconv_r' : η < ε := by
    dsimp only [η]
    rwa [abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)] at hconv_r
  have hεpos : 0 ≤ ε := le_of_lt (lt_of_le_of_lt (by dsimp only [η]; exact integral_nonneg fun ω => abs_nonneg _) hconv_r')
  have hne : Nonempty {B : Set CellSys // @MeasurableSet CellSys (sysGen n) B} :=
    ⟨⟨∅, @MeasurableSet.empty CellSys (sysGen n)⟩⟩
  let G' : {B : Set CellSys // MeasurableSet[sysGen n] B} → ℝ := fun B =>
    |(K r B.1).toReal -
      ∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B.1,
        upperMart α ωp ξ ζ n ω ∂μ|
  have hbdd' : BddAbove (Set.range G') := by
    refine ⟨η, ?_⟩
    rintro _ ⟨B, rfl⟩
    exact hbound r hr B.1 B.2
  have h0' : sSup ∅ ≤ ⨆ B, G' B := by
    rw [Real.sSup_empty]
    exact le_ciSup_of_le hbdd' ⟨∅, @MeasurableSet.empty CellSys (sysGen n)⟩ (by simp [G'])
  have hsup_eq : (⨆ (B : Set CellSys) (_ : MeasurableSet[sysGen n] B),
      |(K r B).toReal -
        ∫ ω in (fun ω => cellSys α 1 (ξ ω) (ζ ω)) ⁻¹' B,
          upperMart α ωp ξ ζ n ω ∂μ|) = ⨆ B, G' B := by
    rw [cbiSup_eq_ciSup_subtype hbdd' h0']
  rw [hsup_eq]
  have hle : (⨆ B, G' B) ≤ η := by
    refine ciSup_le fun B => ?_
    exact hbound r hr B.1 B.2
  have h0 : (0 : ℝ) ≤ ⨆ B, G' B := by
    refine le_ciSup_of_le hbdd' ⟨∅, @MeasurableSet.empty CellSys (sysGen n)⟩ ?_
    simp [G']
  rw [abs_of_nonneg h0]
  exact lt_of_le_of_lt hle hconv_r'


/-- Integrals of a finite affine combination of indicators against `K r` and against
`L r · μ` (pulled back by the cell system) agree. -/
theorem integral_affine_indicator_eq (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (K : ℝ → Measure CellSys)
    (hK : IsAreaConditioning α ωm μ ξ ζ K) {r : ℝ} (hr : 0 < r)
    (c : ℝ) (N : ℕ) (coeff : ℕ → ℝ) (B : ℕ → Set CellSys)
    (hB : ∀ j ∈ Finset.Icc 1 N, MeasurableSet[sysGen n] (B j)) :
    ∫ 𝒳, (c + ∑ j ∈ Finset.Icc 1 N,
        coeff j * (B j).indicator (fun _ => (1 : ℝ)) 𝒳) ∂K r
      = ∫ ω, (c + ∑ j ∈ Finset.Icc 1 N,
          coeff j * (B j).indicator (fun _ => (1 : ℝ)) (cellSys α 1 (ξ ω) (ζ ω))) *
          lik α ωm μ ξ ζ n r ω ∂μ := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hKprob : IsProbabilityMeasure (K r) := (hK r hr).1
  let X : Ω → CellSys := fun ω => cellSys α 1 (ξ ω) (ζ ω)
  let L : Ω → ℝ := lik α ωm μ ξ ζ n r
  have hLint : Integrable L μ := (integrable_lik (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ)
    (n := n) h41 h hξ hr).1
  have hL1 : ∫ ω, L ω ∂μ = 1 := (integrable_lik (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ)
    (n := n) h41 h hξ hr).2
  have hpre_meas : ∀ j ∈ Finset.Icc 1 N, MeasurableSet (X ⁻¹' B j) := fun j hj =>
    N20.genFiltration_le hξ α 1 n _
      (measurableSet_cellSys_preimage hξ α n (hB j hj))
  -- integral of one indicator against K r
  have hLHS_ind (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      ∫ 𝒳, (B j).indicator (fun _ => (1 : ℝ)) 𝒳 ∂K r = (K r (B j)).toReal := by
    have h := integral_indicator_one (μ := K r) (s := B j)
      (measurableSet_sysGen_le n (B j) (hB j hj))
    rw [Measure.real_def] at h
    have h' : (fun 𝒳 : CellSys => (B j).indicator (fun _ => (1 : ℝ)) 𝒳) =
        (B j).indicator 1 := by
      funext x
      rfl
    rw [h']
    exact h
  -- integral of the pulled-back indicator times L
  have hRHS_ind (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      ∫ ω, (B j).indicator (fun _ => (1 : ℝ)) (X ω) * L ω ∂μ = (K r (B j)).toReal := by
    have heq : (fun ω => (B j).indicator (fun _ => (1 : ℝ)) (X ω) * L ω) =
        (X ⁻¹' B j).indicator L := by
      funext ω
      by_cases hmem : X ω ∈ B j
      · simp [Set.indicator, hmem]
      · simp [Set.indicator, hmem]
    rw [heq, integral_indicator (hpre_meas j hj)]
    exact (K_apply_eq_integral (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ) (n := n)
      h41 h hξ K hK hr (hB j hj)).symm
  -- integrability of each term
  have hKint_ind (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      Integrable (fun 𝒳 : CellSys => (B j).indicator (fun _ => (1 : ℝ)) 𝒳) (K r) :=
    (integrable_const (1 : ℝ) (μ := K r)).indicator (measurableSet_sysGen_le n (B j) (hB j hj))
  have hRint_ind (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      Integrable (fun ω : Ω => (B j).indicator (fun _ => (1 : ℝ)) (X ω) * L ω) μ := by
    have hmeas : AEStronglyMeasurable
        (fun ω : Ω => (B j).indicator (fun _ => (1 : ℝ)) (X ω) * L ω) μ := by
      have h1 : AEStronglyMeasurable
          (fun ω : Ω => (B j).indicator (fun _ => (1 : ℝ)) (X ω)) μ := by
        have heq : (fun ω : Ω => (B j).indicator (fun _ => (1 : ℝ)) (X ω)) =
            (X ⁻¹' B j).indicator (fun _ => (1 : ℝ)) := by
          funext ω
          by_cases h : X ω ∈ B j <;> simp [Set.indicator, h]
        rw [heq]
        exact ((integrable_const (1 : ℝ) (μ := μ)).indicator (hpre_meas j hj)).aestronglyMeasurable
      exact h1.mul hLint.aestronglyMeasurable
    refine hLint.abs.mono' hmeas ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    calc |(B j).indicator (fun _ => (1 : ℝ)) (X ω)| * |L ω|
        ≤ 1 * |L ω| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          by_cases hmem : X ω ∈ B j <;> simp [Set.indicator, hmem]
      _ = |L ω| := one_mul _
  -- evaluate both sides
  have hLHS_eq : ∫ 𝒳, (c + ∑ j ∈ Finset.Icc 1 N,
        coeff j * (B j).indicator (fun _ => (1 : ℝ)) 𝒳) ∂K r =
      c + ∑ j ∈ Finset.Icc 1 N, coeff j * (K r (B j)).toReal := by
    have hsum_int : Integrable (fun 𝒳 : CellSys => ∑ j ∈ Finset.Icc 1 N,
        coeff j * (B j).indicator (fun _ => (1 : ℝ)) 𝒳) (K r) := by
      refine integrable_finsetSum _ fun j hj => ?_
      exact (hKint_ind j hj).const_mul (coeff j)
    rw [integral_add (integrable_const c) hsum_int]
    rw [integral_finsetSum _ (fun j hj => (hKint_ind j hj).const_mul (coeff j))]
    have hc : ∫ _ : CellSys, c ∂K r = c := by rw [integral_const]; simp
    rw [hc]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_const_mul, hLHS_ind j hj]
  have hRHS_eq : ∫ ω, (c + ∑ j ∈ Finset.Icc 1 N,
          coeff j * (B j).indicator (fun _ => (1 : ℝ)) (X ω)) * L ω ∂μ =
      c + ∑ j ∈ Finset.Icc 1 N, coeff j * (K r (B j)).toReal := by
    have hfun : (fun ω => (c + ∑ j ∈ Finset.Icc 1 N,
          coeff j * (B j).indicator (fun _ => (1 : ℝ)) (X ω)) * L ω) =
        fun ω => c * L ω + ∑ j ∈ Finset.Icc 1 N,
          coeff j * ((B j).indicator (fun _ => (1 : ℝ)) (X ω) * L ω) := by
      funext ω
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      ring
    rw [hfun]
    have hsum_int : Integrable (fun ω : Ω => ∑ j ∈ Finset.Icc 1 N,
        coeff j * ((B j).indicator (fun _ => (1 : ℝ)) (X ω) * L ω)) μ := by
      refine integrable_finsetSum _ fun j hj => ?_
      exact (hRint_ind j hj).const_mul (coeff j)
    rw [integral_add (hLint.const_mul c) hsum_int]
    rw [integral_finsetSum _ (fun j hj => (hRint_ind j hj).const_mul (coeff j))]
    rw [integral_const_mul, hL1, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_const_mul, hRHS_ind j hj]
  rw [hLHS_eq, hRHS_eq]

/-- For every bounded `𝒢(n)`-measurable real functional `G`, the integral against `K r` equals the
integral of `G ∘ X` times the likelihood ratio. -/
theorem integral_G_KR_eq (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (K : ℝ → Measure CellSys)
    (hK : IsAreaConditioning α ωm μ ξ ζ K) {r : ℝ} (hr : 0 < r)
    {G : CellSys → ℝ} (hG : Measurable[sysGen n] G) (hGb : ∃ C, ∀ 𝒳, |G 𝒳| ≤ C) :
    ∫ 𝒳, G 𝒳 ∂K r =
      ∫ ω, G (cellSys α 1 (ξ ω) (ζ ω)) * lik α ωm μ ξ ζ n r ω ∂μ := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hKprob : IsProbabilityMeasure (K r) := (hK r hr).1
  obtain ⟨C₀, hC₀⟩ := hGb
  set C : ℝ := max C₀ 1 with hCdef
  have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hGC : ∀ 𝒳, |G 𝒳| ≤ C := fun 𝒳 => (hC₀ 𝒳).trans (le_max_left _ _)
  let X : Ω → CellSys := fun ω => cellSys α 1 (ξ ω) (ζ ω)
  let L : Ω → ℝ := lik α ωm μ ξ ζ n r
  have hLint : Integrable L μ := (integrable_lik (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ)
    (n := n) h41 h hξ hr).1
  have hLnn : 0 ≤ᵐ[μ] L := Eventually.of_forall fun ω => lik_nonneg h hξ r ω
  -- the grid approximation indexed by `k`
  -- the grid approximation indexed by `k`
  let δ : ℕ → ℝ := fun k => 2 * C / ((k : ℝ) + 1)
  have hδpos : ∀ k : ℕ, 0 < δ k := fun k =>
    div_pos (by positivity) (by positivity)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * C)
    have h2 : (fun k : ℕ => 2 * C * (1 / ((k : ℝ) + 1))) = δ := by
      funext k
      simp [δ, div_eq_mul_inv]
    rwa [h2, mul_zero] at h1
  let B : ℕ → ℕ → Set CellSys := fun k j => {𝒳 : CellSys | -C + (j : ℝ) * δ k ≤ G 𝒳}
  let sN : ℕ → CellSys → ℝ := fun k 𝒳 => -C +
    ∑ j ∈ Finset.Icc 1 (k + 1), δ k * (B k j).indicator (fun _ => (1 : ℝ)) 𝒳
  have hsN_eq : ∀ k 𝒳, sN k 𝒳 = -C + δ k * (∑ j ∈ Finset.Icc 1 (k + 1),
      (B k j).indicator (fun _ => (1 : ℝ)) 𝒳) := by
    intro k 𝒳
    simp only [sN]
    rw [Finset.mul_sum]
  have hsN_bound : ∀ k 𝒳, |G 𝒳 - sN k 𝒳| ≤ δ k := fun k 𝒳 => by
    rw [hsN_eq]
    exact grid_approx_bound hC0 (hδpos k) (Nat.succ_pos k) (by simp [δ]) hGC 𝒳
  have hsN_bdd : ∀ k 𝒳, |sN k 𝒳| ≤ C + δ k := by
    intro k 𝒳
    have hb := hsN_bound k 𝒳
    have hg := hGC 𝒳
    rw [abs_le] at hb hg ⊢
    constructor <;> linarith [hb.1, hb.2, hg.1, hg.2]
  have hsN_le : ∀ k 𝒳, |sN k 𝒳| ≤ C + 2 * C := by
    intro k 𝒳
    have h := hsN_bdd k 𝒳
    have hδle : δ k ≤ 2 * C := by
      dsimp only [δ]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      nlinarith [hCpos, Nat.cast_nonneg (α := ℝ) k]
    linarith
  have hsN_meas : ∀ k : ℕ, Measurable[sysGen n] (sN k) := by
    intro k
    simp only [sN]
    refine measurable_const.add (Finset.measurable_sum _ fun j _ => ?_)
    have hf : Measurable[sysGen n] (fun _ : CellSys => -C + (j : ℝ) * δ k) := measurable_const
    exact measurable_const.mul (measurable_const.indicator (measurableSet_le hf hG))
  have hsN_meas_ambient (k : ℕ) : Measurable (sN k) :=
    (hsN_meas k).mono (measurableSet_sysGen_le n) le_rfl
  -- each finite grid identity
  have hstep : ∀ k : ℕ, ∫ 𝒳, sN k 𝒳 ∂K r =
      ∫ ω, sN k (X ω) * L ω ∂μ := by
    intro k
    have hB : ∀ j ∈ Finset.Icc 1 (k + 1), MeasurableSet[sysGen n] (B k j) := by
      intro j _
      have hf : Measurable[sysGen n] (fun _ : CellSys => -C + (j : ℝ) * δ k) := measurable_const
      exact measurableSet_le hf hG
    exact integral_affine_indicator_eq (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ) (n := n)
      h41 h hξ K hK hr (-C) (k + 1) (fun _ => δ k) (B k) hB
  -- limits as k → ∞
  have hlim_LHS : Tendsto (fun k : ℕ => ∫ 𝒳, sN k 𝒳 ∂K r) atTop (𝓝 (∫ 𝒳, G 𝒳 ∂K r)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C + 2 * C)
      (fun k => (hsN_meas_ambient k).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro k
      filter_upwards with 𝒳
      rw [Real.norm_eq_abs]
      exact hsN_le k 𝒳
    · filter_upwards with 𝒳
      have hdiff : Tendsto (fun k : ℕ => G 𝒳 - sN k 𝒳) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact squeeze_zero (fun k => norm_nonneg _) (fun k => by
          simpa [Real.norm_eq_abs] using hsN_bound k 𝒳) hδlim
      have h2 := (tendsto_const_nhds (x := G 𝒳)).sub hdiff
      have h' : (fun k : ℕ => G 𝒳 - (G 𝒳 - sN k 𝒳)) = fun k => sN k 𝒳 := by
        funext k
        ring
      rwa [h', sub_zero] at h2
  have hlim_RHS : Tendsto (fun k : ℕ => ∫ ω, sN k (X ω) * L ω ∂μ) atTop
      (𝓝 (∫ ω, G (X ω) * L ω ∂μ)) := by
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun ω : Ω => sN k (X ω) * L ω) μ := by
      intro k
      have hm1 : Measurable (fun ω : Ω => sN k (X ω)) :=
        (Measurable.comp (g := sN k) (f := X) (hsN_meas k)
          (measurable_cellSys_generation hξ α n)).mono
            (N20.genFiltration_le hξ α 1 n) le_rfl
      exact hm1.aestronglyMeasurable.mul hLint.aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (fun ω => (C + 2 * C) * |L ω|)
      hmeas (hLint.abs.const_mul _) ?_ ?_
    · intro k
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hsN_le k (X ω)) (abs_nonneg _)
    · filter_upwards with ω
      have hdiff : Tendsto (fun k : ℕ => G (X ω) - sN k (X ω)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact squeeze_zero (fun k => norm_nonneg _) (fun k => by
          simpa [Real.norm_eq_abs] using hsN_bound k (X ω)) hδlim
      have h2 : Tendsto (fun k : ℕ => sN k (X ω)) atTop (𝓝 (G (X ω))) := by
        have h1 := (tendsto_const_nhds (x := G (X ω))).sub hdiff
        have h' : (fun k : ℕ => G (X ω) - (G (X ω) - sN k (X ω))) = fun k => sN k (X ω) := by
          funext k
          ring
        rwa [h', sub_zero] at h1
      exact h2.mul_const (L ω)
  have hEq := tendsto_nhds_unique hlim_LHS (hlim_RHS.congr fun k => (hstep k).symm)
  exact hEq

end GrowthFragmentationArea.N16
