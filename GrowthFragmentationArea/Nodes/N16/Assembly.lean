/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N16.Analytic

/-!
# Node N16: assembly lemmas for Corollary 4.5

This file proves the `L¹` convergence of the likelihood ratios from the pointwise lower bound,
the passage to bounded test functionals, and the Fatou inequality for nonnegative test
functionals.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N16

open GrowthFragmentationArea GrowthFragmentationMartingales

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {n : ℕ}

/-- If `F i → M` in `L¹`, then the integrals of `H * F i` converge to that of `H * M` for every
bounded measurable `H`. -/
theorem tendsto_integral_mul_of_tendsto_l1 {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ι → Ω → ℝ} {M H : Ω → ℝ}
    (hFint : ∀ i, Integrable (F i) P) (hMint : Integrable M P)
    (hHmeas : AEStronglyMeasurable H P) (hHb : ∃ C, ∀ ω, |H ω| ≤ C)
    (hconv : Tendsto (fun i => ∫ ω, |F i ω - M ω| ∂P) l (𝓝 0)) :
    Tendsto (fun i => ∫ ω, H ω * F i ω ∂P) l (𝓝 (∫ ω, H ω * M ω ∂P)) := by
  obtain ⟨C₀, hC₀⟩ := hHb
  let C : ℝ := max C₀ 0
  have hHC : ∀ ω, |H ω| ≤ C := fun ω => (hC₀ ω).trans (le_max_left _ _)
  have hHnorm : ∀ᵐ ω ∂P, ‖H ω‖ ≤ C := by
    filter_upwards with ω
    simpa [Real.norm_eq_abs] using hHC ω
  have hHF (i : ι) : Integrable (fun ω => H ω * F i ω) P :=
    (hFint i).bdd_mul hHmeas hHnorm
  have hHM : Integrable (fun ω => H ω * M ω) P :=
    hMint.bdd_mul hHmeas hHnorm
  have hbound (i : ι) : |∫ ω, H ω * F i ω ∂P - ∫ ω, H ω * M ω ∂P| ≤
      C * ∫ ω, |F i ω - M ω| ∂P := by
    rw [← integral_sub (hHF i) hHM]
    have hfun : (fun ω => H ω * F i ω - H ω * M ω) =
        fun ω => H ω * (F i ω - M ω) := by
      funext ω
      ring
    rw [hfun]
    have hHFabs : Integrable (fun ω => ‖H ω‖ * |F i ω - M ω|) P := by
      have hHabs : AEStronglyMeasurable (fun ω => ‖H ω‖) P := hHmeas.norm
      have hHnorm' : ∀ᵐ ω ∂P, ‖‖H ω‖‖ ≤ C := by
        filter_upwards with ω
        simpa [Real.norm_eq_abs] using hHC ω
      exact ((hFint i).sub hMint).abs.bdd_mul hHabs hHnorm'
    calc
      |∫ ω, H ω * (F i ω - M ω) ∂P|
          ≤ ∫ ω, |H ω * (F i ω - M ω)| ∂P := abs_integral_le_integral_abs
      _ = ∫ ω, ‖H ω‖ * |F i ω - M ω| ∂P := by
          congr 1
          funext ω
          rw [Real.norm_eq_abs, abs_mul]
      _ ≤ ∫ ω, C * |F i ω - M ω| ∂P := by
          refine integral_mono hHFabs (((hFint i).sub hMint).abs.const_mul C) ?_
          intro ω
          exact mul_le_mul_of_nonneg_right (hHC ω) (abs_nonneg _)
      _ = C * ∫ ω, |F i ω - M ω| ∂P := integral_const_mul C _
  have hCconv : Tendsto (fun i => C * ∫ ω, |F i ω - M ω| ∂P) l (𝓝 0) := by
    have h := hconv.const_mul C
    simpa using h
  have habs : Tendsto (fun i => |∫ ω, H ω * F i ω ∂P - ∫ ω, H ω * M ω ∂P|) l (𝓝 0) :=
    squeeze_zero (fun i => abs_nonneg _) hbound hCconv
  have hzero : Tendsto (fun i => ∫ ω, H ω * F i ω ∂P - ∫ ω, H ω * M ω ∂P) l (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  have h := hzero.add_const (∫ ω, H ω * M ω ∂P)
  simpa [sub_add_cancel] using h

/-- The `L¹` convergence of the likelihood ratios `a(ℬ(n), r)/a(r)` to `𝓜⁺(n)` (Corollary 4.5
(i)). -/
theorem tendsto_integral_abs_sub_lik (h12 : Theorem1_2) (h41 : Theorem4_1)
    (h37 : Corollary3_7) (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) (n : ℕ) :
    Tendsto (fun r : ℝ => ∫ ω,
      |lik α ωm μ ξ ζ n r ω - upperMart α ωp ξ ζ n ω| ∂μ) atTop (𝓝 0) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let F : ℝ → Ω → ℝ := fun r ω =>
    if 0 < r then lik α ωm μ ξ ζ n r ω else upperMart α ωp ξ ζ n ω
  have hMint : Integrable (fun ω => upperMart α ωp ξ ζ n ω) μ :=
    (integrable_genMartingale_toReal (α := α) h hξ n).1
  have hFint : ∀ r : ℝ, Integrable (F r) μ := by
    intro r
    by_cases hr : 0 < r
    · have h := (integrable_lik (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ) (n := n) h41 h hξ hr).1
      simpa [F, hr] using h
    · simpa [F, hr, upperMart] using hMint
  have hF0 : ∀ r : ℝ, 0 ≤ᵐ[μ] F r := by
    intro r
    by_cases hr : 0 < r
    · filter_upwards with ω
      have h := @lik_nonneg c ωm ωp α Ω _ μ ξ ζ n h hξ inferInstance r ω
      simpa [F, hr] using h
    · filter_upwards with ω
      simp [F, hr, upperMart]
  have hFmean : ∀ r : ℝ, ∫ ω, F r ω ∂μ = 1 := by
    intro r
    by_cases hr : 0 < r
    · simp only [F, hr, ↓reduceIte]
      exact (integrable_lik (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ) (n := n)
        h41 h hξ hr).2
    · simp only [F, hr, ↓reduceIte, upperMart]
      exact (integrable_genMartingale_toReal (α := α) h hξ n).2
  have hMmean : ∫ ω, upperMart α ωp ξ ζ n ω ∂μ = 1 :=
    (integrable_genMartingale_toReal (α := α) h hξ n).2
  have hM0 : 0 ≤ᵐ[μ] fun ω => upperMart α ωp ξ ζ n ω :=
    Eventually.of_forall fun ω => ENNReal.toReal_nonneg
  have hlim : ∀ᵐ ω ∂μ, ∀ a : ℝ, a < upperMart α ωp ξ ζ n ω →
      ∀ᶠ r : ℝ in atTop, a ≤ F r ω := by
    filter_upwards [ae_eventually_le_lik (α := α) h12 h37 h hξ n] with ω hω
    intro a ha
    filter_upwards [hω a ha, eventually_gt_atTop (0 : ℝ)] with r hr hpos
    simpa [F, hpos] using hr
  have hconvF := tendsto_integral_abs_sub_of_liminf
    (P := μ) (l := atTop) (F := F)
    (M := fun ω => upperMart α ωp ξ ζ n ω)
    hMint hM0 hFint hF0 hFmean hMmean hlim
  refine hconvF.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simp [F, hr]

/-- The bounded-test-functional convergence (Corollary 4.5 (iii)). -/
theorem tendsto_integral_lik_mul (h12 : Theorem1_2) (h41 : Theorem4_1)
    (h37 : Corollary3_7) (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) (n : ℕ)
    {G : CellSys → ℝ} (hG : Measurable[sysGen n] G) (hGb : ∃ C, ∀ 𝒳, |G 𝒳| ≤ C) :
    Tendsto (fun r : ℝ => ∫ ω,
        G (cellSys α 1 (ξ ω) (ζ ω)) * lik α ωm μ ξ ζ n r ω ∂μ) atTop
      (𝓝 (∫ ω, G (cellSys α 1 (ξ ω) (ζ ω)) * upperMart α ωp ξ ζ n ω ∂μ)) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let X : Ω → CellSys := fun ω => cellSys α 1 (ξ ω) (ζ ω)
  let F : ℝ → Ω → ℝ := fun r ω =>
    if 0 < r then lik α ωm μ ξ ζ n r ω else upperMart α ωp ξ ζ n ω
  have hMint : Integrable (fun ω => upperMart α ωp ξ ζ n ω) μ :=
    (integrable_genMartingale_toReal (α := α) h hξ n).1
  have hFint : ∀ r : ℝ, Integrable (F r) μ := by
    intro r
    by_cases hr : 0 < r
    · have h := (integrable_lik (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ) (n := n) h41 h hξ hr).1
      simpa [F, hr] using h
    · simpa [F, hr, upperMart] using hMint
  have hconvF : Tendsto (fun r : ℝ => ∫ ω, |F r ω - upperMart α ωp ξ ζ n ω| ∂μ)
      atTop (𝓝 0) := by
    refine (tendsto_integral_abs_sub_lik (α := α) h12 h41 h37 h hξ n).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp [F, hr]
  have hHmeas : AEStronglyMeasurable (fun ω => G (X ω)) μ :=
    ((hG.comp (measurable_cellSys_generation hξ α n)).mono
      (N20.genFiltration_le hξ α 1 n) le_rfl).aestronglyMeasurable
  have hHb : ∃ C, ∀ ω, |G (X ω)| ≤ C := by
    obtain ⟨C, hC⟩ := hGb
    exact ⟨C, fun ω => hC (X ω)⟩
  have hconv := tendsto_integral_mul_of_tendsto_l1
    (P := μ) (F := F) (M := fun ω => upperMart α ωp ξ ζ n ω)
    (H := fun ω => G (X ω)) hFint hMint hHmeas hHb hconvF
  refine hconv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simp [F, X, hr]

/-- The Fatou inequality (Corollary 4.5 (iv)) for `𝒢(n)`-measurable nonnegative functionals. -/
theorem lintegral_le_liminf_K (h12 : Theorem1_2) (h41 : Theorem4_1)
    (h37 : Corollary3_7) (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    (K : ℝ → Measure CellSys) (hK : IsAreaConditioning α ωm μ ξ ζ K) (n : ℕ) :
    ∀ G : CellSys → ℝ≥0∞, Measurable[sysGen n] G →
      ∫⁻ ω, G (cellSys α 1 (ξ ω) (ζ ω)) *
          ENNReal.ofReal (upperMart α ωp ξ ζ n ω) ∂μ ≤
        liminf (fun r : ℝ => ∫⁻ 𝒳, G 𝒳 ∂K r) atTop := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  intro G hG
  let X : Ω → CellSys := fun ω => cellSys α 1 (ξ ω) (ζ ω)
  let M : Ω → ℝ := fun ω => upperMart α ωp ξ ζ n ω
  let F : ℝ → Ω → ℝ := fun r ω =>
    if 0 < r then lik α ωm μ ξ ζ n r ω else M ω
  have hMint : Integrable M μ := (integrable_genMartingale_toReal (α := α) h hξ n).1
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω => ENNReal.toReal_nonneg
  have hFint : ∀ r : ℝ, Integrable (F r) μ := by
    intro r
    by_cases hr : 0 < r
    · have h := (integrable_lik (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ) (n := n) h41 h hξ hr).1
      simpa [F, hr] using h
    · simpa [F, hr, M, upperMart] using hMint
  have hconvF : Tendsto (fun r : ℝ => ∫ ω, |F r ω - M ω| ∂μ) atTop (𝓝 0) := by
    refine (tendsto_integral_abs_sub_lik (α := α) h12 h41 h37 h hξ n).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp [F, M, hr]
  have hMmeas : Measurable M := by
    dsimp [M, upperMart]
    exact (N26.measurable_genSum hξ α 1 ωp (n + 1)).ennreal_toReal
  let d : ℕ → CellSys → ℝ := fun N 𝒳 =>
    (min (G 𝒳) (ENNReal.ofReal (N : ℝ))).toReal
  have hd_sys (N : ℕ) : Measurable[sysGen n] (d N) :=
    (hG.min measurable_const).ennreal_toReal
  have hd_meas_K (N : ℕ) : Measurable (d N) :=
    (hd_sys N).mono (measurableSet_sysGen_le n) le_rfl
  have hd_meas (N : ℕ) : Measurable (fun ω => d N (X ω)) :=
    ((hd_sys N).comp (measurable_cellSys_generation hξ α n)).mono
      (N20.genFiltration_le hξ α 1 n) le_rfl
  have hd_nonneg (N : ℕ) (𝒳 : CellSys) : 0 ≤ d N 𝒳 := ENNReal.toReal_nonneg
  have hd_le (N : ℕ) (𝒳 : CellSys) : d N 𝒳 ≤ (N : ℝ) := by
    dsimp [d]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (min_le_right (G 𝒳) (ENNReal.ofReal (N : ℝ)))
    simpa [ENNReal.toReal_ofReal (Nat.cast_nonneg N)] using h
  have hd_ofReal (N : ℕ) (𝒳 : CellSys) :
      ENNReal.ofReal (d N 𝒳) = min (G 𝒳) (ENNReal.ofReal (N : ℝ)) := by
    dsimp [d]
    exact ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
  have hreal_conv (N : ℕ) :
      Tendsto (fun r : ℝ => ∫ ω, d N (X ω) * F r ω ∂μ) atTop
        (𝓝 (∫ ω, d N (X ω) * M ω ∂μ)) := by
    refine tendsto_integral_mul_of_tendsto_l1 (P := μ) (F := F) (M := M)
      (H := fun ω => d N (X ω)) hFint hMint
      (hd_meas N).aestronglyMeasurable ?_ hconvF
    exact ⟨(N : ℝ), fun ω => by
      rw [abs_of_nonneg (hd_nonneg N (X ω))]
      exact hd_le N (X ω)⟩
  have hfN_lim (N : ℕ) :
      ENNReal.ofReal (∫ ω, d N (X ω) * M ω ∂μ) ≤
        liminf (fun r : ℝ => ∫⁻ 𝒳, G 𝒳 ∂K r) atTop := by
    have hfN_eq : (fun r : ℝ => ∫⁻ 𝒳, ENNReal.ofReal (d N 𝒳) ∂K r) =ᶠ[atTop]
        (fun r : ℝ => ENNReal.ofReal (∫ ω, d N (X ω) * F r ω ∂μ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      let : IsProbabilityMeasure (K r) := (hK r hr).1
      have hd_int_K : Integrable (d N) (K r) := by
        refine Integrable.of_bound (hd_meas_K N).aestronglyMeasurable (N : ℝ) ?_
        filter_upwards with 𝒳
        rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg N 𝒳)]
        exact hd_le N 𝒳
      have hof := ofReal_integral_eq_lintegral_ofReal hd_int_K
        (ae_of_all _ fun 𝒳 => hd_nonneg N 𝒳)
      rw [← hof]
      congr 1
      have hGint := integral_G_KR_eq (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ) (n := n)
        h41 h hξ K hK hr (G := d N) (hd_sys N)
        ⟨(N : ℝ), fun 𝒳 => by
          rw [abs_of_nonneg (hd_nonneg N 𝒳)]
          exact hd_le N 𝒳⟩
      rw [hGint]
      congr 1
      funext ω
      simp [X, F, hr]
    have hfN_tendsto : Tendsto
        (fun r : ℝ => ∫⁻ 𝒳, ENNReal.ofReal (d N 𝒳) ∂K r) atTop
        (𝓝 (ENNReal.ofReal (∫ ω, d N (X ω) * M ω ∂μ))) :=
      (ENNReal.tendsto_ofReal (hreal_conv N)).congr' hfN_eq.symm
    rw [← hfN_tendsto.liminf_eq]
    refine Filter.liminf_le_liminf (Eventually.of_forall fun r => ?_)
    refine lintegral_mono fun 𝒳 => ?_
    rw [hd_ofReal N 𝒳]
    exact min_le_left _ _
  let fN : ℕ → Ω → ℝ≥0∞ := fun N ω =>
    ENNReal.ofReal (d N (X ω)) * ENNReal.ofReal (M ω)
  have hfN_meas (N : ℕ) : Measurable (fN N) := by
    exact (ENNReal.measurable_ofReal.comp (hd_meas N)).mul
      (ENNReal.measurable_ofReal.comp hMmeas)
  have hfN_mono : Monotone fN := by
    intro m k hmk ω
    refine mul_le_mul_left ?_ _
    apply ENNReal.ofReal_le_ofReal
    dsimp [d]
    exact ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _))
      (min_le_min_left _ (ENNReal.ofReal_le_ofReal (by exact_mod_cast hmk)))
  have hmin_sup : ∀ ω : Ω,
      (⨆ N : ℕ, min (G (X ω)) (ENNReal.ofReal (N : ℝ))) = G (X ω) := by
    intro ω
    apply le_antisymm
    · exact iSup_le fun N => min_le_left _ _
    · by_cases htop : G (X ω) = ⊤
      · rw [htop]
        have hsupN : (⨆ N : ℕ, ENNReal.ofReal (N : ℝ)) = ⊤ := by
          simpa using (ENNReal.iSup_natCast : (⨆ N : ℕ, (N : ℝ≥0∞)) = ⊤)
        have hmin_eq : (fun N : ℕ => min (⊤ : ℝ≥0∞) (ENNReal.ofReal (N : ℝ))) =
            fun N : ℕ => ENNReal.ofReal (N : ℝ) := by
          funext N
          exact min_eq_right le_top
        rw [hmin_eq]
        exact hsupN.symm.le
      · obtain ⟨N, hN⟩ := exists_nat_gt (G (X ω)).toReal
        have hfin : G (X ω) = ENNReal.ofReal (G (X ω)).toReal :=
          (ENNReal.ofReal_toReal htop).symm
        have hleN : G (X ω) ≤ ENNReal.ofReal (N : ℝ) := by
          rw [hfin]
          exact ENNReal.ofReal_le_ofReal hN.le
        calc
          G (X ω) = min (G (X ω)) (ENNReal.ofReal (N : ℝ)) := (min_eq_left hleN).symm
          _ ≤ ⨆ M : ℕ, min (G (X ω)) (ENNReal.ofReal (M : ℝ)) :=
            le_iSup (fun M : ℕ => min (G (X ω)) (ENNReal.ofReal (M : ℝ))) N
  have hfN_sup : ∀ ω : Ω, (⨆ N, fN N ω) = G (X ω) * ENNReal.ofReal (M ω) := by
    intro ω
    have hpt : ∀ N : ℕ, fN N ω =
        min (G (X ω)) (ENNReal.ofReal (N : ℝ)) * ENNReal.ofReal (M ω) := by
      intro N
      dsimp [fN]
      rw [hd_ofReal N (X ω)]
    simp_rw [hpt]
    rw [← ENNReal.iSup_mul, hmin_sup ω]
  have hlintegral_sup :
      ∫⁻ ω, G (X ω) * ENNReal.ofReal (M ω) ∂μ =
        ⨆ N, ∫⁻ ω, fN N ω ∂μ := by
    calc
      ∫⁻ ω, G (X ω) * ENNReal.ofReal (M ω) ∂μ
          = ∫⁻ ω, ⨆ N, fN N ω ∂μ := by
            refine lintegral_congr fun ω => ?_
            exact (hfN_sup ω).symm
      _ = ⨆ N, ∫⁻ ω, fN N ω ∂μ := lintegral_iSup hfN_meas hfN_mono
  rw [hlintegral_sup]
  refine iSup_le fun N => ?_
  have hfN_int : Integrable (fun ω => d N (X ω) * M ω) μ := by
    have hHmeas : AEStronglyMeasurable (fun ω => d N (X ω)) μ :=
      (hd_meas N).aestronglyMeasurable
    have hHnorm : ∀ᵐ ω ∂μ, ‖d N (X ω)‖ ≤ (N : ℝ) := by
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg N (X ω))]
      exact hd_le N (X ω)
    exact hMint.bdd_mul hHmeas hHnorm
  have hfN_eq_lintegral :
      ∫⁻ ω, fN N ω ∂μ = ENNReal.ofReal (∫ ω, d N (X ω) * M ω ∂μ) := by
    have hpt : ∀ ω : Ω, fN N ω = ENNReal.ofReal (d N (X ω) * M ω) := by
      intro ω
      dsimp [fN]
      rw [← ENNReal.ofReal_mul (hd_nonneg N (X ω))]
    simp_rw [hpt]
    exact (ofReal_integral_eq_lintegral_ofReal hfN_int
      (ae_of_all _ fun ω => mul_nonneg (hd_nonneg N (X ω)) (hM0 ω))).symm
  rw [hfN_eq_lintegral]
  exact hfN_lim N

end GrowthFragmentationArea.N16
