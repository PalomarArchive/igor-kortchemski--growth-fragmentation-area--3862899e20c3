/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N14.Measurability
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Node N14: disintegration of the law of the cell system with respect to its area

We prove Corollary 4.2's disintegration identity for every family `K` satisfying
`IsAreaConditioning`. The indicator identity for `sysGen n`-measurable sets is the conditional
density identity `lintegral_indicator_area_eq`; extending to all measurable sets uses uniqueness
of finite measures on the π-system `⋃ₙ sysGen n`, and then monotone convergence and
`Measurable.ennreal_induction` give the general statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N14

open GrowthFragmentationMartingales
open GrowthFragmentationArea.N13
open N6 N20 N26

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The density `a` of the intrinsic area integrates to `1`. -/
private lemma lintegral_areaDensity_eq_one (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) :
    ∫⁻ r : ℝ, ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume = 1 := by
  obtain ⟨hProb, hArea, _hzero, _hcont, _⟩ :=
    theorem1_1_proof c ωm ωp α h Ω μ ξ ζ hξ
  have hν_univ : areaLaw α ωm μ ξ ζ Set.univ = 1 := hProb.measure_univ
  have h := congrArg (fun ν : Measure ℝ => ν (Set.univ : Set ℝ)) hArea
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h.symm.trans hν_univ

/-- The density `a` integrates to `1` over `(0, ∞)`. -/
private lemma lintegral_areaDensity_Ioi_eq_one (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume = 1 := by
  obtain ⟨_, _, hzero, _, _⟩ := theorem1_1_proof c ωm ωp α h Ω μ ξ ζ hξ
  have hcompl : ∫⁻ r in (Ioi (0 : ℝ))ᶜ, ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.compl)] with r hr
    have hr0 : r ≤ 0 := by simpa using hr
    simp [hzero r hr0]
  have hsplit := lintegral_add_compl (μ := volume) (s := Ioi (0 : ℝ))
    (fun r : ℝ => ENNReal.ofReal (areaDensity α ωm μ ξ ζ r)) measurableSet_Ioi
  rw [hcompl, add_zero] at hsplit
  rw [hsplit]
  exact lintegral_areaDensity_eq_one (α := α) (ωm := ωm) h hξ

/-- `⨆ n, a ⊓ n = a` in `ℝ≥0∞`. -/
private lemma iSup_inf_natCast (a : ℝ≥0∞) : (⨆ n : ℕ, a ⊓ (n : ℝ≥0∞)) = a := by
  refine le_antisymm (iSup_le fun n => inf_le_left) ?_
  by_cases htop : a = ∞
  · rw [htop]
    have : (fun n : ℕ => (∞ : ℝ≥0∞) ⊓ (n : ℝ≥0∞)) = fun n : ℕ => (n : ℝ≥0∞) := by
      funext n
      simp
    rw [this, ENNReal.iSup_natCast]
  · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt htop
    exact (le_inf le_rfl hn.le).trans (le_iSup_of_le n le_rfl)

/-- The indicator identity for bounded measurable `f` and arbitrary measurable sets `B`. -/
private lemma indicator_disintegration_bounded (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) {K : ℝ → Measure CellSys}
    (hK : IsAreaConditioning α ωm μ ξ ζ K)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {C : ℝ}
    (hfC : ∀ r, f r ≤ ENNReal.ofReal C) :
    ∀ B : Set CellSys, MeasurableSet B →
      ∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) (cellSys α 1 (ξ ω) (ζ ω)) *
          f (area α 1 ωm (ξ ω) (ζ ω)) ∂μ =
        ∫⁻ r in Ioi (0 : ℝ), K r B * f r *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume := by
  classical
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let X (ω : Ω) := cellSys α 1 (ξ ω) (ζ ω)
  let A (ω : Ω) := area α 1 ωm (ξ ω) (ζ ω)
  have hXae : AEMeasurable X μ := h.aemeasurable_cellSys hξ α
  let g : Ω → CellSys := hXae.mk X
  have hg : Measurable g := hXae.measurable_mk
  have hXg : X =ᵐ[μ] g := hXae.ae_eq_mk
  let ν₁ : Measure CellSys := (μ.withDensity (fun ω => f (A ω))).map g
  let κ : Kernel (Ioi (0 : ℝ)) CellSys :=
    { toFun := fun r => K r.1
      measurable' := Measure.measurable_of_measurable_coe _ (fun s hs =>
        measurable_apply_of_isAreaConditioning (α := α) (ωm := ωm) h hξ hK s hs) }
  let ρ : Measure (Ioi (0 : ℝ)) :=
    (volume.comap (Subtype.val : Ioi (0 : ℝ) → ℝ)).withDensity
      (fun r : Ioi (0 : ℝ) => f r.1 * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r.1))
  let ν₂ : Measure CellSys := Measure.bind ρ κ
  have hν₁_apply (B : Set CellSys) (hB : MeasurableSet B) :
      ν₁ B = ∫⁻ ω in g ⁻¹' B, f (A ω) ∂μ := by
    unfold ν₁
    rw [Measure.map_apply hg hB, withDensity_apply' _ _]
  have hν₂_apply (B : Set CellSys) (hB : MeasurableSet B) :
      ν₂ B = ∫⁻ r in Ioi (0 : ℝ), K r B * f r *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume := by
    unfold ν₂
    rw [Measure.bind_apply hB κ.aemeasurable]
    unfold ρ
    have hdens : Measurable fun r : Ioi (0 : ℝ) =>
        f r.1 * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r.1) :=
      (hf.comp measurable_subtype_coe).mul
        ((measurable_areaDensity μ α ωm ξ ζ).comp measurable_subtype_coe).ennreal_ofReal
    have hκB : Measurable fun r : Ioi (0 : ℝ) => κ r B :=
      (Measure.measurable_coe hB).comp κ.measurable
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens hκB]
    rw [← lintegral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    simp [κ]
    ring
  have hν₁_fin : IsFiniteMeasure ν₁ := by
    refine ⟨?_⟩
    rw [hν₁_apply Set.univ MeasurableSet.univ, preimage_univ]
    rw [Measure.restrict_univ]
    calc
      ∫⁻ ω, f (A ω) ∂μ ≤ ∫⁻ _ω, ENNReal.ofReal C ∂μ :=
        lintegral_mono fun ω => hfC (A ω)
      _ = ENNReal.ofReal C * μ Set.univ := by rw [lintegral_const]
      _ = ENNReal.ofReal C := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  have hν₂_fin : IsFiniteMeasure ν₂ := by
    refine ⟨?_⟩
    rw [hν₂_apply Set.univ MeasurableSet.univ]
    calc
      ∫⁻ r in Ioi (0 : ℝ), K r Set.univ * f r *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume
          ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal C *
              ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
            have huniv : K r Set.univ = 1 := (hK r hr).1.measure_univ
            rw [huniv, one_mul]
            exact mul_le_mul_left (hfC r) _
      _ = ENNReal.ofReal C := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_areaDensity_Ioi_eq_one (α := α) (ωm := ωm) h hξ, mul_one]
      _ < ∞ := ENNReal.ofReal_lt_top
  have hind_g (B : Set CellSys) (hB : MeasurableSet B) :
      ∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) (g ω) * f (A ω) ∂μ =
        ∫⁻ ω in g ⁻¹' B, f (A ω) ∂μ := by
    rw [← lintegral_indicator (hg hB) (fun ω => f (A ω))]
    apply lintegral_congr
    intro ω
    by_cases hω : g ω ∈ B <;> simp [Set.indicator, hω]
  have hbasic : ∀ B : Set CellSys, (∃ n, MeasurableSet[sysGen n] B) → ν₁ B = ν₂ B := by
    rintro B ⟨n, hB⟩
    have hBamb : MeasurableSet B := measurableSet_sysGen_le n B hB
    have hpre_g : MeasurableSet (g ⁻¹' B) := hg hBamb
    have hpre_Xg : g ⁻¹' B =ᵐ[μ] X ⁻¹' B := by
      filter_upwards [hXg] with ω hω
      simp [hω]
    have hleft : ν₁ B =
        ∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) * f (A ω) ∂μ := by
      rw [hν₁_apply B hBamb]
      rw [← hind_g B hBamb]
      refine lintegral_congr_ae ?_
      filter_upwards [hXg] with ω hω
      simp [hω]
    rw [hleft, hν₂_apply B hBamb]
    have hpre_X : MeasurableSet (X ⁻¹' B) := by
      rw [← preimage_cellSysMod_eq (α := α) (ξ := ξ) (ζ := ζ) hB]
      exact (measurable_cellSysMod_ambient (α := α) hξ n).mono
        (genFiltration_le hξ α 1 n) le_rfl hBamb
    have hright : ∫⁻ r in Ioi (0 : ℝ), K r B * f r *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume =
        ∫⁻ r in Ioi (0 : ℝ), f r *
          (∫⁻ ω in X ⁻¹' B, ENNReal.ofReal (weightedDensity α ωm μ ξ ζ
            (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) r) ∂μ) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hapos : 0 < areaDensity α ωm μ ξ ζ r :=
        (h41 c ωm ωp α h Ω μ ξ ζ hξ r hr).2
      have hformula := (hK r hr).2 n B hB
      have hcancel : ENNReal.ofReal (1 / areaDensity α ωm μ ξ ζ r) *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        rw [one_div_mul_cancel hapos.ne', ENNReal.ofReal_one]
      calc
        K r B * f r * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r)
            = (ENNReal.ofReal (1 / areaDensity α ωm μ ξ ζ r) *
                ∫⁻ ω in X ⁻¹' B, ENNReal.ofReal (weightedDensity α ωm μ ξ ζ
                  (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) r) ∂μ) *
                f r * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) := by rw [hformula]
        _ = (ENNReal.ofReal (1 / areaDensity α ωm μ ξ ζ r) *
                ENNReal.ofReal (areaDensity α ωm μ ξ ζ r)) *
                (f r * ∫⁻ ω in X ⁻¹' B, ENNReal.ofReal (weightedDensity α ωm μ ξ ζ
                  (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) r) ∂μ) := by ring
        _ = f r * ∫⁻ ω in X ⁻¹' B, ENNReal.ofReal (weightedDensity α ωm μ ξ ζ
              (birthMasses n (cellSys α 1 (ξ ω) (ζ ω))) r) ∂μ := by rw [hcancel, one_mul]
    rw [hright]
    have hGgen : MeasurableSet[genFiltration α 1 ξ ζ n] (X ⁻¹' B) := by
      rw [← preimage_cellSysMod_eq (α := α) (ξ := ξ) (ζ := ζ) hB]
      exact (measurable_cellSysMod (α := α) hξ n) hB
    have hcv := lintegral_indicator_area_eq (α := α) (ωm := ωm) h hξ n
      (G := X ⁻¹' B) hGgen hf
    rw [← hcv]
    -- ∫⁻ in X⁻¹'B f(A) = ∫⁻ B.indicator 1 (X ω) * f(A)
    have hconv : ∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) * f (A ω) ∂μ =
        ∫⁻ ω in X ⁻¹' B, f (A ω) ∂μ := by
      rw [← lintegral_indicator hpre_X (fun ω => f (A ω))]
      apply lintegral_congr
      intro ω
      by_cases hω : X ω ∈ B <;> simp [Set.indicator, hω]
    exact hconv
  have hgen := generateFrom_sysGen_union.symm
  have hpi : IsPiSystem {B : Set CellSys | ∃ n, MeasurableSet[sysGen n] B} := by
    rintro B ⟨n, hn⟩ C ⟨m, hm⟩ _
    refine ⟨max n m, ?_⟩
    exact (sysGen_mono (le_max_left n m)) B hn |>.inter
      ((sysGen_mono (le_max_right n m)) C hm)
  have h_eq : ν₁ = ν₂ := by
    refine @ext_of_generate_finite CellSys _ ν₁ ν₂
      {B : Set CellSys | ∃ n, MeasurableSet[sysGen n] B} hgen hpi hν₁_fin ?_ ?_
    · exact fun B hB => hbasic B hB
    · exact hbasic Set.univ ⟨0, MeasurableSet.univ⟩
  intro B hB
  have hpre_g : MeasurableSet (g ⁻¹' B) := hg hB
  -- LHS = ν₁ B
  have hL : ∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) * f (A ω) ∂μ = ν₁ B := by
    rw [hν₁_apply B hB, ← hind_g B hB]
    refine lintegral_congr_ae ?_
    filter_upwards [hXg] with ω hω
    simp [hω]
  rw [hL, h_eq]
  exact hν₂_apply B hB

/-- The indicator identity for arbitrary measurable `f`. -/
private lemma indicator_disintegration (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) {K : ℝ → Measure CellSys}
    (hK : IsAreaConditioning α ωm μ ξ ζ K)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∀ B : Set CellSys, MeasurableSet B →
      ∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) (cellSys α 1 (ξ ω) (ζ ω)) *
          f (area α 1 ωm (ξ ω) (ζ ω)) ∂μ =
        ∫⁻ r in Ioi (0 : ℝ), K r B * f r *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume := by
  classical
  let X (ω : Ω) := cellSys α 1 (ξ ω) (ζ ω)
  let A (ω : Ω) := area α 1 ωm (ξ ω) (ζ ω)
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n r => f r ⊓ (n : ℝ≥0∞)
  have hfn_meas (n : ℕ) : Measurable (fn n) := hf.min measurable_const
  have hfn_bound (n : ℕ) (r : ℝ) : fn n r ≤ ENNReal.ofReal (n : ℝ) := by
    simp [fn]
  have hbounded (n : ℕ) (B : Set CellSys) (hB : MeasurableSet B) :=
    indicator_disintegration_bounded (α := α) (ωm := ωm) h41 h hξ hK
      (hfn_meas n) (hfn_bound n) B hB
  have hfn_mono : Monotone fn := fun m n hmn r => inf_le_inf_left _ (Nat.cast_le.mpr hmn)
  have hXae : AEMeasurable X μ := h.aemeasurable_cellSys hξ α
  intro B hB
  have hmeas_ind : AEMeasurable (fun ω => B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω)) μ :=
    (measurable_const.indicator hB).comp_aemeasurable hXae
  have hLHS : (∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) * f (A ω) ∂μ) =
      ⨆ n, ∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) * fn n (A ω) ∂μ := by
    have hmeas_n (n : ℕ) : AEMeasurable
        (fun ω => B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) * fn n (A ω)) μ :=
      hmeas_ind.mul (((hfn_meas n).comp (measurable_area hξ)).aemeasurable)
    have hpoint : (fun ω => B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) * f (A ω)) =
        fun ω => ⨆ n, (B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) * fn n (A ω)) := by
      funext ω
      rw [← ENNReal.mul_iSup]
      congr 1
      exact (iSup_inf_natCast (f (A ω))).symm
    rw [hpoint]
    exact lintegral_iSup' hmeas_n (ae_of_all _ fun ω m n hmn =>
      mul_le_mul_right (hfn_mono hmn (A ω)) _)
  have hRHS : (∫⁻ r in Ioi (0 : ℝ), K r B * f r *
        ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume) =
      ⨆ n, ∫⁻ r in Ioi (0 : ℝ), K r B * fn n r *
        ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume := by
    rw [← lintegral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
    have hmeas_a : Measurable fun r : Ioi (0 : ℝ) => areaDensity α ωm μ ξ ζ r.1 :=
      (measurable_areaDensity μ α ωm ξ ζ).comp measurable_subtype_coe
    have hmeas_K : Measurable fun r : Ioi (0 : ℝ) => K r.1 B :=
      measurable_apply_of_isAreaConditioning (α := α) (ωm := ωm) h hξ hK B hB
    have hmeas_n (n : ℕ) : Measurable fun r : Ioi (0 : ℝ) =>
        K r.1 B * fn n r.1 * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r.1) :=
      (hmeas_K.mul ((hfn_meas n).comp measurable_subtype_coe)).mul
        hmeas_a.ennreal_ofReal
    have hpoint : (fun r : Ioi (0 : ℝ) => K r.1 B * f r.1 *
        ENNReal.ofReal (areaDensity α ωm μ ξ ζ r.1)) =
        fun r : Ioi (0 : ℝ) => ⨆ n, K r.1 B * fn n r.1 *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r.1) := by
      funext r
      have hf : f r.1 = ⨆ n, fn n r.1 := (iSup_inf_natCast (f r.1)).symm
      rw [hf, ENNReal.mul_iSup, ENNReal.iSup_mul]
    rw [hpoint]
    rw [lintegral_iSup hmeas_n (fun m n hmn r =>
      mul_le_mul_left (mul_le_mul_right (hfn_mono hmn r.1) (K r.1 B))
        (ENNReal.ofReal (areaDensity α ωm μ ξ ζ r.1)))]
    congr 1
    funext n
    exact lintegral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun r : ℝ => K r B * fn n r * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r))
  rw [hLHS, hRHS]
  exact iSup_congr fun n => hbounded n B hB

/-- Disintegration of the law of the cell system with respect to its intrinsic area. -/
theorem disintegration_of_isAreaConditioning (h41 : Theorem4_1) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) {K : ℝ → Measure CellSys}
    (hK : IsAreaConditioning α ωm μ ξ ζ K)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) {G : CellSys → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (cellSys α 1 (ξ ω) (ζ ω)) * f (area α 1 ωm (ξ ω) (ζ ω)) ∂μ =
      ∫⁻ r in Ioi (0 : ℝ), (∫⁻ 𝒳, G 𝒳 ∂K r) * f r *
        ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume := by
  classical
  let X (ω : Ω) := cellSys α 1 (ξ ω) (ζ ω)
  let A (ω : Ω) := area α 1 ωm (ξ ω) (ζ ω)
  have hXae : AEMeasurable X μ := h.aemeasurable_cellSys hξ α
  let κ : Kernel (Ioi (0 : ℝ)) CellSys :=
    { toFun := fun r => K r.1
      measurable' := Measure.measurable_of_measurable_coe _ (fun s hs =>
        measurable_apply_of_isAreaConditioning (α := α) (ωm := ωm) h hξ hK s hs) }
  refine Measurable.ennreal_induction
    (motive := fun G => ∫⁻ ω, G (X ω) * f (A ω) ∂μ =
      ∫⁻ r in Ioi (0 : ℝ), (∫⁻ 𝒳, G 𝒳 ∂K r) * f r *
        ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume) ?_ ?_ ?_ hG
  · -- indicators
    intro c B hB
    have hL : ∫⁻ ω, (Set.indicator B (fun _ => c)) (X ω) * f (A ω) ∂μ =
        c * ∫⁻ ω, B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) * f (A ω) ∂μ := by
      have hpoint : (fun ω => (Set.indicator B (fun _ => c)) (X ω) * f (A ω)) =
          fun ω => c * (B.indicator (fun _ => (1 : ℝ≥0∞)) (X ω) * f (A ω)) := by
        funext ω
        by_cases hω : X ω ∈ B <;> simp [Set.indicator, hω]
      rw [hpoint]
      exact lintegral_const_mul'' c
        (((measurable_const.indicator hB).comp_aemeasurable hXae).mul
          ((hf.comp (measurable_area hξ)).aemeasurable))
    have hR : ∫⁻ r in Ioi (0 : ℝ), (∫⁻ 𝒳, (Set.indicator B (fun _ => c)) 𝒳 ∂K r) * f r *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume =
        c * ∫⁻ r in Ioi (0 : ℝ), K r B * f r *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume := by
      have hpoint : ∀ r : ℝ, 0 < r →
          (∫⁻ 𝒳, (Set.indicator B (fun _ => c)) 𝒳 ∂K r) * f r *
            ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) =
          c * (K r B * f r * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r)) := by
        intro r hr
        have hinner : (∫⁻ 𝒳, (Set.indicator B (fun _ => c)) 𝒳 ∂K r) = c * K r B := by
          rw [show (fun 𝒳 => (Set.indicator B (fun _ => c)) 𝒳) = B.indicator (fun _ => c) from rfl]
          rw [lintegral_indicator hB]
          rw [setLIntegral_const, mul_comm]
        rw [hinner]
        ring
      calc
        ∫⁻ r in Ioi (0 : ℝ), (∫⁻ 𝒳, (Set.indicator B (fun _ => c)) 𝒳 ∂K r) * f r *
            ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume
            = ∫⁻ r in Ioi (0 : ℝ), c * (K r B * f r *
                ENNReal.ofReal (areaDensity α ωm μ ξ ζ r)) ∂volume := by
              refine lintegral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
              exact hpoint r hr
        _ = c * ∫⁻ r in Ioi (0 : ℝ), K r B * f r *
              ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume := by
              rw [← lintegral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
              have hmeasK : Measurable fun r : Ioi (0 : ℝ) => K r.1 B :=
                measurable_apply_of_isAreaConditioning (α := α) (ωm := ωm) h hξ hK B hB
              have hmeas_a : Measurable fun r : Ioi (0 : ℝ) => areaDensity α ωm μ ξ ζ r.1 :=
                (measurable_areaDensity μ α ωm ξ ζ).comp measurable_subtype_coe
              have hmeas : Measurable fun r : Ioi (0 : ℝ) => K r.1 B * f r.1 *
                  ENNReal.ofReal (areaDensity α ωm μ ξ ζ r.1) :=
                (hmeasK.mul (hf.comp measurable_subtype_coe)).mul hmeas_a.ennreal_ofReal
              rw [lintegral_const_mul'' c hmeas.aemeasurable]
              congr 1
              exact lintegral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
                (fun r => K r B * f r * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r))
    rw [hL, hR, indicator_disintegration (α := α) (ωm := ωm) h41 h hξ hK hf B hB]
  · -- sums
    intro f₁ f₂ _ hf₁ hf₂ ih₁ ih₂
    simp only [Pi.add_apply]
    have hL : ∫⁻ ω, (f₁ (X ω) + f₂ (X ω)) * f (A ω) ∂μ =
        ∫⁻ ω, f₁ (X ω) * f (A ω) ∂μ + ∫⁻ ω, f₂ (X ω) * f (A ω) ∂μ := by
      have hpoint : (fun ω => (f₁ (X ω) + f₂ (X ω)) * f (A ω)) =
          fun ω => f₁ (X ω) * f (A ω) + f₂ (X ω) * f (A ω) := by
        funext ω
        ring
      rw [hpoint, lintegral_add_left' (f := fun ω => f₁ (X ω) * f (A ω))
        (g := fun ω => f₂ (X ω) * f (A ω))
        ((hf₁.comp_aemeasurable hXae).mul ((hf.comp (measurable_area hξ)).aemeasurable))]
    have hR : ∫⁻ r in Ioi (0 : ℝ), (∫⁻ 𝒳, (f₁ 𝒳 + f₂ 𝒳) ∂K r) * f r *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume =
        ∫⁻ r in Ioi (0 : ℝ), (∫⁻ 𝒳, f₁ 𝒳 ∂K r) * f r *
            ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume +
          ∫⁻ r in Ioi (0 : ℝ), (∫⁻ 𝒳, f₂ 𝒳 ∂K r) * f r *
            ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume := by
      have hinner : ∀ r : ℝ, (∫⁻ 𝒳, (f₁ 𝒳 + f₂ 𝒳) ∂K r) =
          (∫⁻ 𝒳, f₁ 𝒳 ∂K r) + (∫⁻ 𝒳, f₂ 𝒳 ∂K r) := by
        intro r
        rw [lintegral_add_left hf₁]
      have hpoint : ∀ r : ℝ,
          (∫⁻ 𝒳, (f₁ 𝒳 + f₂ 𝒳) ∂K r) * f r *
            ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) =
          (∫⁻ 𝒳, f₁ 𝒳 ∂K r) * f r * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) +
            (∫⁻ 𝒳, f₂ 𝒳 ∂K r) * f r * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) := by
        intro r
        rw [hinner r, add_mul, add_mul]
      rw [lintegral_congr_ae (ae_of_all _ hpoint)]
      rw [← lintegral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
      have hmeas_a : Measurable fun r : Ioi (0 : ℝ) => areaDensity α ωm μ ξ ζ r.1 :=
        (measurable_areaDensity μ α ωm ξ ζ).comp measurable_subtype_coe
      have hmeas1 : Measurable fun r : Ioi (0 : ℝ) =>
          (∫⁻ 𝒳, f₁ 𝒳 ∂K r.1) * f r.1 * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r.1) :=
        (((Measure.measurable_lintegral hf₁).comp κ.measurable).mul
          (hf.comp measurable_subtype_coe)).mul hmeas_a.ennreal_ofReal
      rw [lintegral_add_left' hmeas1.aemeasurable]
      congr 1
      · exact lintegral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
          (fun r : ℝ => (∫⁻ 𝒳, f₁ 𝒳 ∂K r) * f r * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r))
      · exact lintegral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
          (fun r : ℝ => (∫⁻ 𝒳, f₂ 𝒳 ∂K r) * f r * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r))
    rw [hL, hR, ih₁, ih₂]
  · -- suprema
    intro fseq hfseq hfmeas ih
    have hL : ∫⁻ ω, (⨆ n, fseq n (X ω)) * f (A ω) ∂μ =
        ⨆ n, ∫⁻ ω, fseq n (X ω) * f (A ω) ∂μ := by
      have hmeas_n (n : ℕ) : AEMeasurable (fun ω => fseq n (X ω) * f (A ω)) μ :=
        ((hfseq n).comp_aemeasurable hXae).mul
          ((hf.comp (measurable_area hξ)).aemeasurable)
      have hpoint : (fun ω => (⨆ n, fseq n (X ω)) * f (A ω)) =
          fun ω => ⨆ n, fseq n (X ω) * f (A ω) := by
        funext ω
        rw [ENNReal.iSup_mul]
      rw [hpoint]
      exact lintegral_iSup' hmeas_n (ae_of_all _ fun ω m n hmn =>
        mul_le_mul_left (hfmeas hmn (X ω)) _)
    have hR : ∫⁻ r in Ioi (0 : ℝ), (∫⁻ 𝒳, (⨆ n, fseq n 𝒳) ∂K r) * f r *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume =
        ⨆ n, ∫⁻ r in Ioi (0 : ℝ), (∫⁻ 𝒳, fseq n 𝒳 ∂K r) * f r *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r) ∂volume := by
      rw [← lintegral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
      have hmeas_a : Measurable fun r : Ioi (0 : ℝ) => areaDensity α ωm μ ξ ζ r.1 :=
        (measurable_areaDensity μ α ωm ξ ζ).comp measurable_subtype_coe
      have hmeas_n (n : ℕ) : Measurable fun r : Ioi (0 : ℝ) =>
          (∫⁻ 𝒳, fseq n 𝒳 ∂K r.1) * f r.1 * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r.1) :=
        (((Measure.measurable_lintegral (hfseq n)).comp κ.measurable).mul
          (hf.comp measurable_subtype_coe)).mul hmeas_a.ennreal_ofReal
      have hpoint : (fun r : Ioi (0 : ℝ) => (∫⁻ 𝒳, (⨆ n, fseq n 𝒳) ∂K r.1) * f r.1 *
          ENNReal.ofReal (areaDensity α ωm μ ξ ζ r.1)) =
          fun r : Ioi (0 : ℝ) => ⨆ n, (∫⁻ 𝒳, fseq n 𝒳 ∂K r.1) * f r.1 *
            ENNReal.ofReal (areaDensity α ωm μ ξ ζ r.1) := by
        funext r
        have hsup : (∫⁻ 𝒳, (⨆ n, fseq n 𝒳) ∂K r.1) =
            ⨆ n, ∫⁻ 𝒳, fseq n 𝒳 ∂K r.1 :=
          lintegral_iSup (fun n => hfseq n) (fun m n hmn => hfmeas hmn)
        rw [hsup, ENNReal.iSup_mul, ENNReal.iSup_mul]
      rw [hpoint]
      have hmono : Monotone fun (n : ℕ) (r : Ioi (0 : ℝ)) =>
          (∫⁻ 𝒳, fseq n 𝒳 ∂K r.1) * f r.1 * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r.1) := by
        intro m n hmn r
        have hI : (∫⁻ 𝒳, fseq m 𝒳 ∂K r.1) ≤ ∫⁻ 𝒳, fseq n 𝒳 ∂K r.1 :=
          lintegral_mono fun 𝒳 => hfmeas hmn 𝒳
        exact mul_le_mul_left (mul_le_mul_left hI (f r.1))
          (ENNReal.ofReal (areaDensity α ωm μ ξ ζ r.1))
      rw [lintegral_iSup hmeas_n hmono]
      congr 1
      funext n
      exact lintegral_subtype_comap (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi
        (fun r : ℝ => (∫⁻ 𝒳, fseq n 𝒳 ∂K r) * f r * ENNReal.ofReal (areaDensity α ωm μ ξ ζ r))
    rw [hL, hR]
    exact iSup_congr fun n => ih n

end GrowthFragmentationArea.N14
