/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N10.Helpers
public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays
public import GrowthFragmentationMartingales.Proofs.L23.Generations
public import GrowthFragmentationMartingales.Proofs.L23.LimitMoments

/-!
# Node N10: positivity of the area density

The support of the intrinsic area reaches `0`: if the first-generation birth sum were `1` a.s., then
all generation sums would be `1` a.s. and the intrinsic area would be `1` a.s., contradicting the
positive tail constant. Hence the birth sum is `< 1` with positive probability, which forces the
essential infimum of the area to vanish and the smoothing transform to give a positive density at
every `r > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

namespace N10

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- Two drivers with the same characteristics give the same law for the accumulated jump powers. -/
theorem map_driverJumpPowerSum_eq (hξ : IsCellDriving c ξ ζ μ) (q : ℝ) (u : Ulam) :
    μ.map (fun w => N5.driverJumpPowerSum q (ξ w u) (ζ w u) ⊤) =
      μ.map (fun w => N5.driverJumpPowerSum q (ξ w []) (ζ w []) ⊤) := by
  have hpair := N6.killedDriverLaw_eq (hξ.isDriver u) (hξ.isDriver [])
  have hm : Measurable fun p : BGW.Skorokhod.DLoc × ℝ≥0∞ =>
      N5.driverJumpPowerSum q p.1.1 p.2 ⊤ :=
    (N5.measurable_driverJumpPowerSum q ⊤).comp
      (measurable_snd.prodMk measurable_fst)
  have hmeas (v : Ulam) : Measurable fun w =>
      N5.driverJumpPowerSum q (ξ w v) (ζ w v) ⊤ :=
    hm.comp ((N4.measurable_driverPath (hξ.isDriver v)).prodMk (hξ.isDriver v).measurable_lifetime)
  calc
    μ.map (fun w => N5.driverJumpPowerSum q (ξ w u) (ζ w u) ⊤)
        = (μ.map (fun w => (N4.driverPath (hξ.isDriver u) w, ζ w u))).map
            (fun p : BGW.Skorokhod.DLoc × ℝ≥0∞ => N5.driverJumpPowerSum q p.1.1 p.2 ⊤) := by
          rw [Measure.map_map hm ((N4.measurable_driverPath (hξ.isDriver u)).prodMk
            (hξ.isDriver u).measurable_lifetime)]
          rfl
    _ = (μ.map (fun w => (N4.driverPath (hξ.isDriver []) w, ζ w []))).map
            (fun p : BGW.Skorokhod.DLoc × ℝ≥0∞ => N5.driverJumpPowerSum q p.1.1 p.2 ⊤) := by
          rw [hpair]
    _ = μ.map (fun w => N5.driverJumpPowerSum q (ξ w []) (ζ w []) ⊤) := by
          rw [Measure.map_map hm ((N4.measurable_driverPath (hξ.isDriver [])).prodMk
            (hξ.isDriver []).measurable_lifetime)]
          rfl

/-- A random variable with the same law as an almost surely constant one is almost surely
constant. -/
theorem ae_eq_const_of_map_eq {f g : Ω → ℝ≥0∞} (hfg : μ.map f = μ.map g)
    (hf : Measurable f) (hg : Measurable g) {C : ℝ≥0∞} (hgc : g =ᵐ[μ] fun _ => C) :
    f =ᵐ[μ] fun _ => C := by
  have hzero : μ {w | g w ≠ C} = 0 := by
    simpa [ne_eq] using (ae_iff (μ := μ) (p := fun w => g w = C)).mp hgc
  change ∀ᵐ w ∂μ, f w = C
  rw [ae_iff]
  have hset : {w | f w ≠ C} = f ⁻¹' {C}ᶜ := by ext w; simp
  rw [hset, ← Measure.map_apply hf (measurableSet_singleton C).compl, hfg,
    Measure.map_apply hg (measurableSet_singleton C).compl]
  exact hzero

/-- If the first-generation birth sum of the Eve cell is `1` almost surely, then the intrinsic
area is `1` almost surely. -/
theorem ae_area_eq_one_of_eveSum_eq_one (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    (hS1 : ∀ᵐ w ∂μ, N5.driverJumpPowerSum ωm (ξ w []) (ζ w []) ⊤ = 1) :
    ∀ᵐ w ∂μ, area α 1 ωm (ξ w) (ζ w) = 1 := by
  have : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hroot : c.IsRoot ωm := ⟨h.pos.le, h.kappa_lower⟩
  have hneg : c.levy (Set.Iio 0) ≠ 0 := by
    simp [h.levy_Iio]
  -- Every node has birth sum `1` almost surely.
  have hrep (u : Ulam) : ∀ᵐ w ∂μ, N5.driverJumpPowerSum ωm (ξ w u) (ζ w u) ⊤ = 1 := by
    refine ae_eq_const_of_map_eq (map_driverJumpPowerSum_eq hξ ωm u) ?_ ?_ hS1
    · exact (N5.measurable_driverJumpPowerSum ωm ⊤).comp
        ((hξ.isDriver u).measurable_lifetime.prodMk (N4.measurable_driverPath (hξ.isDriver u)))
    · exact (N5.measurable_driverJumpPowerSum ωm ⊤).comp
        ((hξ.isDriver []).measurable_lifetime.prodMk (N4.measurable_driverPath (hξ.isDriver [])))
  -- All generation sums are `1` almost surely.
  have hgen : ∀ n : ℕ, ∀ᵐ w ∂μ, genSum α 1 (ξ w) (ζ w) ωm n = 1 := by
    intro n
    induction n with
    | zero =>
      filter_upwards [N19.ae_genSum_eq_genBirthSum hξ α 1 ωm 0] with w hw
      rw [hw]
      unfold N19.genBirthSum
      rw [tsum_eq_single (⟨[], rfl⟩ : {u : Ulam // u.length = 0})]
      · have hinit : N6.initialSize α 1 (ξ w) (ζ w) [] = 1 := rfl
        simp [N19.birthWeight, N19.sizeWeight, hinit]
      · intro u hu
        exact (hu (Subsingleton.elim _ _)).elim
    | succ n ih =>
      filter_upwards [N19.ae_genSum_succ hξ hroot hneg α 1 n, ae_all_iff.mpr hrep, ih,
        N19.ae_genSum_eq_genBirthSum hξ α 1 ωm n] with w hsucc hrepall hgenn hbirth
      rw [hsucc]
      have hsum : (∑' u : {u : Ulam // u.length = n},
          (if 0 < N6.initialSize α 1 (ξ w) (ζ w) u.1 then
            ENNReal.ofReal (N6.initialSize α 1 (ξ w) (ζ w) u.1 ^ ωm) else 0) *
            N5.driverJumpPowerSum ωm (ξ w u.1) (ζ w u.1) ⊤) =
          ∑' u : {u : Ulam // u.length = n},
            (if 0 < N6.initialSize α 1 (ξ w) (ζ w) u.1 then
              ENNReal.ofReal (N6.initialSize α 1 (ξ w) (ζ w) u.1 ^ ωm) else 0) := by
        apply tsum_congr
        intro u
        rw [hrepall u.1, mul_one]
      rw [hsum]
      have hbirth' : (∑' u : {u : Ulam // u.length = n},
          (if 0 < N6.initialSize α 1 (ξ w) (ζ w) u.1 then
            ENNReal.ofReal (N6.initialSize α 1 (ξ w) (ζ w) u.1 ^ ωm) else 0)) =
          N19.genBirthSum (ξ := ξ) (ζ := ζ) α 1 ωm n w := by
        simp [N19.genBirthSum, N19.birthWeight, N19.sizeWeight]
      rw [hbirth', ← hbirth, hgenn]
  have hgen_all : ∀ᵐ w ∂μ, ∀ n : ℕ, genSum α 1 (ξ w) (ζ w) ωm n = 1 := ae_all_iff.mpr hgen
  filter_upwards [hgen_all,
    N19.ae_tendsto_genSum_genLimit hξ hroot hneg α one_pos] with w hw hlim
  have ht : Tendsto (fun n => genSum α 1 (ξ w) (ζ w) ωm n) atTop (𝓝 1) := by
    simpa only [hw] using tendsto_const_nhds
  have hlim1 : genLimit α 1 (ξ w) (ζ w) ωm = 1 := tendsto_nhds_unique hlim.2 ht
  unfold area
  rw [hlim1]
  simp

/-- The first-generation birth sum is `< 1` with positive probability. -/
theorem measure_driverJumpPowerSum_lt_one_pos (α : ℝ) (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) :
    0 < μ {w | N5.driverJumpPowerSum ωm (ξ w []) (ζ w []) ⊤ < 1} := by
  have : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  have hroot : c.IsRoot ωm := ⟨h.pos.le, h.kappa_lower⟩
  have hneg : c.levy (Set.Iio 0) ≠ 0 := by
    simp [h.levy_Iio]
  let S : Ω → ℝ≥0∞ := fun w => N5.driverJumpPowerSum ωm (ξ w []) (ζ w []) ⊤
  have hSmeas : Measurable S :=
    (N5.measurable_driverJumpPowerSum ωm ⊤).comp
      ((hξ.isDriver []).measurable_lifetime.prodMk (N4.measurable_driverPath (hξ.isDriver [])))
  have hSlin : ∫⁻ w, S w ∂μ = 1 :=
    N5.lintegral_driverJumpPowerSum_top (hξ.isDriver []) hroot hneg
  have hnotge : ¬ (∀ᵐ w ∂μ, 1 ≤ S w) := by
    intro hge
    have hle : (fun _ : Ω => (1 : ℝ≥0∞)) ≤ᵐ[μ] S := hge
    have heq : S =ᵐ[μ] fun _ => (1 : ℝ≥0∞) := by
      have hiff := lintegral_eq_iff_ae_eq_of_ae_le (f := fun _ : Ω => (1 : ℝ≥0∞)) (g := S)
        (by simp) hSmeas.aemeasurable hle
      exact (hiff.mp (by simp [hSlin])).symm
    have hS1' : ∀ᵐ w ∂μ, N5.driverJumpPowerSum ωm (ξ w []) (ζ w []) ⊤ = 1 := by
      simpa [S] using (show ∀ᵐ w ∂μ, S w = 1 from heq)
    have hA1 := ae_area_eq_one_of_eveSum_eq_one (α := α) h hξ hS1' 
    -- Contradiction with the positive tail constant.
    obtain ⟨C, hCpos, hC⟩ := h.exists_isTailConstant (α := α) hξ
    have hev := hC.eventually (Ioi_mem_nhds (half_lt_self hCpos))
    obtain ⟨R, hR⟩ := eventually_atTop.mp hev
    let r : ℝ := max R 2
    have hrR : R ≤ r := le_max_left _ _
    have hr2 : 2 ≤ r := le_max_right _ _
    have hpos := hR r hrR
    have hAc : μ {ω | area α 1 ωm (ξ ω) (ζ ω) ≠ 1} = 0 := by
      simpa [ne_eq] using
        (ae_iff (μ := μ) (p := fun ω => area α 1 ωm (ξ ω) (ζ ω) = 1)).mp hA1
    have hzero : μ {ω | r < area α 1 ωm (ξ ω) (ζ ω)} = 0 := by
      refine measure_mono_null ?_ hAc
      intro ω hω
      have hr1 : (1 : ℝ) < r := by linarith
      exact ne_of_gt (lt_trans hr1 hω)
    simp [hzero] at hpos
    linarith
  have hne : μ {w | ¬ (1 ≤ S w)} ≠ 0 := by
    intro hzero
    apply hnotge
    rw [ae_iff]
    simpa [not_not] using hzero
  -- `{¬ 1 ≤ S}` is `{S < 1}` for elements of `ℝ≥0∞`.
  exact pos_iff_ne_zero.mpr (by simpa [S, not_le] using hne)

end N10

end GrowthFragmentationArea
