/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.DefsSystems
public import GrowthFragmentationArea.Nodes.N1Bridges
public import GrowthFragmentationArea.Nodes.N4Passage
public import GrowthFragmentationMartingales.Proofs.P52.ClockCanonical
public import GrowthFragmentationMartingales.Proofs.L32.CellMarkov
public import GrowthFragmentationMartingales.Proofs.P52.LiveHistory
public import GrowthFragmentationMartingales.Proofs.S42.Extinction

/-!
# Positive-start Esscher identity and Markov property for the cell process

Specializes the inverse-clock Esscher identity of the dependency to the shifted
characteristics `cm` and `cp` of the standing assumptions, and records the deterministic-time
Markov restart of a cell process.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

open GrowthFragmentationMartingales

namespace GrowthFragmentationArea.N17

variable {c cm cp : Characteristics} {ωm ωp α : ℝ}

/-- The inverse-clock Esscher change of measure between the lower and upper shifted
characteristics. -/
theorem map_cellPast_esscher_shift (h : IsStanding c ωm ωp) (hcm : cm.IsShiftOf c ωm)
    (hcp : cp.IsShiftOf c ωp)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {η : Ω → Path} {ζ : Ω → ℝ≥0∞}
    {η' : Ω' → Path} {ζ' : Ω' → ℝ≥0∞}
    (hη : IsDriver cm η ζ μ) (hη' : IsDriver cp η' ζ' ν)
    {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    let E₀ := {v | 0 < cellProcess α x (η v) (ζ v) t}
    let E₁ := {v | 0 < cellProcess α x (η' v) (ζ' v) t}
    let Y₀ (v : Ω) (s : Iic t) := cellProcess α x (η v) ⊤ s
    let Y₁ (v : Ω') (s : Iic t) := cellProcess α x (η' v) ⊤ s
    let W (f : Iic t → ℝ) := if 0 < f ⟨t, le_rfl⟩ then
      ENNReal.ofReal ((f ⟨t, le_rfl⟩ / x) ^ (ωp - ωm)) else 1
    ((μ.restrict E₀).map Y₀).withDensity W = (ν.restrict E₁).map Y₁ := by
  obtain ⟨ε, hε, hfin⟩ := h.kappa_ne_top_Icc
  refine P52.map_cellPast_esscher_of_psi_any_spaces (c₀ := cm) (c₁ := cp)
    (F := fun z => (c.kappa z).toReal) (e₀ := ωm) (e₁ := ωp) (R := ωp + ε)
    (by linarith [h.lt, hε]) (by linarith [hε]) ?_ ?_ hη hη' hx t
  · intro q hq hql
    rw [hcm q hq]
    have hmem : q + ωm ∈ Icc ωm (ωp + ε) := ⟨by linarith, by linarith⟩
    simpa only [add_comm] using (EReal.coe_toReal (hfin (q + ωm) hmem)
      (N2Shift.kappa_ne_bot c (q + ωm))).symm
  · intro q hq hql
    rw [hcp q hq]
    have hmem : q + ωp ∈ Icc ωm (ωp + ε) := ⟨by linarith [h.lt], by linarith⟩
    simpa only [add_comm] using (EReal.coe_toReal (hfin (q + ωp) hmem)
      (N2Shift.kappa_ne_bot c (q + ωp))).symm

/-- Cell processes take nonnegative values. -/
theorem cellProcess_nonneg (α x : ℝ) (y : Path) (ζ : ℝ≥0∞) (t : ℝ≥0) :
    0 ≤ cellProcess α x y ζ t := by
  unfold cellProcess
  split_ifs with h
  · exact mul_nonneg h.1.le (Real.exp_pos _).le
  · exact le_rfl

/-- For a cell process started from a positive mass driven by a càdlàg path, a physical time
lies before the lifetime iff the process is positive there. -/
theorem lt_pathLifetime_cellProcess_iff {α x : ℝ} {y : Path} {ζ : ℝ≥0∞} (hy : IsCadlag y)
    {t : ℝ≥0} (ht0 : 0 < t) :
    (t : ℝ≥0∞) < pathLifetime (cellProcess α x y ζ) ↔
      0 < cellProcess α x y ζ t := by
  constructor
  · intro ht
    have hne : cellProcess α x y ζ t ≠ 0 := by
      intro hzero
      have hle : pathLifetime (cellProcess α x y ζ) ≤ (t : ℝ≥0∞) :=
        iInf_le_of_le t (iInf_le_of_le ⟨ht0, hzero⟩ le_rfl)
      exact ht.not_ge hle
    exact lt_of_le_of_ne (cellProcess_nonneg α x y ζ t) (Ne.symm hne)
  · intro hpos
    by_contra hle
    have hlt : pathLifetime (cellProcess α x y ζ) ≤ (t : ℝ≥0∞) := le_of_not_gt hle
    obtain ⟨u, htu, hupos⟩ := N28.exists_cellProcess_pos_Ico hy hpos
    have hzero_bound : ∀ s : ℝ≥0, 0 < s → cellProcess α x y ζ s = 0 →
        (u : ℝ≥0∞) ≤ (s : ℝ≥0∞) := by
      intro s hs0 hzero
      by_contra hsu'
      have hsu : s < u := by exact_mod_cast lt_of_not_ge hsu'
      by_cases hst : s ≤ t
      · exact (N28.cellProcess_pos_of_le hy hst hpos).ne' hzero
      · exact (hupos s (le_of_not_ge hst) hsu).ne' hzero
    have hpath : (u : ℝ≥0∞) ≤ pathLifetime (cellProcess α x y ζ) := by
      refine le_iInf fun s => le_iInf fun hs => ?_
      exact hzero_bound s hs.1 hs.2
    have htu' : (t : ℝ≥0∞) < (u : ℝ≥0∞) := by exact_mod_cast htu
    exact (hlt.trans_lt htu').not_ge hpath


/-- The path obtained by keeping the prefix `p` on `[0, t)` and shifting `g` after `t`. -/
noncomputable def splicePrefix (t : ℝ≥0) (p : Iic t → ℝ) (g : Path) : Path :=
  fun s => if h : s < t then p ⟨s, h.le⟩ else g (s - t)

theorem splicePrefix_apply_lt {t : ℝ≥0} {p : Iic t → ℝ} {g : Path} {s : ℝ≥0} (hs : s < t) :
    splicePrefix t p g s = p ⟨s, hs.le⟩ := by
  simp [splicePrefix, hs]

theorem splicePrefix_apply_ge {t : ℝ≥0} {p : Iic t → ℝ} {g : Path} {s : ℝ≥0} (hs : t ≤ s) :
    splicePrefix t p g s = g (s - t) := by
  simp [splicePrefix, not_lt.mpr hs]

theorem concatAt_eq_splicePrefix (f : Path) (t : ℝ≥0) (g : Path) :
    concatAt f t g = splicePrefix t (fun r : Iic t => f r.1) g := by
  funext s
  by_cases hs : s < t
  · simp [concatAt, splicePrefix, hs]
  · simp [concatAt, splicePrefix, hs]

theorem measurable_splicePrefix (t : ℝ≥0) :
    Measurable (fun q : (Iic t → ℝ) × Path => splicePrefix t q.1 q.2) := by
  apply measurable_pi_iff.mpr
  intro s
  by_cases hs : s < t
  · simp only [splicePrefix, hs, ↓reduceDIte]
    exact (measurable_pi_apply (⟨s, hs.le⟩ : Iic t)).comp measurable_fst
  · simp only [splicePrefix, hs, ↓reduceDIte]
    exact (measurable_pi_apply (s - t)).comp measurable_snd

theorem measurable_concatAt {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → Path} {t : ℝ≥0}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => concatAt (f ω) t (g ω)) := by
  have hm : Measurable (fun ω => ((fun r : Iic t => f ω r.1), g ω)) :=
    (measurable_pi_iff.mpr fun r : Iic t => (measurable_pi_apply (r : ℝ≥0)).comp hf).prodMk hg
  have he : (fun ω => concatAt (f ω) t (g ω)) =
      (fun q : (Iic t → ℝ) × Path => splicePrefix t q.1 q.2) ∘
        (fun ω => ((fun r : Iic t => f ω r.1), g ω)) := by
    funext ω
    exact concatAt_eq_splicePrefix (f ω) t (g ω)
  rw [he]
  exact (measurable_splicePrefix t).comp hm


theorem lampertiTotal_mono {α : ℝ} {y : Path} {ζ₁ ζ₂ : ℝ≥0∞} (h : ζ₁ ≤ ζ₂) :
    lampertiTotal α y ζ₁ ≤ lampertiTotal α y ζ₂ := by
  unfold lampertiTotal
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  by_cases h1 : (s.toNNReal : ℝ≥0∞) < ζ₁
  · have h2 : (s.toNNReal : ℝ≥0∞) < ζ₂ := h1.trans_le h
    simp [Set.indicator, h1, h2]
  · simp [Set.indicator, h1]

/-- On a live event at time `t`, the killed and unkilled cell processes agree up to time `t`. -/
theorem cellProcess_eq_top_of_live_le {α x : ℝ} {y : Path} {ζ : ℝ≥0∞} (hy : IsCadlag y)
    (hx : 0 < x) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < cellProcess α x y ζ t) :
    cellProcess α x y ζ s = cellProcess α x y ⊤ s := by
  have hclock : ((N5.clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ :=
    (N5.cellProcess_pos_iff hy hx t).mp ht
  have hs : ((N5.clockScale α x * s : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ζ := by
    refine lt_of_le_of_lt ?_ hclock
    exact ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left hst (N5.clockScale_pos hx).le)
  have htop : ((N5.clockScale α x * s : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ⊤ :=
    lt_of_lt_of_le hs (lampertiTotal_mono le_top)
  rw [N5.cellProcess_eq_inverse hy hx s, ite_eq_left hs, N5.cellProcess_eq_inverse hy hx s,
    ite_eq_left htop]

/-- The Markov restart of a cell process at a deterministic time, written with `splicePrefix`. -/
theorem lintegral_cellProcess_restart_splice {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : Ω → Path} {ζη : Ω → ℝ≥0∞} (hη : IsDriver cm η ζη μ) {α x : ℝ} (hx : 0 < x)
    (t : ℝ≥0) {f : Path → ℝ≥0∞} (hf : Measurable f) :
    let Y (ω : Ω) := cellProcess α x (η ω) (ζη ω)
    (∫⁻ ω in {ω | 0 < Y ω t}, f (Y ω) ∂μ) =
      ∫⁻ ω in {ω | 0 < Y ω t}, ∫⁻ ω', f (splicePrefix t
        (fun r : Iic t => cellProcess α x (η ω) ⊤ r.1)
        (cellProcess α (cellProcess α x (η ω) (ζη ω) t) (η ω') (ζη ω'))) ∂μ ∂μ := by
  intro Y
  let E := {ω | 0 < Y ω t}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (N6.measurable_cellProcess_eval (α := α) measurable_const (N4.measurable_driverPath hη)
      hη.measurable_lifetime measurable_const)
  let G (p : (Iic t → ℝ) × Path) : ℝ≥0∞ :=
    f (splicePrefix t p.1 p.2)
  have hG : Measurable G := hf.comp (measurable_splicePrefix t)
  have hrestart := N6.lintegral_cellProcess_restart_with_past (α := α) hη hx t
    (B := Set.univ) MeasurableSet.univ hG
  simp only [preimage_univ, univ_inter] at hrestart
  have hEq : ∀ᵐ ω ∂(μ.restrict E),
      f (Y ω) = G ((fun s : Iic t => Y ω s), (fun s => Y ω (t + s))) := by
    filter_upwards [ae_restrict_mem hE] with ω hω
    apply congrArg f
    funext s
    by_cases hs : s < t
    · rw [splicePrefix_apply_lt hs]
    · rw [splicePrefix_apply_ge (le_of_not_gt hs)]
      congr 1
      exact (add_tsub_cancel_of_le (le_of_not_gt hs)).symm
  calc
    (∫⁻ ω in E, f (Y ω) ∂μ) = ∫⁻ ω in E, G ((fun s : Iic t => Y ω s),
        (fun s => Y ω (t + s))) ∂μ := lintegral_congr_ae hEq
    _ = ∫⁻ ω in E, ∫⁻ ω', G ((fun s : Iic t => Y ω s),
        cellProcess α (Y ω t) (η ω') (ζη ω')) ∂μ ∂μ := hrestart
    _ = ∫⁻ ω in E, ∫⁻ ω', f (splicePrefix t
        (fun r : Iic t => cellProcess α x (η ω) ⊤ r.1)
        (cellProcess α (Y ω t) (η ω') (ζη ω'))) ∂μ ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hE] with ω hω
      apply lintegral_congr
      intro ω'
      change f (splicePrefix t (fun s : Iic t => Y ω s) _) = _
      congr 1
      funext s
      by_cases hs : s < t
      · rw [splicePrefix_apply_lt hs, splicePrefix_apply_lt hs]
        have hω' : 0 < cellProcess α x (η ω) (ζη ω) t := by
          simpa only [E, Y, mem_ofPred_eq] using hω
        exact cellProcess_eq_top_of_live_le (hη.cadlag ω) hx hs.le hω'
      · rw [splicePrefix_apply_ge (le_of_not_gt hs), splicePrefix_apply_ge (le_of_not_gt hs)]


theorem measurable_cellProcess_driver_eval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : Ω → Path} {ζ : Ω → ℝ≥0∞} (hη : IsDriver c η ζ μ) (α x : ℝ) (s : ℝ≥0) :
    Measurable fun ω => cellProcess α x (η ω) (ζ ω) s :=
  N6.measurable_cellProcess_eval (α := α) measurable_const (N4.measurable_driverPath hη)
    hη.measurable_lifetime measurable_const

theorem measurable_cellProcess_driver {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : Ω → Path} {ζ : Ω → ℝ≥0∞} (hη : IsDriver c η ζ μ) (α x : ℝ) :
    Measurable fun ω => cellProcess α x (η ω) (ζ ω) :=
  measurable_pi_iff.mpr fun s => measurable_cellProcess_driver_eval hη α x s

theorem measurable_cellProcess_top_driver_eval {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : Ω → Path} {ζ : Ω → ℝ≥0∞} (hη : IsDriver c η ζ μ) (α x : ℝ) (s : ℝ≥0) :
    Measurable fun ω => cellProcess α x (η ω) ⊤ s :=
  N6.measurable_cellProcess_eval (α := α) measurable_const (N4.measurable_driverPath hη)
    measurable_const measurable_const

theorem measurable_cellProcess_top_driver {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : Ω → Path} {ζ : Ω → ℝ≥0∞} (hη : IsDriver c η ζ μ) (α x : ℝ) :
    Measurable fun ω => cellProcess α x (η ω) ⊤ :=
  measurable_pi_iff.mpr fun s => measurable_cellProcess_top_driver_eval hη α x s

theorem measurable_cellProcess_top_history {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {η : Ω → Path} {ζ : Ω → ℝ≥0∞} (hη : IsDriver c η ζ μ) (α x : ℝ) (t : ℝ≥0) :
    Measurable fun ω => (fun r : Iic t => cellProcess α x (η ω) ⊤ r.1) :=
  measurable_pi_iff.mpr fun r => measurable_cellProcess_top_driver_eval hη α x r.1

/-- The algebraic identity `(y / x)^a * y^(-a) = x^(-a)` for positive `x, y`. -/
theorem rpow_div_mul_rpow_neg {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y / x) ^ a * y ^ (-a) = x ^ (-a) := by
  rw [Real.div_rpow hy.le hx.le, Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  field_simp [(Real.rpow_pos_of_pos hy a).ne']


/-- The positive-start splice integral identity: splicing the upper-root cell process at time `t`
with an independent lower-root future, weighted by `X(t)^{-(ωp - ωm)}`, is the lower-root
cell process restricted to `{t < ζ}` (written `{0 < Y(t)}`), weighted by `x^{-(ωp - ωm)}`. -/
theorem positive_start_splice_lintegral (h : IsStanding c ωm ωp) (hcm : cm.IsShiftOf c ωm)
    (hcp : cp.IsShiftOf c ωp)
    {Ωp Ωm : Type*} [MeasurableSpace Ωp] [MeasurableSpace Ωm]
    {μp : Measure Ωp} {μm : Measure Ωm}
    {ηp : Ωp → Path} {ζp : Ωp → ℝ≥0∞} {ηm : Ωm → Path} {ζm : Ωm → ℝ≥0∞}
    (hηp : IsDriver cp ηp ζp μp) (hηm : IsDriver cm ηm ζm μm)
    {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (f : Path → ℝ≥0∞) (hf : Measurable f) :
    let X (z : Ωp) := cellProcess α x (ηp z) (ζp z)
    (∫⁻ z, ENNReal.ofReal ((X z t) ^ (-(ωp - ωm))) *
        ∫⁻ w, f (concatAt (X z) t (cellProcess α (X z t) (ηm w) (ζm w))) ∂μm ∂μp) =
      ENNReal.ofReal (x ^ (-(ωp - ωm))) *
        ∫⁻ y in {y : Path | 0 < y t}, f y
          ∂(μm.map (fun w => cellProcess α x (ηm w) (ζm w))) := by
  intro X
  let _ : IsProbabilityMeasure μp := hηp.isProbabilityMeasure
  let _ : IsProbabilityMeasure μm := hηm.isProbabilityMeasure
  let Y (w : Ωm) : Path := cellProcess α x (ηm w) (ζm w)
  let P₁ (z : Ωp) : Iic t → ℝ := fun r => X z r.1
  let Y₁ (z : Ωp) : Iic t → ℝ := fun r => cellProcess α x (ηp z) ⊤ r.1
  let Y₀ (w : Ωm) : Iic t → ℝ := fun r => cellProcess α x (ηm w) ⊤ r.1
  let E₁ : Set Ωp := {z | 0 < X z t}
  let E₀ : Set Ωm := {w | 0 < Y w t}
  let Δ : ℝ := ωp - ωm
  have hΔ : 0 < Δ := sub_pos.mpr h.lt
  let W (p : Iic t → ℝ) : ℝ≥0∞ :=
    if 0 < p ⟨t, le_rfl⟩ then ENNReal.ofReal ((p ⟨t, le_rfl⟩ / x) ^ Δ) else 1
  let Φ (p : Iic t → ℝ) : ℝ≥0∞ :=
    ∫⁻ w, f (splicePrefix t p (cellProcess α (p ⟨t, le_rfl⟩) (ηm w) (ζm w))) ∂μm
  let H (p : Iic t → ℝ) : ℝ≥0∞ :=
    (if 0 < p ⟨t, le_rfl⟩ then ENNReal.ofReal ((p ⟨t, le_rfl⟩) ^ (-Δ)) else 0) * Φ p
  have hX : Measurable X := measurable_cellProcess_driver hηp α x
  have hY : Measurable Y := measurable_cellProcess_driver hηm α x
  have hP₁ : Measurable P₁ := measurable_pi_iff.mpr fun r =>
    measurable_cellProcess_driver_eval hηp α x r.1
  have hY₁ : Measurable Y₁ := measurable_cellProcess_top_history hηp α x t
  have hY₀ : Measurable Y₀ := measurable_cellProcess_top_history hηm α x t
  have hE₁ : MeasurableSet E₁ := measurableSet_lt measurable_const
    (measurable_cellProcess_driver_eval hηp α x t)
  have hE₀ : MeasurableSet E₀ := measurableSet_lt measurable_const
    (measurable_cellProcess_driver_eval hηm α x t)
  have hΦ : Measurable Φ := by
    let F (p : Iic t → ℝ) (w : Ωm) : ℝ≥0∞ :=
      f (splicePrefix t p (cellProcess α (p ⟨t, le_rfl⟩) (ηm w) (ζm w)))
    have hF : Measurable (Function.uncurry F) := by
      let G (q : (Iic t → ℝ) × Ωm) : Path :=
        splicePrefix t q.1 (cellProcess α (q.1 ⟨t, le_rfl⟩) (ηm q.2) (ζm q.2))
      have hG : Measurable G := by
        have hs := measurable_splicePrefix t
        have hx : Measurable fun q : (Iic t → ℝ) × Ωm => q.1 ⟨t, le_rfl⟩ :=
          (measurable_pi_apply (⟨t, le_rfl⟩ : Iic t)).comp measurable_fst
        have hcell : Measurable fun q : (Iic t → ℝ) × Ωm =>
            cellProcess α (q.1 ⟨t, le_rfl⟩) (ηm q.2) (ζm q.2) :=
          measurable_pi_iff.mpr fun s =>
            N6.measurable_cellProcess_eval (α := α)
              (x := fun q : (Iic t → ℝ) × Ωm => q.1 ⟨t, le_rfl⟩)
              (y := fun q : (Iic t → ℝ) × Ωm => N4.driverPath hηm q.2)
              (l := fun q : (Iic t → ℝ) × Ωm => ζm q.2)
              (s := fun _ : (Iic t → ℝ) × Ωm => s)
              hx ((N4.measurable_driverPath hηm).comp measurable_snd)
              (hηm.measurable_lifetime.comp measurable_snd) measurable_const
        exact hs.comp (measurable_fst.prodMk hcell)
      exact hf.comp hG
    simpa only [Function.uncurry, F] using hF.lintegral_prod_right
  have htmeas : Measurable fun p : Iic t → ℝ => p ⟨t, le_rfl⟩ := measurable_pi_apply _
  have hW : Measurable W := by
    refine Measurable.ite (measurableSet_lt measurable_const htmeas) ?_ measurable_const
    exact ((htmeas.div_const x).pow_const Δ).ennreal_ofReal
  have hH : Measurable H := by
    have hbase : Measurable fun p : Iic t → ℝ =>
        if 0 < p ⟨t, le_rfl⟩ then ENNReal.ofReal ((p ⟨t, le_rfl⟩) ^ (-Δ)) else 0 := by
      refine Measurable.ite (measurableSet_lt measurable_const htmeas) ?_ measurable_const
      exact (htmeas.pow_const (-Δ)).ennreal_ofReal
    exact hbase.mul hΦ
  have hEss := map_cellPast_esscher_shift (c := c) (cm := cm) (cp := cp) (α := α) h hcm hcp
    hηm hηp hx t
  have hEssInt :
      (∫⁻ p, H p ∂((μp.restrict E₁).map Y₁)) =
        ∫⁻ p, W p * H p ∂((μm.restrict E₀).map Y₀) := by
    rw [← hEss, lintegral_withDensity_eq_lintegral_mul _ hW hH]
    rfl
  have hLHS : (∫⁻ p, H p ∂((μp.restrict E₁).map Y₁)) =
      ∫⁻ z in E₁, H (Y₁ z) ∂μp := by
    rw [lintegral_map hH hY₁]
  have hRHS : (∫⁻ p, W p * H p ∂((μm.restrict E₀).map Y₀)) =
      ∫⁻ w in E₀, W (Y₀ w) * H (Y₀ w) ∂μm := by
    have hWH : Measurable fun p => W p * H p := hW.mul hH
    rw [lintegral_map hWH hY₀]
  have hStepA : (∫⁻ z in E₁, H (Y₁ z) ∂μp) =
      ∫⁻ z, ENNReal.ofReal ((X z t) ^ (-(ωp - ωm))) * Φ (P₁ z) ∂μp := by
    rw [← lintegral_indicator hE₁]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ E₁
    · have hlive : 0 < X z t := hz
      have hPtv : Y₁ z ⟨t, le_rfl⟩ = X z t :=
        (cellProcess_eq_top_of_live_le (hηp.cadlag z) hx le_rfl hlive).symm
      have hpo : 0 < Y₁ z ⟨t, le_rfl⟩ := by rw [hPtv]; exact hlive
      have hHY : H (Y₁ z) = ENNReal.ofReal ((X z t) ^ (-Δ)) * Φ (Y₁ z) := by
        simp only [H, hpo, ↓reduceIte]
        rw [hPtv]
      have hΦeq : Φ (Y₁ z) = Φ (P₁ z) := by
        congr 1
        funext r
        exact (cellProcess_eq_top_of_live_le (hηp.cadlag z) hx r.2 hlive).symm
      simp only [hz, indicator_of_mem]
      rw [hHY, hΦeq]
    · have hzero : X z t = 0 := by
        have hle : X z t ≤ 0 := le_of_not_gt (by simpa only [E₁, mem_ofPred_eq] using hz)
        exact le_antisymm hle (cellProcess_nonneg α x (ηp z) (ζp z) t)
      have hneg : -(ωp - ωm) < 0 := neg_lt_zero.mpr hΔ
      have hzpow : X z t ^ (-(ωp - ωm)) = 0 := by
        rw [hzero]
        exact Real.zero_rpow (ne_of_lt hneg)
      rw [indicator_of_notMem hz, hzpow, ENNReal.ofReal_zero, zero_mul]
  have hStepB : (∫⁻ w in E₀, W (Y₀ w) * H (Y₀ w) ∂μm) =
      ENNReal.ofReal (x ^ (-Δ)) * ∫⁻ w in E₀, Φ (Y₀ w) ∂μm := by
    calc
      (∫⁻ w in E₀, W (Y₀ w) * H (Y₀ w) ∂μm)
          = ∫⁻ w in E₀, ENNReal.ofReal (x ^ (-Δ)) * Φ (Y₀ w) ∂μm := by
            apply lintegral_congr_ae
            filter_upwards [ae_restrict_mem hE₀] with w hw
            have hlive : 0 < Y w t := hw
            have hYt : Y₀ w ⟨t, le_rfl⟩ = Y w t :=
              (cellProcess_eq_top_of_live_le (hηm.cadlag w) hx le_rfl hlive).symm
            have hpo : 0 < Y₀ w ⟨t, le_rfl⟩ := by rw [hYt]; exact hlive
            simp only [W, H, hpo, ↓reduceIte]
            rw [hYt, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hlive.le hx.le) Δ)]
            rw [rpow_div_mul_rpow_neg hx hlive]
      _ = ENNReal.ofReal (x ^ (-Δ)) * ∫⁻ w in E₀, Φ (Y₀ w) ∂μm := by
            have hcm := lintegral_const_mul (μ := μm.restrict E₀) (ENNReal.ofReal (x ^ (-Δ)))
              (hΦ.comp hY₀)
            simpa only [Function.comp_apply] using hcm
  have hStepC : (∫⁻ w in E₀, Φ (Y₀ w) ∂μm) =
      ∫⁻ w in E₀, f (Y w) ∂μm := by
    rw [lintegral_cellProcess_restart_splice (cm := cm) hηm hx t hf]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hE₀] with w hw
    have hlive : 0 < Y w t := hw
    have hYt : Y₀ w ⟨t, le_rfl⟩ = Y w t :=
      (cellProcess_eq_top_of_live_le (hηm.cadlag w) hx le_rfl hlive).symm
    have hpoint : Φ (Y₀ w) = ∫⁻ w', f (splicePrefix t (Y₀ w)
        (cellProcess α (Y w t) (ηm w') (ζm w'))) ∂μm := by
      simp only [Φ, hYt]
    rw [hpoint]
  have hTarget : (∫⁻ z, ENNReal.ofReal ((X z t) ^ (-(ωp - ωm))) *
        ∫⁻ w, f (concatAt (X z) t (cellProcess α (X z t) (ηm w) (ζm w))) ∂μm ∂μp) =
      ∫⁻ z, ENNReal.ofReal ((X z t) ^ (-(ωp - ωm))) * Φ (P₁ z) ∂μp := by
    apply lintegral_congr
    intro z
    congr 1
  -- Final pushforward identification on the measurable set `{0 < f t}`.
  have hpush : (∫⁻ w in E₀, f (Y w) ∂μm) =
      ∫⁻ y in {y : Path | 0 < y t}, f y ∂(μm.map Y) := by
    have hpre : Y ⁻¹' {y : Path | 0 < y t} = E₀ := by
      ext w
      simp only [mem_preimage, mem_ofPred_eq, E₀, Y]
    have hset : MeasurableSet {y : Path | 0 < y t} :=
      measurableSet_lt measurable_const (measurable_pi_apply t)
    have hfm : Measurable ({y : Path | 0 < y t}.indicator f) := hf.indicator hset
    rw [show (∫⁻ y in {y : Path | 0 < y t}, f y ∂(μm.map Y)) =
        ∫⁻ y, {y : Path | 0 < y t}.indicator f y ∂(μm.map Y) from (lintegral_indicator hset f).symm]
    rw [show (∫⁻ y, {y : Path | 0 < y t}.indicator f y ∂(μm.map Y)) =
        ∫⁻ w, {y : Path | 0 < y t}.indicator f (Y w) ∂μm from lintegral_map hfm hY]
    rw [← lintegral_indicator hE₀]
    apply lintegral_congr
    intro w
    by_cases hw : w ∈ E₀
    · have hp : Y w ∈ {y : Path | 0 < y t} := by
        change w ∈ Y ⁻¹' {y : Path | 0 < y t}
        rw [hpre]; exact hw
      rw [indicator_of_mem (show w ∈ E₀ from hw),
        indicator_of_mem (show Y w ∈ {y : Path | 0 < y t} from hp)]
    · have hp : Y w ∉ {y : Path | 0 < y t} := by
        change w ∉ Y ⁻¹' {y : Path | 0 < y t}
        rw [hpre]; exact hw
      rw [indicator_of_notMem (show w ∉ E₀ from hw),
        indicator_of_notMem (show Y w ∉ {y : Path | 0 < y t} from hp)]
  rw [hTarget, ← hStepA, ← hLHS, hEssInt, hRHS, hStepB, hStepC, hpush]

end GrowthFragmentationArea.N17

namespace GrowthFragmentationArea.N17

open MeasureTheory Set Filter Topology
open PlanarMapsGrowthFragmentations (lifetime lamperti)
open PlanarMapsGrowthFragmentations.LampertiPath (inverseClock lamperti_eq_exp lamperti_eq_zero isCadlag_lamperti)

variable {c cm cp : Characteristics} {ωm ωp α : ℝ}

/-- A cell process with an unkilled càdlàg driver drifting to `-∞` is càdlàg. -/
theorem isCadlag_cellProcess_of_tendsto_atBot {α x : ℝ} {y : Path} (hy : IsCadlag y)
    (hdecay : Tendsto y atTop atBot) (hx : 0 < x) :
    IsCadlag (cellProcess α x y ⊤) := by
  let a := N5.clockScale α x
  have hlam : IsCadlag (lamperti (-α) y) := isCadlag_lamperti hy hdecay
  have hfun : cellProcess α x y ⊤ =
      fun t : ℝ≥0 => x * lamperti (-α) y (a * t) := by
    funext t
    have ha : a = N5.clockScale α x := rfl
    rw [N5.cellProcess_eq_inverse hy hx t]
    by_cases h : ((a * t : ℝ≥0) : ℝ≥0∞) < lifetime (-α) y
    · have h' : ((N5.clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ⊤ := by
        rw [N5.lampertiTotal_top, ← ha]; exact h
      rw [ite_eq_left h']
      have hle : lamperti (-α) y (a * t) =
          Real.exp (y (inverseClock (-α) y (N5.clockScale α x * t))) := by
        rw [ha]
        exact lamperti_eq_exp hy h
      rw [hle]
    · have h' : ¬ ((N5.clockScale α x * t : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ⊤ := by
        rwa [N5.lampertiTotal_top, ← ha]
      have hle : lifetime (-α) y ≤ ((a * t : ℝ≥0) : ℝ≥0∞) := le_of_not_gt h
      rw [ite_eq_right h', lamperti_eq_zero hle]
      ring
  rw [hfun]
  exact (PlanarMapsGrowthFragmentations.isCadlag_comp_monotone hlam
    (continuous_const.mul continuous_id) (fun _ _ h => mul_le_mul_of_nonneg_left h (zero_le : (0 : ℝ≥0) ≤ a))).continuous_comp
      (continuous_const.mul continuous_id)

/-- Under the standing assumptions, the lower shifted driver drifts to `-∞` and the
corresponding cell process is càdlàg almost surely. -/
theorem ae_isCadlag_cellProcess_cm (h : IsStanding c ωm ωp) (hcm : cm.IsShiftOf c ωm)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {η : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hη : IsDriver cm η ζ μ) {x : ℝ} (hx : 0 < x) :
    ∀ᵐ ω ∂μ, IsCadlag (cellProcess α x (η ω) (ζ ω)) := by
  have hk := N13.killing_eq_zero_of_shift h.kappa_lower hcm
  have hzero : cm.Psi 0 = 0 := by simpa [h.kappa_lower] using hcm 0 le_rfl
  obtain ⟨d, hd, hder⟩ := GrowthFragmentationArea.lower_shift_derivative h.isUpperRoot h.isLowerRoot hcm hη
  filter_upwards [DriverLLN.ae_lifetime_eq_top cm η ζ μ hη hk,
    GrowthFragmentationArea.ae_tendsto_atBot_of_neg_deriv hη hk hzero hd hder] with ω htop hbot
  rw [htop]
  exact isCadlag_cellProcess_of_tendsto_atBot (hη.cadlag ω) hbot hx

end GrowthFragmentationArea.N17
