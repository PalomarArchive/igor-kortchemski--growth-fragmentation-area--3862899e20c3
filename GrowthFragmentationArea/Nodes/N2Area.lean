/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N1Bridges
public import GrowthFragmentationMartingales.Proofs.Area.LowerLimit
public import GrowthFragmentationMartingales.Proofs.L23.LimitMoments
public import GrowthFragmentationMartingales.Proofs.C67.AreaSmoothingLaw
public import GrowthFragmentationMartingales.Proofs.Lemma2_3
public import GrowthFragmentationMartingales.Proofs.Jumps.Shift

/-!
# Node N2: basic properties of the intrinsic area

Under `IsStanding c ωm ωp` and a cell driving `(ξ, ζ)` of `c` under `μ`, for the intrinsic area
`𝒜 = genLimit α 1 ξ ζ ωm` of the cell system started from `1`: measurability, `0 < 𝒜 < ∞`
almost surely, `𝓔₁(𝒜) = 1`, moments of order `< ω₊/ω₋`, the law of `area` is a probability
measure, the tail constant of `E:tailA` exists and is positive, scaling in the initial size, and
the smoothing transform `𝒜 = ∑_j |Δ_j|^{ω₋} 𝒜_j` with i.i.d. copies `𝒜_j` independent of the Eve
cell.

Route: the dependency's results (`lintegral_unit_genLimit_eq_one`, `lintegral_genLimit_rpow_lt_top`,
`measurable_genLimit`, `lemma2_3`, `ae_genLimit_eq_size_mul`, `genLimit_areaSmoothingLaw`, …)
under the bridges of node N1. Positivity: `q = 𝒫₁(𝒜 = 0)` satisfies `q = 𝓔₁(q^{N})` with `N = ∞`
daughters almost surely (`Λ((-∞, 0)) = ∞`), so `q ∈ {0, 1}`, and `𝓔₁(𝒜) = 1` excludes `q = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open scoped Pointwise

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales
open BGW.Skorokhod
open PlanarMapsGrowthFragmentations.Xi (signedJump jumpTimes)

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private theorem negJump_nonneg (f : Path) (s : ℝ≥0) : 0 ≤ negJump f s := by
  unfold negJump
  split_ifs with h
  · exact sub_nonneg.mpr h.2.le
  · exact le_rfl

private theorem negJumpSize_nonneg (f : Path) (j : ℕ) : 0 ≤ negJumpSize f j := by
  unfold negJumpSize
  split_ifs
  · exact negJump_nonneg _ _
  · exact le_rfl

private theorem sizeWeight_eq_ofReal_rpow {q z : ℝ} (hq : 0 < q) (hz : 0 ≤ z) :
    N19.sizeWeight q z = ENNReal.ofReal (z ^ q) := by
  unfold N19.sizeWeight
  rcases hz.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp [Real.zero_rpow hq.ne']
  · simp [hpos]

omit [MeasurableSpace Ω] in
private theorem birthWeight_eq_ofReal_rpow (hωm : 0 < ωm) (w : Ω) (j : ℕ) :
    N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 ωm w [j] =
      ENNReal.ofReal (negJumpSize (cell α 1 (ξ w) (ζ w) []) j ^ ωm) := by
  unfold N19.birthWeight
  change N19.sizeWeight ωm (negJumpSize (cell α 1 (ξ w) (ζ w) []) j) = _
  exact sizeWeight_eq_ofReal_rpow hωm (negJumpSize_nonneg _ _)

theorem measurable_genLimit_one (hξ : IsCellDriving c ξ ζ μ) :
    Measurable fun ω => genLimit α 1 (ξ ω) (ζ ω) ωm := by
  exact N26.measurable_genLimit hξ α 1 ωm

theorem measurable_area (hξ : IsCellDriving c ξ ζ μ) :
    Measurable fun ω => area α 1 ωm (ξ ω) (ζ ω) := by
  exact ENNReal.measurable_toReal.comp (measurable_genLimit_one hξ)

theorem IsStanding.ae_genLimit_lt_top (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    ∀ᵐ ω ∂μ, genLimit α 1 (ξ ω) (ζ ω) ωm < ⊤ := by
  have hlin : ∫⁻ ω, genLimit α 1 (ξ ω) (ζ ω) ωm ∂μ = 1 :=
    N19.lintegral_unit_genLimit_eq_one hξ h.isLowerRoot h.isAdmissible α
  exact ae_lt_top (measurable_genLimit_one hξ) (by rw [hlin]; exact ENNReal.one_ne_top)

/-! ### Jump-count measurability for the positivity argument -/

private def dlocVal : DLoc → Path := fun f => f.1

private theorem leftLim_eq_of_restrict_eq {T : ℝ≥0} {f g : DLoc}
    (h : DLoc.restrict T f = DLoc.restrict T g) {s : ℝ≥0} (hs : s ≤ T) :
    Function.leftLim f.1 s = Function.leftLim g.1 s := by
  have hagree : ∀ t : ℝ≥0, t ≤ T → f.1 t = g.1 t := by
    intro t ht
    exact congrArg (fun p : D (T : ℝ) ℝ => p ⟨(t : ℝ), t.2, by exact_mod_cast ht⟩) h
  by_cases hs0 : s = 0
  · subst hs0
    rw [leftLim_eq_of_isBot (isBot_zero), leftLim_eq_of_isBot (isBot_zero), hagree 0 zero_le]
  · have hs0' : 0 < s := pos_iff_ne_zero.mpr hs0
    have hne : NeBot (𝓝[<] s) := nhdsLT_neBot_of_exists_lt ⟨0, hs0'⟩
    have hf_lim := f.2.tendsto_nhdsLT_leftLim s
    have hg_lim : Tendsto g.1 (𝓝[<] s) (𝓝 (Function.leftLim f.1 s)) := by
      refine hf_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hagree t (le_trans (le_of_lt ht) hs)
    exact (leftLim_eq_of_tendsto (h := hne) hg_lim).symm

private theorem signedJump_eq_of_restrict_eq {T : ℝ≥0} {f g : DLoc}
    (h : DLoc.restrict T f = DLoc.restrict T g) {s : ℝ≥0} (hs : s ≤ T) :
    signedJump f.1 s = signedJump g.1 s := by
  unfold signedJump
  have hagree : f.1 s = g.1 s := by
    exact congrArg (fun p : D (T : ℝ) ℝ => p ⟨(s : ℝ), s.2, by exact_mod_cast hs⟩) h
  rw [hagree, leftLim_eq_of_restrict_eq h hs]

private theorem jumpMarkMeasure_Ioc_eq_of_restrict_eq {T : ℝ≥0} {f g : DLoc}
    (h : DLoc.restrict T f = DLoc.restrict T g) :
    N4.jumpMarkMeasure f (Ioc 0 T ×ˢ Iio 0) = N4.jumpMarkMeasure g (Ioc 0 T ×ˢ Iio 0) := by
  have hA : MeasurableSet (Ioc (0 : ℝ≥0) T ×ˢ (Iio (0 : ℝ) : Set ℝ)) :=
    measurableSet_Ioc.prod measurableSet_Iio
  rw [N4.jumpMarkMeasure_apply f hA, N4.jumpMarkMeasure_apply g hA]
  rw [tsum_subtype (jumpTimes f.1)
      (fun s => (Ioc 0 T ×ˢ Iio 0).indicator 1 (s, signedJump f.1 s)),
    tsum_subtype (jumpTimes g.1)
      (fun s => (Ioc 0 T ×ˢ Iio 0).indicator 1 (s, signedJump g.1 s))]
  apply tsum_congr
  intro s
  by_cases hs : s ∈ Ioc (0 : ℝ≥0) T
  · have hsj := signedJump_eq_of_restrict_eq h hs.2
    have hjump : s ∈ jumpTimes f.1 ↔ s ∈ jumpTimes g.1 := by
      simp only [jumpTimes, Set.mem_ofPred_eq, hs.1, true_and]
      rw [hsj]
    by_cases hmem : s ∈ jumpTimes f.1
    · have hmem' : s ∈ jumpTimes g.1 := hjump.mp hmem
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem', hsj]
    · have hmem' : s ∉ jumpTimes g.1 := fun h' => hmem (hjump.mpr h')
      simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
  · have hL : (jumpTimes f.1).indicator (fun s =>
        (Ioc 0 T ×ˢ Iio 0).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, signedJump f.1 s)) s = 0 := by
      by_cases hmem : s ∈ jumpTimes f.1
      · rw [Set.indicator_of_mem hmem]
        exact Set.indicator_of_notMem (by intro hm; exact hs hm.1) 1
      · exact Set.indicator_of_notMem hmem _
    have hR : (jumpTimes g.1).indicator (fun s =>
        (Ioc 0 T ×ˢ Iio 0).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (s, signedJump g.1 s)) s = 0 := by
      by_cases hmem : s ∈ jumpTimes g.1
      · rw [Set.indicator_of_mem hmem]
        exact Set.indicator_of_notMem (by intro hm; exact hs hm.1) 1
      · exact Set.indicator_of_notMem hmem _
    rw [hL, hR]

private theorem measurable_restrict_rawFiltration (T : ℝ≥0) :
    Measurable[DLoc.rawFiltration T] (DLoc.restrict T) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (DLoc.restrict T) inferInstance ≤
    ⨆ t ≤ T, MeasurableSpace.comap (DLoc.eval t) inferInstance
  rw [BGW.Skorokhod.measurableSpace_eq_iSup_comap_eval (T := (T : ℝ)) (E := ℝ)
    (S := univ) dense_univ T.2 (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def, mem_univ, iSup_true]
  intro t
  let u : ℝ≥0 := ⟨t, t.2.1⟩
  have hu : u ≤ T := by exact_mod_cast t.2.2
  exact le_iSup_of_le u (le_iSup_of_le hu le_rfl)

private theorem measurable_jumpMarkMeasure_Ioc_rawFiltration (T : ℝ≥0) :
    Measurable[DLoc.rawFiltration T]
      (fun f : DLoc => N4.jumpMarkMeasure f (Ioc 0 T ×ˢ Iio 0)) := by
  have hA : MeasurableSet (Ioc (0 : ℝ≥0) T ×ˢ (Iio (0 : ℝ) : Set ℝ)) :=
    measurableSet_Ioc.prod measurableSet_Iio
  have h1 : Measurable (fun f : D (T : ℝ) ℝ =>
      N4.jumpMarkMeasure (BGW.Skorokhod.extendToDLoc T f) (Ioc 0 T ×ˢ Iio 0)) :=
    (Measure.measurable_coe hA).comp
      (N4.measurable_jumpMarkMeasure.comp (BGW.Skorokhod.measurable_extendToDLoc T))
  have h2 : Measurable[DLoc.rawFiltration T] (DLoc.restrict T) :=
    measurable_restrict_rawFiltration T
  have hfun : (fun f : DLoc => N4.jumpMarkMeasure f (Ioc 0 T ×ˢ Iio 0)) =
      (fun f : D (T : ℝ) ℝ => N4.jumpMarkMeasure (BGW.Skorokhod.extendToDLoc T f)
        (Ioc 0 T ×ˢ Iio 0)) ∘ DLoc.restrict T := by
    funext f
    exact (jumpMarkMeasure_Ioc_eq_of_restrict_eq (f := BGW.Skorokhod.extendToDLoc T (DLoc.restrict T f))
      (g := f) (by rw [BGW.Skorokhod.restrict_extendToDLoc])).symm
  rw [hfun]
  exact h1.comp h2

private theorem measure_eq_of_map_val_eq {ν₁ ν₂ : Measure DLoc}
    (h : ν₁.map dlocVal = ν₂.map dlocVal) : ν₁ = ν₂ := by
  have hspace : (inferInstance : MeasurableSpace DLoc) =
      MeasurableSpace.comap dlocVal (inferInstance : MeasurableSpace Path) := by
    apply le_antisymm
    · change (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
      apply iSup_le; intro t
      rw [show DLoc.eval t = (fun y : Path => y t) ∘ dlocVal from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      apply iSup_le; intro t
      rw [MeasurableSpace.comap_comp]
      change MeasurableSpace.comap (DLoc.eval t) (inferInstance : MeasurableSpace ℝ) ≤
        (inferInstance : MeasurableSpace DLoc)
      exact le_iSup (fun t : ℝ≥0 => MeasurableSpace.comap (DLoc.eval t) inferInstance) t
  have hval : Measurable dlocVal := by
    rw [measurable_iff_comap_le]
    exact hspace.symm.le
  ext s hs
  have hs' : MeasurableSet[MeasurableSpace.comap dlocVal
      (inferInstance : MeasurableSpace Path)] s := by
    rw [← hspace]; exact hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  rw [← Measure.map_apply hval ht, h, Measure.map_apply hval ht]

private theorem indep_rawPast_shift_local {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ) (a : ℝ≥0) :
    Indep ((DLoc.rawFiltration a).comap (N4.driverPath hξ))
      (MeasurableSpace.comap (fun ω => DLoc.shift a (N4.driverPath hξ ω)) inferInstance) μ := by
  let past (ω : Ω) (s : Set.Iic a) := ξ ω s
  let future (ω : Ω) (u : ℝ≥0) := ξ ω (a + u) - ξ ω a
  apply indep_of_indep_of_le (N4.indepFun_process_shift hξ a)
  · change MeasurableSpace.comap (N4.driverPath hξ)
      (⨆ s ≤ a, MeasurableSpace.comap (DLoc.eval s) inferInstance) ≤
      MeasurableSpace.comap past inferInstance
    simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp]
    intro s hs
    let r : Iic a := ⟨s, hs⟩
    change MeasurableSpace.comap ((fun x : Iic a → ℝ => x r) ∘ past) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply r).comap_le
  · change MeasurableSpace.comap (fun ω => DLoc.shift a (N4.driverPath hξ ω))
      (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
      MeasurableSpace.comap future inferInstance
    rw [MeasurableSpace.comap_iSup, iSup_le_iff]
    intro t
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap ((fun x : Path => x t) ∘ future) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le

private theorem measurable_dlocVal : Measurable dlocVal := by
  have hspace : (inferInstance : MeasurableSpace DLoc) =
      MeasurableSpace.comap dlocVal (inferInstance : MeasurableSpace Path) := by
    apply le_antisymm
    · change (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
      apply iSup_le; intro t
      rw [show DLoc.eval t = (fun y : Path => y t) ∘ dlocVal from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le
    · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      apply iSup_le; intro t
      rw [MeasurableSpace.comap_comp]
      change MeasurableSpace.comap (DLoc.eval t) (inferInstance : MeasurableSpace ℝ) ≤
        (inferInstance : MeasurableSpace DLoc)
      exact le_iSup (fun t : ℝ≥0 => MeasurableSpace.comap (DLoc.eval t) inferInstance) t
  rw [measurable_iff_comap_le]
  exact hspace.symm.le

private noncomputable def countT (T : ℝ≥0) (f : DLoc) : ℝ≥0∞ :=
  N4.jumpMarkMeasure f (Ioc 0 T ×ˢ Iio 0)

private noncomputable def totalCount (f : DLoc) : ℝ≥0∞ :=
  ⨆ n : ℕ, countT (n : ℝ≥0) f

private theorem measurable_countT (T : ℝ≥0) : Measurable (countT T) :=
  (Measure.measurable_coe (measurableSet_Ioc.prod measurableSet_Iio)).comp
    N4.measurable_jumpMarkMeasure

private theorem measurable_totalCount : Measurable totalCount :=
  Measurable.iSup fun n => measurable_countT n

private theorem countT_eq_encard (T : ℝ≥0) (f : DLoc) :
    countT T f = ({s : ℝ≥0 | s ∈ jumpTimes f.1 ∧ s ∈ Ioc 0 T ∧
      signedJump f.1 s < 0}.encard : ℝ≥0∞) := by
  unfold countT
  rw [N4.jumpMarkMeasure_apply f (measurableSet_Ioc.prod measurableSet_Iio)]
  let S : Set (jumpTimes f.1) := {s | s.1 ∈ Ioc 0 T ∧ signedJump f.1 s.1 < 0}
  have hstep : (∑' s : jumpTimes f.1, (Ioc 0 T ×ˢ Iio 0).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞)
      (s.1, signedJump f.1 s.1)) = (S.encard : ℝ≥0∞) := by
    rw [← ENNReal.tsum_set_one]
    rw [show (∑' _ : S, (1 : ℝ≥0∞)) = ∑' s : jumpTimes f.1, S.indicator 1 s from
      tsum_subtype S (1 : jumpTimes f.1 → ℝ≥0∞)]
    apply tsum_congr
    intro s
    by_cases hs : s ∈ S
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show
        (s.1, signedJump f.1 s.1) ∈ Ioc 0 T ×ˢ Iio 0 from hs)]
      rfl
    · rw [Set.indicator_of_notMem hs]
      have hnot : (s.1, signedJump f.1 s.1) ∉ Ioc 0 T ×ˢ Iio 0 := fun hm => hs hm
      rw [Set.indicator_of_notMem hnot]
  rw [hstep]
  congr 1
  let e : S ≃ {s : ℝ≥0 | s ∈ jumpTimes f.1 ∧ s ∈ Ioc 0 T ∧ signedJump f.1 s < 0} :=
    { toFun := fun s => ⟨s.1.1, s.1.2, s.2.1, s.2.2⟩
      invFun := fun s => ⟨⟨s.1, s.2.1⟩, s.2.2.1, s.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact encard_congr e

private theorem countT_eq_zero_iff {T : ℝ≥0} {f : DLoc} :
    countT T f = 0 ↔ ∀ s : ℝ≥0, 0 < s → s ≤ T → 0 ≤ signedJump f.1 s := by
  unfold countT
  rw [N4.jumpMarkMeasure_apply f (measurableSet_Ioc.prod measurableSet_Iio), ENNReal.tsum_eq_zero]
  constructor
  · intro h s hs0 hsT
    by_contra hneg
    have hneg' : signedJump f.1 s < 0 := lt_of_not_ge hneg
    have hmem : s ∈ jumpTimes f.1 := ⟨hs0, ne_of_lt hneg'⟩
    have hterm := h ⟨s, hmem⟩
    rw [Set.indicator_of_mem (show (s, signedJump f.1 s) ∈ Ioc 0 T ×ˢ Iio 0 from
      ⟨⟨hs0, hsT⟩, hneg'⟩)] at hterm
    exact one_ne_zero hterm
  · intro h s
    by_cases hmem : (s.1, signedJump f.1 s.1) ∈ Ioc 0 T ×ˢ Iio 0
    · have hs0 : 0 < s.1 := hmem.1.1
      have hsT : s.1 ≤ T := hmem.1.2
      exact absurd hmem.2 (not_lt.mpr (h s.1 hs0 hsT))
    · exact Set.indicator_of_notMem hmem 1

private theorem totalCount_eq_zero_iff {f : DLoc} :
    totalCount f = 0 ↔ ∀ s : ℝ≥0, 0 < s → 0 ≤ signedJump f.1 s := by
  unfold totalCount
  have hsup : (⨆ n : ℕ, countT (n : ℝ≥0) f) = 0 ↔ ∀ n : ℕ, countT (n : ℝ≥0) f = 0 := by
    constructor
    · intro h n
      exact le_antisymm ((le_iSup (fun n : ℕ => countT (n : ℝ≥0) f) n).trans h.le) zero_le
    · intro h
      exact le_antisymm (iSup_le fun n => (h n).le) zero_le
  rw [hsup]
  simp_rw [countT_eq_zero_iff]
  constructor
  · intro h s hs0
    let n : ℕ := ⌈(s : ℝ)⌉₊
    have hn : s ≤ (n : ℝ≥0) := by
      apply NNReal.coe_le_coe.mp
      simpa [n] using Nat.le_ceil (s : ℝ)
    exact h n s hs0 hn
  · intro h n s hs0 _
    exact h s hs0

private theorem totalCount_zero_iff_split (f : DLoc) :
    totalCount f = 0 ↔ countT 1 f = 0 ∧ totalCount (DLoc.shift 1 f) = 0 := by
  rw [totalCount_eq_zero_iff, countT_eq_zero_iff, totalCount_eq_zero_iff]
  constructor
  · intro h
    refine ⟨fun s hs0 _ => h s hs0, fun u hu0 => ?_⟩
    rw [show signedJump (DLoc.shift 1 f).1 u = signedJump f.1 (1 + u) from
      N4.signedJump_shift f 1 hu0]
    exact h (1 + u) (by positivity)
  · rintro ⟨h1, h2⟩ s hs0
    rcases le_or_gt s 1 with hs1 | hs1
    · exact h1 s hs0 hs1
    · have hu0 : 0 < s - 1 := tsub_pos_of_lt hs1
      have hsu : 1 + (s - 1) = s := add_tsub_cancel_of_le hs1.le
      have h2' := h2 (s - 1) hu0
      rw [N4.signedJump_shift f 1 hu0, hsu] at h2'
      exact h2'

private theorem map_driverPath_shift_eq {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ) :
    μ.map (N4.driverPath hξ) =
      μ.map (fun ω => DLoc.shift 1 (N4.driverPath hξ ω)) := by
  apply measure_eq_of_map_val_eq
  have hshift_meas : Measurable (fun ω => DLoc.shift 1 (N4.driverPath hξ ω)) :=
    (DLoc.measurable_shift_fixed 1).comp (N4.measurable_driverPath hξ)
  rw [Measure.map_map measurable_dlocVal (N4.measurable_driverPath hξ),
    Measure.map_map measurable_dlocVal hshift_meas]
  have hpath := N6.driverPathLaw_eq hξ (N4.isDriver_shift hξ 1)
  exact hpath

theorem IsStanding.ae_genLimit_pos (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    ∀ᵐ ω ∂μ, 0 < genLimit α 1 (ξ ω) (ζ ω) ωm := by
  have hm := h.isLowerRoot
  have ha := h.isAdmissible
  have hroot : c.IsRoot ωm := ⟨hm.1.le, hm.2.2.1⟩
  have h0 := hξ.isDriver []
  let H : Ω → DLoc := N4.driverPath h0
  let G : Ω → ℝ≥0∞ := fun ω => genLimit α 1 (ξ ω) (ζ ω) ωm
  let W : Ω → ℕ → ℝ≥0∞ := fun ω j =>
    ENNReal.ofReal (negJumpSize (cell α 1 (ξ ω) (ζ ω) []) j ^ ωm)
  let ν : Measure ℝ≥0∞ := μ.map G
  have : IsProbabilityMeasure μ := h0.isProbabilityMeasure
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  -- Infinite expected count of negative jumps in the unit window.
  have hcount_int : ∫⁻ ω, countT 1 (H ω) ∂μ = ⊤ := by
    have hmean := N4.mean_jumpMarkMeasure_initial h0 1 (C := Iio 0) measurableSet_Iio
    simpa [countT, H, h.levy_Iio] using hmean
  have hcount_meas : Measurable fun ω => countT 1 (H ω) :=
    (measurable_countT 1).comp (N4.measurable_driverPath h0)
  have hcount_lt_one : μ {ω | countT 1 (H ω) = 0} < 1 := by
    have hmeas : MeasurableSet {ω | countT 1 (H ω) = 0} :=
      hcount_meas (measurableSet_singleton 0)
    have hne : μ {ω | countT 1 (H ω) = 0} ≠ 1 := by
      intro h1
      have hae : ∀ᵐ ω ∂μ, countT 1 (H ω) = 0 := (mem_ae_iff_prob_eq_one hmeas).mpr h1
      have hzero : ∫⁻ ω, countT 1 (H ω) ∂μ = 0 := lintegral_eq_zero_of_ae_eq_zero hae
      rw [hcount_int] at hzero
      exact ENNReal.top_ne_zero hzero
    exact lt_of_le_of_ne prob_le_one hne
  have htwo_pos : 0 < μ {ω | 1 < countT 1 (H ω)} := by
    by_contra hnot
    have hzero_meas : μ {ω | 1 < countT 1 (H ω)} = 0 :=
      le_antisymm (le_of_not_gt hnot) zero_le
    have hae_le : ∀ᵐ ω ∂μ, countT 1 (H ω) ≤ 1 := by
      rw [ae_iff]
      have hset : {ω | ¬ countT 1 (H ω) ≤ 1} = {ω | 1 < countT 1 (H ω)} := by
        ext ω; exact not_le
      rw [hset]; exact hzero_meas
    have hle : ∫⁻ ω, countT 1 (H ω) ∂μ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ :=
      lintegral_mono_ae hae_le
    rw [lintegral_const, measure_univ, mul_one, hcount_int] at hle
    exact ENNReal.one_lt_top.not_ge hle
  -- 0-1 law: the driver has at least one negative jump almost surely.
  have htotal_zero : μ {ω | totalCount (H ω) = 0} = 0 := by
    let s : Set Ω := {ω | countT 1 (H ω) = 0}
    let t : Set Ω := {ω | totalCount (DLoc.shift 1 (H ω)) = 0}
    have hsP : MeasurableSet[(DLoc.rawFiltration 1).comap H] s :=
      ⟨_, measurable_jumpMarkMeasure_Ioc_rawFiltration 1 (measurableSet_singleton 0), rfl⟩
    have htQ : MeasurableSet[MeasurableSpace.comap
        (fun ω => DLoc.shift 1 (H ω)) inferInstance] t :=
      ⟨_, measurable_totalCount (measurableSet_singleton 0), rfl⟩
    have hset : {ω | totalCount (H ω) = 0} = s ∩ t := by
      ext ω
      simp only [s, t, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact totalCount_zero_iff_split (H ω)
    have hshift : μ t = μ {ω | totalCount (H ω) = 0} := by
      let B : Set DLoc := {f | totalCount f = 0}
      have hB : MeasurableSet B := measurable_totalCount (measurableSet_singleton 0)
      have hmap := congrArg (fun ν' : Measure DLoc => ν' B) (map_driverPath_shift_eq h0)
      rw [Measure.map_apply (N4.measurable_driverPath h0) hB] at hmap
      have hshift_meas : Measurable (fun ω => DLoc.shift 1 (H ω)) :=
        (DLoc.measurable_shift_fixed 1).comp (N4.measurable_driverPath h0)
      rw [Measure.map_apply hshift_meas hB] at hmap
      exact hmap.symm
    have hind := indep_rawPast_shift_local h0 1
    have hprod : μ (s ∩ t) = μ s * μ t :=
      (hind.indepSet_of_measurableSet hsP htQ).measure_inter_eq_mul
    have ha_eq : μ {ω | totalCount (H ω) = 0} =
        μ s * μ {ω | totalCount (H ω) = 0} := by
      calc μ {ω | totalCount (H ω) = 0} = μ (s ∩ t) := by rw [hset]
        _ = μ s * μ t := hprod
        _ = μ s * μ {ω | totalCount (H ω) = 0} := by rw [hshift]
    have ha_top : μ {ω | totalCount (H ω) = 0} ≠ ⊤ :=
      (prob_le_one.trans_lt ENNReal.one_lt_top).ne
    by_contra ha_ne
    have ha_pos : 0 < μ {ω | totalCount (H ω) = 0} := pos_iff_ne_zero.mpr ha_ne
    have hps : μ s = 1 := by
      have h' : μ {ω | totalCount (H ω) = 0} * μ s =
          μ {ω | totalCount (H ω) = 0} * 1 := by
        rw [mul_one, mul_comm _ (μ s)]
        exact ha_eq.symm
      exact (ENNReal.mul_right_inj ha_pos.ne' ha_top).mp h'
    exact hcount_lt_one.ne hps
  have h_ae_jump : ∀ᵐ ω ∂μ, ∃ s : ℝ≥0, 0 < s ∧ signedJump (ξ ω []) s < 0 := by
    rw [ae_iff]
    have hset : {ω | ¬ ∃ s : ℝ≥0, 0 < s ∧ signedJump (ξ ω []) s < 0} =
        {ω | totalCount (H ω) = 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, not_exists, not_and]
      rw [totalCount_eq_zero_iff]
      constructor
      · intro hn s hs0
        exact le_of_not_gt (fun hlt => hn s hs0 hlt)
      · intro h s hs0 hlt
        exact (not_lt_of_ge (h s hs0)) hlt
    rw [hset]
    exact htotal_zero
  have h_ae_zeta_top : ∀ᵐ ω ∂μ, ζ ω [] = ⊤ := by
    have h1 (n : ℕ) : ∀ᵐ ω ∂μ, (n : ℝ≥0∞) < ζ ω [] := by
      have hmeas : MeasurableSet {ω | (n : ℝ≥0∞) < ζ ω []} :=
        measurableSet_lt measurable_const h0.measurable_lifetime
      have hgt := h0.lifetime_gt n
      rw [h.killing_eq] at hgt
      exact (mem_ae_iff_prob_eq_one hmeas).mpr (by simpa using hgt)
    filter_upwards [ae_all_iff.mpr h1] with ω hω
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    let m : ℕ := ⌈(r : ℝ)⌉₊
    have hrm : (r : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    calc (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
      _ ≤ ENNReal.ofReal (m : ℝ) := ENNReal.ofReal_le_ofReal hrm
      _ = (m : ℝ≥0∞) := by simp
      _ ≤ ζ ω [] := (hω m).le
  have h_ae_powsum : ∀ᵐ ω ∂μ, jumpPowerSum (cell α 1 (ξ ω) (ζ ω) []) ωm ⊤ ≠ ⊤ := by
    filter_upwards [N6.ae_cell_jumpPowerSum_ne_top hξ hroot ha.1 α 1] with ω hω
    exact hω []
  have jump_to_W_rank : ∀ ω (s : ℝ≥0), 0 < s → signedJump (ξ ω []) s < 0 → (s : ℝ≥0∞) < ζ ω [] →
      jumpPowerSum (cell α 1 (ξ ω) (ζ ω) []) ωm ⊤ ≠ ⊤ →
      ∃ j : ℕ, IsRankedNegJump (cell α 1 (ξ ω) (ζ ω) []) j (N5.eventTime α 1 (ξ ω []) s) ∧
        W ω j ≠ 0 := by
    intro ω s hs0 hsj hsζ hpowsum
    have hcad : IsCadlag (ξ ω []) := h0.cadlag ω
    have hpos : 0 < negJump (cellProcess α 1 (ξ ω []) (ζ ω [])) (N5.eventTime α 1 (ξ ω []) s) := by
      rw [N5.negJump_eventTime_pos_iff (α := α) hcad zero_lt_one hs0 hsζ]
      exact hsj
    have hcell : cell α 1 (ξ ω) (ζ ω) [] = cellProcess α 1 (ξ ω []) (ζ ω []) := rfl
    rw [← hcell] at hpos
    obtain ⟨j, hj⟩ := N6.exists_rank_of_jumpPowerSum_ne_top (q := ωm) hm.1.le hpowsum hpos
    refine ⟨j, hj, ?_⟩
    have hsize : 0 < negJumpSize (cell α 1 (ξ ω) (ζ ω) []) j := by
      rw [N6.negJumpSize_of_rank hj]
      exact hj.1
    exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hsize ωm)).ne'
  have h_ae_W : ∀ᵐ ω ∂μ, ∃ j : ℕ, W ω j ≠ 0 := by
    filter_upwards [h_ae_jump, h_ae_zeta_top, h_ae_powsum] with ω hjump hζ hpowsum
    obtain ⟨s, hs0, hsj⟩ := hjump
    obtain ⟨j, _, hj⟩ := jump_to_W_rank ω s hs0 hsj (by rw [hζ]; exact ENNReal.coe_lt_top) hpowsum
    exact ⟨j, hj⟩
  let E : Set Ω := {ω | ∃ j₁ j₂, j₁ ≠ j₂ ∧ W ω j₁ ≠ 0 ∧ W ω j₂ ≠ 0}
  have hWm (j : ℕ) : Measurable fun w => W w j := by
    simpa only [W, birthWeight_eq_ofReal_rpow h.pos] using
      N19.measurable_birthWeight hξ α 1 ωm [j]
  have hWne (j : ℕ) : MeasurableSet {ω | W ω j ≠ 0} :=
    (hWm j) (measurableSet_singleton 0).compl
  have hE_meas : MeasurableSet E := by
    have h : E = ⋃ p : ℕ × ℕ, {ω | p.1 ≠ p.2 ∧ W ω p.1 ≠ 0 ∧ W ω p.2 ≠ 0} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨a, b, hne, ha, hb⟩
        exact ⟨(a, b), hne, ha, hb⟩
      · rintro ⟨⟨a, b⟩, hne, ha, hb⟩
        exact ⟨a, b, hne, ha, hb⟩
    rw [h]
    exact MeasurableSet.iUnion fun p => by
      by_cases hne : p.1 ≠ p.2
      · have hset : {ω | p.1 ≠ p.2 ∧ W ω p.1 ≠ 0 ∧ W ω p.2 ≠ 0} =
            {ω | W ω p.1 ≠ 0 ∧ W ω p.2 ≠ 0} := by ext ω; simp [hne]
        rw [hset]
        exact (hWne p.1).inter (hWne p.2)
      · have hset : {ω | p.1 ≠ p.2 ∧ W ω p.1 ≠ 0 ∧ W ω p.2 ≠ 0} = ∅ := by
          ext ω; simp [hne]
        rw [hset]
        exact MeasurableSet.empty
  have hE_pos : 0 < μ E := by
    let N : Set Ω := {ω | ζ ω [] ≠ ⊤} ∪
      {ω | jumpPowerSum (cell α 1 (ξ ω) (ζ ω) []) ωm ⊤ = ⊤}
    have hN_zero : μ N = 0 := by
      apply measure_union_null
      · have hset : {ω | ζ ω [] ≠ ⊤} = {ω | ¬ ζ ω [] = ⊤} := by ext ω; simp
        rw [hset]
        exact ae_iff.mp h_ae_zeta_top
      · have hp_ae : ∀ᵐ ω ∂μ, jumpPowerSum (cell α 1 (ξ ω) (ζ ω) []) ωm ⊤ ≠ ⊤ := h_ae_powsum
        have hset : {ω | jumpPowerSum (cell α 1 (ξ ω) (ζ ω) []) ωm ⊤ = ⊤} =
            {ω | ¬ jumpPowerSum (cell α 1 (ξ ω) (ζ ω) []) ωm ⊤ ≠ ⊤} := by
          ext ω; simp
        rw [hset]
        exact ae_iff.mp hp_ae
    have hsub : {ω | 1 < countT 1 (H ω)} ⊆ E ∪ N := by
      intro ω hω
      by_cases hζ : ζ ω [] = ⊤
      · by_cases hp : jumpPowerSum (cell α 1 (ξ ω) (ζ ω) []) ωm ⊤ ≠ ⊤
        · left
          have hω' : (1 : ℝ≥0∞) < countT 1 (H ω) := hω
          rw [countT_eq_encard 1 (H ω)] at hω'
          have hS : 1 < ({s : ℝ≥0 | s ∈ jumpTimes (H ω).1 ∧ s ∈ Ioc 0 1 ∧
              signedJump (H ω).1 s < 0}).encard := by
            by_contra hle
            have hle' : (({s : ℝ≥0 | s ∈ jumpTimes (H ω).1 ∧ s ∈ Ioc 0 1 ∧
                signedJump (H ω).1 s < 0}).encard : ℝ≥0∞) ≤ 1 := by
              exact_mod_cast le_of_not_gt hle
            exact (not_le_of_gt hω') hle'
          obtain ⟨s₁, s₂, hs₁, hs₂, hne⟩ := Set.one_lt_encard_iff.mp hS
          have hmem1 := hs₁
          have hmem2 := hs₂
          simp only [Set.mem_ofPred_eq] at hmem1 hmem2
          obtain ⟨j₁, hr₁, hj₁⟩ := jump_to_W_rank ω s₁ hmem1.2.1.1 hmem1.2.2
            (by rw [hζ]; exact ENNReal.coe_lt_top) hp
          obtain ⟨j₂, hr₂, hj₂⟩ := jump_to_W_rank ω s₂ hmem2.2.1.1 hmem2.2.2
            (by rw [hζ]; exact ENNReal.coe_lt_top) hp
          refine ⟨j₁, j₂, ?_, hj₁, hj₂⟩
          intro heq
          apply hne
          rw [heq] at hr₁
          exact (N5.eventTime_strictMono (h0.cadlag ω) zero_lt_one).injective
            (N6.isRankedNegJump_unique hr₁ hr₂)
        · right; exact Or.inr (by simpa using hp)
      · right; exact Or.inl hζ
    have hEN : μ (E ∪ N) = μ E := le_antisymm
      ((measure_union_le E N).trans (by rw [hN_zero, add_zero]))
      (measure_mono (Set.subset_union_left))
    exact lt_of_lt_of_le htwo_pos ((measure_mono hsub).trans hEN.le)
  have hsm : C67.areaSmoothingLaw μ W ν = ν := by
    have hlaw := C67.genLimit_areaSmoothingLaw hξ hm ha α
    dsimp only at hlaw
    rw [C67.areaSmoothingLaw] at hlaw
    have hf : (fun z : Ω × (ℕ → ℝ≥0∞) =>
        ∑' j, N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 ωm z.1 [j] * z.2 j) =
        (fun z : Ω × (ℕ → ℝ≥0∞) => ∑' j, W z.1 j * z.2 j) := by
      funext z
      refine tsum_congr fun j => ?_
      rw [birthWeight_eq_ofReal_rpow h.pos z.1 j]
    rw [hf] at hlaw
    simpa only [C67.areaSmoothingLaw, G, ν] using hlaw
  let η : Measure (ℕ → ℝ≥0∞) := Measure.infinitePi fun _ : ℕ => ν
  have : IsProbabilityMeasure η := inferInstance
  let f : Ω → ℝ≥0∞ := fun w => η {z : ℕ → ℝ≥0∞ | ∑' j, W w j * z j = 0}
  let q : ℝ≥0∞ := ν {0}
  have hsum_meas : Measurable (fun z : Ω × (ℕ → ℝ≥0∞) => ∑' j, W z.1 j * z.2 j) :=
    Measurable.tsum fun j => ((hWm j).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)
  have hmeas_set : MeasurableSet {z : Ω × (ℕ → ℝ≥0∞) | ∑' j, W z.1 j * z.2 j = 0} :=
    hsum_meas (measurableSet_singleton 0)
  have hq_eq : q = ∫⁻ w, f w ∂μ := by
    have h0eq : ν {0} = (μ.prod η) {z : Ω × (ℕ → ℝ≥0∞) |
        ∑' j, W z.1 j * z.2 j = 0} := by
      have h := congrArg (fun τ : Measure ℝ≥0∞ => τ {0}) hsm
      rw [C67.areaSmoothingLaw, Measure.map_apply hsum_meas (measurableSet_singleton 0)] at h
      exact h.symm
    change ν {0} = ∫⁻ w, f w ∂μ
    rw [h0eq, Measure.prod_apply hmeas_set]
    rfl
  have hq_lt_one : q < 1 := by
    refine lt_of_le_of_ne prob_le_one ?_
    intro hq1
    have hmeasG : MeasurableSet {ω | G ω = 0} :=
      (measurable_genLimit_one hξ) (measurableSet_singleton 0)
    have hGzero : ∀ᵐ ω ∂μ, G ω = 0 := by
      have hν0 : ν {0} = 1 := hq1
      have hpre : ν {0} = μ {ω | G ω = 0} := by
        unfold ν
        rw [Measure.map_apply (measurable_genLimit_one hξ) (measurableSet_singleton 0)]
        rfl
      rw [hpre] at hν0
      exact (mem_ae_iff_prob_eq_one hmeasG).mpr hν0
    have hlint : ∫⁻ ω, G ω ∂μ = 0 := lintegral_eq_zero_of_ae_eq_zero hGzero
    have hlin1 := N19.lintegral_unit_genLimit_eq_one hξ hm ha α
    rw [hlin1] at hlint
    exact one_ne_zero hlint
  have hf_le_q (w : Ω) (hW : ∃ j, W w j ≠ 0) : f w ≤ q := by
    obtain ⟨j, hj⟩ := hW
    refine le_trans (b := η {z : ℕ → ℝ≥0∞ | z j = 0}) (measure_mono ?_) ?_
    · intro z hz
      simp only [Set.mem_ofPred_eq] at hz ⊢
      have hterm : W w j * z j = 0 :=
        le_antisymm (by rw [← hz]; exact ENNReal.le_tsum (f := fun j => W w j * z j) j) zero_le
      exact (mul_eq_zero.mp hterm).resolve_left hj
    · have hset : {z : ℕ → ℝ≥0∞ | z j = 0} = Set.pi ({j} : Finset ℕ) (fun _ => {0}) := by
        ext z; simp
      rw [hset]
      change Measure.infinitePi (fun _ : ℕ => ν)
        (Set.pi ({j} : Finset ℕ) (fun _ => ({0} : Set ℝ≥0∞))) ≤ q
      rw [Measure.infinitePi_pi (μ := fun _ : ℕ => ν) (fun _ _ => measurableSet_singleton 0)]
      simp [q]
  have hf_le_q2 (w : Ω) (hW : ∃ j₁ j₂, j₁ ≠ j₂ ∧ W w j₁ ≠ 0 ∧ W w j₂ ≠ 0) :
      f w ≤ q ^ 2 := by
    obtain ⟨j₁, j₂, hne, h₁, h₂⟩ := hW
    refine le_trans (b := η {z : ℕ → ℝ≥0∞ | z j₁ = 0 ∧ z j₂ = 0}) (measure_mono ?_) ?_
    · intro z hz
      simp only [Set.mem_ofPred_eq] at hz ⊢
      constructor
      · have hterm : W w j₁ * z j₁ = 0 :=
          le_antisymm (by rw [← hz]; exact ENNReal.le_tsum (f := fun j => W w j * z j) j₁) zero_le
        exact (mul_eq_zero.mp hterm).resolve_left h₁
      · have hterm : W w j₂ * z j₂ = 0 :=
          le_antisymm (by rw [← hz]; exact ENNReal.le_tsum (f := fun j => W w j * z j) j₂) zero_le
        exact (mul_eq_zero.mp hterm).resolve_left h₂
    · have hset : {z : ℕ → ℝ≥0∞ | z j₁ = 0 ∧ z j₂ = 0} =
          Set.pi ({j₁, j₂} : Finset ℕ) (fun _ => {0}) := by
        ext z; simp
      rw [hset]
      change Measure.infinitePi (fun _ : ℕ => ν)
        (Set.pi ({j₁, j₂} : Finset ℕ) (fun _ => ({0} : Set ℝ≥0∞))) ≤ q ^ 2
      rw [Measure.infinitePi_pi (μ := fun _ : ℕ => ν) (fun _ _ => measurableSet_singleton 0)]
      rw [Finset.prod_pair hne, sq]
  by_contra hGpos
  have hq_pos : 0 < q := by
    by_contra hq_zero
    have hq0 : q = 0 := le_antisymm (le_of_not_gt hq_zero) zero_le
    have hpre : ν {0} = μ {ω | G ω = 0} := by
      unfold ν
      rw [Measure.map_apply (measurable_genLimit_one hξ) (measurableSet_singleton 0)]
      rfl
    have hq0' : ν {0} = 0 := hq0
    have hzero : μ {ω | G ω = 0} = 0 := by rwa [hpre] at hq0'
    have hae : ∀ᵐ ω ∂μ, G ω ≠ 0 := by
      rw [ae_iff]
      have hset : {ω | ¬ G ω ≠ 0} = {ω | G ω = 0} := by ext ω; simp
      rw [hset]; exact hzero
    have hpos_ae : ∀ᵐ ω ∂μ, 0 < G ω :=
      hae.mono fun ω hω => lt_of_le_of_ne bot_le (Ne.symm hω)
    exact hGpos hpos_ae
  have hq_sq_lt : q ^ 2 < q := by
    rw [sq]
    simpa using ENNReal.mul_lt_mul_left hq_pos.ne'
      (hq_lt_one.trans ENNReal.one_lt_top).ne hq_lt_one
  have hbound : q < q := by
    calc q = ∫⁻ w, f w ∂μ := hq_eq
      _ = (∫⁻ w in E, f w ∂μ) + (∫⁻ w in Eᶜ, f w ∂μ) := by
          rw [lintegral_add_compl f hE_meas]
      _ ≤ (∫⁻ w in E, q ^ 2 ∂μ) + (∫⁻ w in Eᶜ, q ∂μ) := by
          apply add_le_add
          · exact setLIntegral_mono' hE_meas (fun w hw => hf_le_q2 w hw)
          · exact lintegral_mono_ae (ae_restrict_of_ae (h_ae_W.mono fun w hw => hf_le_q w hw))
      _ = q ^ 2 * μ E + q * μ Eᶜ := by
          rw [setLIntegral_const, setLIntegral_const]
      _ < q * μ E + q * μ Eᶜ := by
          refine ENNReal.add_lt_add_right ?_
            (ENNReal.mul_lt_mul_left hE_pos.ne' (measure_ne_top μ E) hq_sq_lt)
          exact ENNReal.mul_ne_top (hq_lt_one.trans ENNReal.one_lt_top).ne (measure_ne_top μ Eᶜ)
      _ = q * (μ E + μ Eᶜ) := by rw [← mul_add]
      _ = q * 1 := by rw [measure_add_measure_compl hE_meas, measure_univ]
      _ = q := mul_one q
  exact lt_irrefl q hbound

theorem IsStanding.lintegral_genLimit (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    ∫⁻ ω, genLimit α 1 (ξ ω) (ζ ω) ωm ∂μ = 1 := by
  exact N19.lintegral_unit_genLimit_eq_one hξ h.isLowerRoot h.isAdmissible α

theorem IsStanding.lintegral_genLimit_rpow_lt_top (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ωp / ωm) :
    ∫⁻ ω, genLimit α 1 (ξ ω) (ζ ω) ωm ^ r ∂μ < ⊤ := by
  rcases hr0.eq_or_lt with h0 | hpos
  · subst h0
    have : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
    simp
  · exact N19.lintegral_genLimit_rpow_lt_top hξ h.isLowerRoot h.isAdmissible one_pos α hpos hr

theorem IsStanding.isProbabilityMeasure_areaLaw (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) : IsProbabilityMeasure (areaLaw α ωm μ ξ ζ) := by
  have _ := h.pos
  have : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  unfold areaLaw
  infer_instance

private theorem iIndepFun_map {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {μ : Measure Ω} {φ : Ω → A} (hφ : Measurable φ) {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {Y : ∀ i, A → β i} (hY : ∀ i, Measurable (Y i))
    (h : iIndepFun (fun i ω => Y i (φ ω)) μ) : iIndepFun Y (μ.map φ) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S sets hsets
  have hms : MeasurableSet (⋂ i ∈ S, Y i ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi => hY i (hsets i hi)
  rw [Measure.map_apply hφ hms]
  have hpre : φ ⁻¹' (⋂ i ∈ S, Y i ⁻¹' sets i) = ⋂ i ∈ S, (fun ω => Y i (φ ω)) ⁻¹' sets i := by
    ext ω; simp
  rw [hpre, h S (sets := sets) hsets]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Measure.map_apply hφ (hY i (hsets i hi))]
  rfl

private theorem indepFun_map {Ω A β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure Ω} {φ : Ω → A} (hφ : Measurable φ)
    {X : A → β} {Y : A → γ} (hX : Measurable X) (hY : Measurable Y)
    (h : IndepFun (fun ω => X (φ ω)) (fun ω => Y (φ ω)) μ) :
    IndepFun X Y (μ.map φ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  rw [Measure.map_apply hφ ((hX hs).inter (hY ht)), Measure.map_apply hφ (hX hs),
    Measure.map_apply hφ (hY ht)]
  exact h s t hs ht

private theorem hasIndepIncrements_map {Ω A T E : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace E] [AddCommGroup E] [MeasurableSub₂ E] [Preorder T] {μ : Measure Ω} {φ : Ω → A}
    (hφ : Measurable φ)
    {X : T → A → E} (hX : ∀ t, Measurable (X t))
    (h : HasIndepIncrements (fun t ω => X t (φ ω)) μ) : HasIndepIncrements X (μ.map φ) := by
  intro n t ht
  exact iIndepFun_map hφ (fun i => (hX (t i.succ)).sub (hX (t i.castSucc))) (h n t ht)

private theorem isClosed_zmultiples (b : ℝ) (hb : b ≠ 0) :
    IsClosed (AddSubgroup.zmultiples b : Set ℝ) := by
  have he : (AddSubgroup.zmultiples b : Set ℝ) = b • Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp only [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul,
      Set.mem_smul_set, Set.mem_range]
    aesop (add simp [mul_comm])
  rw [he]
  exact Real.isClosed_range_intCast.smul_of_ne_zero hb

private theorem measurableSet_lattice {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Path}
    (hX : ∀ ω, IsCadlag (X ω)) (hXm : ∀ t, Measurable fun ω => X ω t) (δ : ℝ) (hδ : δ ≠ 0) :
    MeasurableSet {ω | ∀ t : ℝ≥0, ∃ n : ℤ, X ω t = n * δ} := by
  let C : Set ℝ := AddSubgroup.zmultiples δ
  have hC : IsClosed C := isClosed_zmultiples δ hδ
  have hset : {ω | ∀ t : ℝ≥0, ∃ n : ℤ, X ω t = n * δ} =
      ⋂ q : ℚ, {ω | ∃ n : ℤ, X ω (⟨max (q : ℝ) 0, le_max_right _ _⟩ : ℝ≥0) = n * δ} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h q
      exact h _
    · intro h t
      by_contra ht
      have hCmem : X ω t ∉ C := by
        intro hmem
        have hmem' : X ω t ∈ AddSubgroup.zmultiples δ := hmem
        rw [AddSubgroup.mem_zmultiples_iff] at hmem'
        obtain ⟨n, hn⟩ := hmem'
        exact ht ⟨n, by rw [← hn, zsmul_eq_mul, mul_comm]⟩
      have hopen : IsOpen Cᶜ := hC.isOpen_compl
      have hcont := (hX ω).isRightContinuous t
      have hmem : Cᶜ ∈ 𝓝 (X ω t) := hopen.mem_nhds hCmem
      have hev : ∀ᶠ s in 𝓝[>] t, X ω s ∈ Cᶜ := hcont.eventually hmem
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hu
      have hq0 : 0 ≤ (q : ℝ) := le_trans t.2 hq1.le
      have hqmax : max (q : ℝ) 0 = (q : ℝ) := max_eq_left hq0
      have hq_ioo : (⟨(q : ℝ), hq0⟩ : ℝ≥0) ∈ Set.Ioo t u := ⟨hq1, hq2⟩
      have hCq : X ω ⟨(q : ℝ), hq0⟩ ∈ Cᶜ := hsub hq_ioo
      obtain ⟨n, hn⟩ := h q
      have hXq : X ω ⟨(q : ℝ), hq0⟩ = n * δ := by
        have : (⟨(q : ℝ), hq0⟩ : ℝ≥0) = ⟨max (q : ℝ) 0, le_max_right _ _⟩ :=
          Subtype.ext hqmax.symm
        rw [this, hn]
      exact hCq (by
        change X ω ⟨(q : ℝ), hq0⟩ ∈ AddSubgroup.zmultiples δ
        rw [AddSubgroup.mem_zmultiples_iff]
        exact ⟨n, by rw [hXq, zsmul_eq_mul, mul_comm]⟩)
  rw [hset]
  refine MeasurableSet.iInter fun q : ℚ => ?_
  have h : MeasurableSet (⋃ n : ℤ,
      (fun ω => X ω (⟨max (q : ℝ) 0, le_max_right _ _⟩ : ℝ≥0)) ⁻¹' {n * δ}) :=
    MeasurableSet.iUnion fun n : ℤ =>
      (hXm (⟨max (q : ℝ) 0, le_max_right _ _⟩ : ℝ≥0)) (measurableSet_singleton (n * δ))
  convert h using 1
  ext ω
  simp

theorem IsStanding.exists_isTailConstant (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    ∃ C : ℝ, 0 < C ∧ IsTailConstant α ωm ωp μ ξ ζ C := by
  let A0 := (Ulam → Path) × (Ulam → ℝ≥0∞)
  let Φ : Ω → A0 := fun ω => (ξ ω, ζ ω)
  have hξm : Measurable fun ω => ξ ω :=
    measurable_pi_iff.mpr fun u => measurable_pi_iff.mpr (hξ.isDriver u).measurable
  have hζm : Measurable fun ω => ζ ω :=
    measurable_pi_iff.mpr fun u => (hξ.isDriver u).measurable_lifetime
  have hΦ : Measurable Φ := hξm.prodMk hζm
  let Ω' := {a : A0 // ∃ ω, Φ ω = a}
  let f : Ω → Ω' := fun ω => ⟨Φ ω, ⟨ω, rfl⟩⟩
  have hf : Measurable f := hΦ.subtype_mk
  let μ' : Measure Ω' := μ.map f
  let ξ' : Ω' → Ulam → Path := fun a u => a.1.1 u
  let ζ' : Ω' → Ulam → ℝ≥0∞ := fun a u => a.1.2 u
  have hξ'f : ∀ ω, ξ' (f ω) = ξ ω := fun _ => rfl
  have hζ'f : ∀ ω, ζ' (f ω) = ζ ω := fun _ => rfl
  have hξmeas : ∀ (u : Ulam) (t : ℝ≥0), Measurable (fun a : Ω' => ξ' a u t) := fun u t =>
    (measurable_pi_apply t).comp ((measurable_pi_apply u).comp
      (measurable_fst.comp measurable_subtype_coe))
  have hζmeas : ∀ u : Ulam, Measurable (fun a : Ω' => ζ' a u) := fun u =>
    (measurable_pi_apply u).comp (measurable_snd.comp measurable_subtype_coe)
  have hcell' : IsCellDriving c ξ' ζ' μ' := by
    constructor
    · intro u
      let h0 := hξ.isDriver u
      refine ⟨?_, hξmeas u, hζmeas u, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have : IsProbabilityMeasure μ := h0.isProbabilityMeasure
        constructor
        simp [μ']
      · intro a
        obtain ⟨ω, hω⟩ := a.2
        have ha : f ω = a := Subtype.ext hω
        rw [← ha]
        simpa only [hξ'f ω] using h0.cadlag ω
      · intro a
        obtain ⟨ω, hω⟩ := a.2
        have ha : f ω = a := Subtype.ext hω
        rw [← ha]
        simpa only [hξ'f ω] using h0.zero ω
      · exact hasIndepIncrements_map hf (hξmeas u)
          (by simpa only [hξ'f] using h0.indep)
      · intro s t hst q hq hfin
        rw [← h0.laplace s t hst q hq hfin]
        unfold mgf
        have hm1 : Measurable (fun a : Ω' => ξ' a u t - ξ' a u s) :=
          (hξmeas u t).sub (hξmeas u s)
        have hm2 : Measurable (fun a : Ω' => Real.exp (q * (ξ' a u t - ξ' a u s))) :=
          Real.continuous_exp.measurable.comp (measurable_const.mul hm1)
        rw [integral_map hf.aemeasurable hm2.aestronglyMeasurable]
      · refine indepFun_map hf (hζmeas u)
          (measurable_pi_iff.mpr (hξmeas u)) ?_
        simpa only [hξ'f, hζ'f] using h0.indepFun_lifetime
      · intro t
        have hmeas : MeasurableSet {a : Ω' | (t : ℝ≥0∞) < ζ' a u} :=
          measurableSet_lt measurable_const (hζmeas u)
        rw [show μ' {a : Ω' | (t : ℝ≥0∞) < ζ' a u} =
          μ (f ⁻¹' {a : Ω' | (t : ℝ≥0∞) < ζ' a u}) from Measure.map_apply hf hmeas]
        have he : f ⁻¹' {a : Ω' | (t : ℝ≥0∞) < ζ' a u} = {ω | (t : ℝ≥0∞) < ζ ω u} := by
          ext ω
          simp [hζ'f]
        rw [he]
        exact h0.lifetime_gt t
    · have hY : ∀ u : Ulam, Measurable (fun a : Ω' => (ξ' a u, ζ' a u)) := fun u =>
        (measurable_pi_iff.mpr (hξmeas u)).prodMk (hζmeas u)
      refine iIndepFun_map hf hY ?_
      simpa only [hξ'f, hζ'f] using hξ.indep
  have hnonA : ¬ IsLatticeProcess (fun a : Ω' => ξ' a []) μ' := by
    intro hA
    apply h.not_isLatticeProcess (hξ.isDriver [])
    obtain ⟨δ, hδ, hδ'⟩ := hA
    refine ⟨δ, hδ, ?_⟩
    have hp : MeasurableSet {a : Ω' | ∀ t : ℝ≥0, ∃ n : ℤ, ξ' a [] t = n * δ} :=
      measurableSet_lattice (fun a => (hcell'.isDriver []).cadlag a) (hξmeas []) δ hδ.ne'
    rw [← ae_map_iff hf.aemeasurable hp]
    exact hδ'
  have hnon := h.not_isLatticeProcess (hξ.isDriver [])
  obtain ⟨C, hCpos, hC⟩ :=
    ((lemma2_3_proof c ωp ωm α 1 h.isAdmissible h.isLowerRoot one_pos Ω' μ' ξ' ζ' hcell').2 hnonA).1
  refine ⟨C, hCpos, ?_⟩
  have hfin : ∀ᵐ ω ∂μ, genLimit α 1 (ξ ω) (ζ ω) ωm < ⊤ := h.ae_genLimit_lt_top hξ
  have hmeas_set (t : ℝ) :
      μ' {a : Ω' | ENNReal.ofReal t < genLimit α 1 (ξ' a) (ζ' a) ωm} =
        μ {ω | ENNReal.ofReal t < genLimit α 1 (ξ ω) (ζ ω) ωm} := by
    rw [show μ' {a : Ω' | ENNReal.ofReal t < genLimit α 1 (ξ' a) (ζ' a) ωm} =
      μ (f ⁻¹' {a : Ω' | ENNReal.ofReal t < genLimit α 1 (ξ' a) (ζ' a) ωm}) from
      Measure.map_apply hf (measurableSet_lt measurable_const
        (N26.measurable_genLimit hcell' α 1 ωm))]
    have hpre : f ⁻¹' {a : Ω' | ENNReal.ofReal t < genLimit α 1 (ξ' a) (ζ' a) ωm} =
        {ω | ENNReal.ofReal t < genLimit α 1 (ξ ω) (ζ ω) ωm} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [show ξ' (f ω) = ξ ω from rfl, show ζ' (f ω) = ζ ω from rfl]
    rw [hpre]
  have hmeas (t : ℝ) (ht : 0 ≤ t) :
      μ {ω | ENNReal.ofReal t < genLimit α 1 (ξ ω) (ζ ω) ωm} =
        μ {ω | t < area α 1 ωm (ξ ω) (ζ ω)} := by
    apply measure_congr
    filter_upwards [hfin] with ω hω
    change (ENNReal.ofReal t < genLimit α 1 (ξ ω) (ζ ω) ωm) =
      (t < (genLimit α 1 (ξ ω) (ζ ω) ωm).toReal)
    exact propext (ENNReal.ofReal_lt_iff_lt_toReal ht hω.ne)
  refine hC.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hmeas_set t, hmeas t ht]

theorem isTailConstant_unique {C C' : ℝ} (hC : IsTailConstant α ωm ωp μ ξ ζ C)
    (hC' : IsTailConstant α ωm ωp μ ξ ζ C') : C = C' := by
  exact tendsto_nhds_unique hC hC'

/-- Scaling: `𝒜` under `𝒫_x` is `x^{ω₋}` times `𝒜` under `𝒫₁`, pathwise. -/
theorem IsStanding.ae_genLimit_eq_rpow_mul (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    {x : ℝ} (hx : 0 < x) :
    ∀ᵐ ω ∂μ, genLimit α x (ξ ω) (ζ ω) ωm =
      ENNReal.ofReal (x ^ ωm) * genLimit α 1 (ξ ω) (ζ ω) ωm := by
  have hm := h.isLowerRoot
  have ha := h.isAdmissible
  exact N19.ae_genLimit_eq_size_mul hξ (q := ωm) (x := x) ⟨hm.1.le, hm.2.2.1⟩ ha.1 hm.1 hx α

/-- The smoothing transform `E:smoothA-`: `𝒜 = ∑_j |Δ_j|^{ω₋} 𝒜_j` in law, with `|Δ_j|` the
sizes of the negative jumps of the Eve cell and `𝒜_j` i.i.d. copies of `𝒜`, independent of the
Eve cell. -/
theorem IsStanding.map_genLimit_smoothing (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    let G : Ω → ℝ≥0∞ := fun ω => genLimit α 1 (ξ ω) (ζ ω) ωm
    let W : Ω → ℕ → ℝ≥0∞ := fun ω j =>
      ENNReal.ofReal (negJumpSize (cell α 1 (ξ ω) (ζ ω) []) j ^ ωm)
    (μ.prod (Measure.infinitePi fun _ : ℕ => μ.map G)).map
        (fun z : Ω × (ℕ → ℝ≥0∞) => ∑' j, W z.1 j * z.2 j) = μ.map G := by
  intro G W
  have hlaw := C67.genLimit_areaSmoothingLaw hξ h.isLowerRoot h.isAdmissible α
  dsimp only at hlaw
  rw [C67.areaSmoothingLaw] at hlaw
  have hf : (fun z : Ω × (ℕ → ℝ≥0∞) => ∑' j, N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 ωm z.1 [j] * z.2 j) =
      (fun z : Ω × (ℕ → ℝ≥0∞) => ∑' j, W z.1 j * z.2 j) := by
    funext z
    refine tsum_congr fun j => ?_
    rw [birthWeight_eq_ofReal_rpow h.pos z.1 j]
  rw [hf] at hlaw
  simpa only [G] using hlaw

end GrowthFragmentationArea
