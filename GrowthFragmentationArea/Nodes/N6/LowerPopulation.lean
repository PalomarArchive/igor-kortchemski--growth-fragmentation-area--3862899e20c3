/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N6.SpineSide
public import GrowthFragmentationArea.Nodes.N6.AreaTilted
public import GrowthFragmentationArea.Nodes.N6.FiniteWeights
public import GrowthFragmentationMartingales.Proofs.Theorem4_7
public import GrowthFragmentationMartingales.Proofs.Theorem3_7
public import GrowthFragmentationMartingales.Proofs.S42.ExactSideObservation

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationArea.N6

open GrowthFragmentationMartingales
open GrowthFragmentationMartingales.N6 GrowthFragmentationMartingales.N21 GrowthFragmentationMartingales.N28

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
  {ν : Measure Ω'} {c : Characteristics} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
  {q p : ℝ} {η : Ω' → Path} {N : Ω' → ℝ≥0 → ℕ}
  {A : Ω → Measure (ℕ → ℕ)} {P : Measure (Ω × (ℕ → ℕ))}

private theorem map_homogeneous_taggedMass (h : IsStanding c q p) (hξ : IsCellDriving c ξ ζ μ)
    (hA : ∀ᵐ w ∂μ, IsAreaMeasure 0 1 (ξ w) (ζ w) q (A w))
    (hP : IsAreaTiltedLaw 1 μ q A P) (hη : IsMarkedDriver c q η N ν) :
    P.map (fun v t => (taggedPath 0 1 (ξ v.1) (ζ v.1) v.2 t).1) =
      ν.map (fun w => expPath (η w)) := by
  let F (z : ℝ≥0 → ℝ × ℕ) : Path := fun t => (z t).1
  have hF : Measurable F := measurable_pi_iff.mpr fun t => (measurable_pi_apply t).fst
  have htag := hF.comp (measurable_taggedPath (α := 0) (x := 1) hξ)
  have hspine := hF.comp (measurable_spinePath hη 0)
  have he (w : Ω') : F (spinePath 0 (η w) (N w)) = expPath (η w) := by
    funext t
    change (spinePath 0 (η w) (N w) t).1 = _
    have ht : (spinePath 0 (η w) (N w) t).1 = cellProcess 0 1 (η w) ⊤ t := by
      by_cases ht : (t : ℝ≥0∞) < lampertiTotal 0 (η w) ⊤
      · rw [spinePath, ite_eq_left ht]
      · have ht' : ¬ ENNReal.ofReal (t * (1 : ℝ) ^ (0 : ℝ)) < lampertiTotal 0 (η w) ⊤ := by
          rwa [Real.one_rpow, mul_one, ENNReal.ofReal_coe_nnreal]
        rw [spinePath, ite_eq_right ht, cellProcess, ite_eq_right (fun k => ht' k.2)]
    rw [ht, C67.homogeneous_cellProcess (hη.cadlag w) zero_lt_one, one_mul, expPath]
  change P.map (F ∘ fun v => taggedPath 0 1 (ξ v.1) (ζ v.1) v.2) = _
  rw [show (fun w => expPath (η w)) = F ∘ (fun w => spinePath 0 (η w) (N w)) from
    funext fun w => (he w).symm]
  ext B hB
  rw [Measure.map_apply htag hB, Measure.map_apply hspine hB,
    ← lintegral_indicator_one (htag hB), ← lintegral_indicator_one (hspine hB)]
  exact (theorem4_7_proof c p q 0 h.isAdmissible h.isLowerRoot Ω μ ξ ζ hξ A hA P hP
    Ω' ν η N hη).1 ((F ⁻¹' B).indicator 1) (measurable_const.indicator (hF hB))

private theorem ae_homogeneous_leafLifetime (hξ : IsCellDriving c ξ ζ μ)
    (hmap : P.map (fun v t => (taggedPath 0 1 (ξ v.1) (ζ v.1) v.2 t).1) =
      ν.map (fun w => expPath (η w))) (hη : IsMarkedDriver c q η N ν) :
    ∀ᵐ v ∂P, leafBirthTime 0 1 (ξ v.1) (ζ v.1) v.2 = ⊤ := by
  let T (v : Ω × (ℕ → ℕ)) : Path := fun t => (taggedPath 0 1 (ξ v.1) (ζ v.1) v.2 t).1
  have hT : Measurable T := measurable_pi_iff.mpr fun t =>
    ((measurable_pi_apply t).comp (measurable_taggedPath hξ)).fst
  have hE : Measurable (fun w => expPath (η w)) :=
    measurable_pi_iff.mpr fun t => (hη.measurable t).exp
  have hm : MeasurableSet {f : Path | ∀ n : ℕ, 0 < f n} := by
    rw [show {f : Path | ∀ n : ℕ, 0 < f n} = ⋂ n : ℕ, {f | 0 < f n} by ext f; simp]
    exact MeasurableSet.iInter fun n => measurableSet_lt measurable_const (measurable_pi_apply _)
  have hpos := (ae_map_iff hE.aemeasurable hm).mpr
    (ae_of_all ν fun w n => Real.exp_pos (η w n))
  rw [← hmap] at hpos
  filter_upwards [(ae_map_iff hT.aemeasurable hm).mp hpos] with v hv
  by_contra ht
  obtain ⟨n, hn⟩ := exists_nat_gt (leafBirthTime 0 1 (ξ v.1) (ζ v.1) v.2).toNNReal
  have ht' : leafBirthTime 0 1 (ξ v.1) (ζ v.1) v.2 ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal ht]
    exact ENNReal.coe_le_coe.mpr hn.le
  apply (hv n).ne'
  unfold T
  rw [taggedPath, ite_eq_right (not_lt_of_ge ht')]

/-- At the homogeneous index, under the lower-root tilt, the population has
the law obtained by attaching fresh ordinary cell systems to the Eve jumps. -/
theorem map_homogeneous_population
    (h : IsStanding c q p) (hξ : IsCellDriving c ξ ζ μ)
    (hA : ∀ᵐ w ∂μ, IsAreaMeasure 0 1 (ξ w) (ζ w) q (A w))
    (hP : IsAreaTiltedLaw 1 μ q A P) (hη : IsMarkedDriver c q η N ν)
    {cm : Characteristics} (hs : cm.IsShiftOf c q) :
    let E (w : Ω') : DLoc := ⟨expPath (η w),
      (hη.cadlag w).continuous_comp Real.continuous_exp⟩
    let Q := (ν.map E).prod (Measure.infinitePi fun _ : ℕ => μ)
    let Y (v : DLoc × (ℕ → Ω)) (t : ℝ≥0) := eveSidePopulation v.1.1
      (fun j z a => pop 0 z (ξ (v.2 j)) (ζ (v.2 j)) a) t
    P.map (fun v => pop 0 1 (ξ v.1) (ζ v.1)) = Q.map Y ∧ AEMeasurable Y Q := by
  intro E Q' Y
  let hy := N13.isDriver_of_isMarkedDriver h.kappa_lower hs hη
  obtain ⟨r₀, hr₀, hψ⟩ := exists_negative_shift_exponent h hs
  have hbot := ae_driver_tendsto_bot hy (N13.killing_eq_zero_of_shift h.kappa_lower hs) hr₀ hψ
  have henv : ∀ᵐ w ∂ν, eveEnvelope (expPath (η w)) := by
    filter_upwards [hbot] with w hw
    apply eveEnvelope_of_eventually_le_exp (c := 1)
    filter_upwards [hw.2.eventually_le_atBot 0] with t ht
    simpa [expPath] using Real.exp_le_exp.mpr (ht.trans (by positivity : 0 ≤ (t : ℝ) / 2))
  let T (v : Ω × (ℕ → ℕ)) : Path := fun t => (taggedPath 0 1 (ξ v.1) (ζ v.1) v.2 t).1
  have hT (t : ℝ≥0) : Measurable (fun v => T v t) :=
    ((measurable_pi_apply t).comp (measurable_taggedPath hξ)).fst
  have hE : Measurable E := measurable_dloc_of_eval fun t => (hη.measurable t).exp
  have hmap := map_homogeneous_taggedMass h hξ hA hP hη
  have hl := ae_homogeneous_leafLifetime hξ hmap hη
  have htilt := N20.isTiltedLaw_of_isAreaTiltedLaw hξ h.isAdmissible h.isLowerRoot hA hP
  have hfin := ae_leafAncestor_birthTime_ne_top hξ htilt
  have hcad : ∀ᵐ v ∂P, IsCadlag (T v) := by
    filter_upwards [hl, hfin] with v hv hf
    exact isCadlag_taggedMass (fun u => (hξ.isDriver u).cadlag _) hf hv
  obtain ⟨F, hF, hFe⟩ := exists_dloc_version hT hcad
  have henv' : ∀ᵐ v ∂P, eveEnvelope (T v) := by
    rw [← ae_map_iff (measurable_pi_iff.mpr hT).aemeasurable measurableSet_eveEnvelope, hmap]
    exact (ae_map_iff (measurable_pi_iff.mpr fun t => (hη.measurable t).exp).aemeasurable
      measurableSet_eveEnvelope).mpr henv
  have hdec : ∀ᵐ v ∂P, Tendsto (discountedJump (F v).1) atTop (𝓝 0) := by
    filter_upwards [henv', hFe] with v hv hv'
    exact discountedJump_tendsto_zero_of_eveEnvelope (F v).2 (hv'.symm ▸ hv)
  have hFE : P.map F = ν.map E := by
    apply map_dloc_eq hF hE
    change P.map (fun v => (F v).1) = ν.map (fun v => (E v).1)
    rw [Measure.map_congr hFe]
    exact hmap
  have hpow : ∀ᵐ v ∂P, ∀ u, jumpPowerSum (cell 0 1 (ξ v.1) (ζ v.1) u) q ⊤ ≠ ⊤ := by
    have ha := ae_cell_jumpPowerSum_ne_top hξ ⟨h.pos.le, h.kappa_lower⟩ h.isAdmissible.1 0 1
    have hfst := T68P.map_fst_areaTilted_eq_withDensity_genLimit hA hP
    have hquasi : QuasiMeasurePreserving Prod.fst P μ :=
      ⟨measurable_fst, hfst.symm ▸ withDensity_absolutelyContinuous _ _⟩
    exact hquasi.ae ha
  let := (hξ.isDriver []).isProbabilityMeasure
  obtain ⟨b, hb, hkb⟩ := N26.exists_subcritical_power h.isAdmissible.2 h.lt
  obtain ⟨r, hr, hkr⟩ := N26.exists_subcritical_power h.isAdmissible.2 hb.2
  have hb₀ : 0 < b := (le_max_left 0 q).trans_lt hb.1
  have hbr : b < r := (le_max_right 0 b).trans_lt hr.1
  have hgood : ∀ᵐ w ∂P, ∀ n : ℕ, offBranchSupPower b n (observe 0 1 ξ ζ w) ≠ ⊤ :=
    ae_all_iff.mpr (ae_tilted_offBranchSupPower_ne_top one_pos hb₀ hbr hkb hkr
      ⟨h.pos.le, h.kappa_lower⟩ h.isAdmissible.1 hξ htilt)
  have hh := map_tilted_sideObservation_eq_eveSide_of_root one_pos h.pos
    ⟨h.pos.le, h.kappa_lower⟩ h.isAdmissible.1 hξ htilt hF hFe hl hpow hdec
      measurable_sideAgeObservation
  rw [hFE] at hh
  have hL : (fun w : Ω × (ℕ → ℕ) => fun t =>
      taggedSidePopulation (taggedPath 0 1 (ξ w.1) (ζ w.1) w.2)
        (fun l => labelBirthTime 0 1 (ξ w.1) (ζ w.1) w.2 l.1 l.2)
        (fun l a => sideAgeObservation (sideFamily 0 1 (ξ w.1) (ζ w.1) w.2 l.1 l.2, a)) t)
      =ᵐ[P] fun w => pop 0 1 (ξ w.1) (ζ w.1) := by
    filter_upwards [hgood, hl, hfin] with w hw hwl hwfin
    have he (n j : ℕ) (a : ℝ≥0) :=
      sideAgeObservation_eq_sideFamily (α := 0) (q := b)
        (fun u => (hξ.isDriver u).cadlag w.1) zero_le_one hb₀ w.2 n j
          (hwfin (n + 1)) (hw (n + 1)) a
    funext t
    rw [pop_eq_tagged_add_labelPopulation w.2 t (fun u => (hξ.isDriver u).cadlag _) hwfin
      (hwl.symm ▸ ENNReal.coe_lt_top)]
    unfold taggedSidePopulation
    simp_rw [he]
    congr 1
    ext S hS
    simp only [Measure.sum_apply _ hS, labelPopulationAt]
    exact ENNReal.tsum_prod'
  let Q : Measure (ℕ → Ω) := Measure.infinitePi fun _ => μ
  have hO := ae_tsum_cellSupPower_ne_top (α := 0) (x := 1) hb₀ hbr hkb hkr h.isAdmissible.1 hξ
  have hQ : ∀ᵐ w ∂Q, ∀ j, (∑' u, cellSupPower b (cell 0 1 (ξ (w j)) (ζ (w j)) u)) ≠ ⊤ := by
    apply ae_all_iff.mpr
    intro j
    have hmap : Q.map (fun w => w j) = μ := Measure.infinitePi_map_eval _ _
    have hoff : ∀ᵐ d ∂Q.map (fun w => w j), (∑' u, cellSupPower b (cell 0 1 (ξ d) (ζ d) u)) ≠ ⊤ := by
      rwa [hmap]
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable hoff
  have hR : (fun w : DLoc × (ℕ → Ω) => fun t => eveSidePopulation w.1.1
      (fun j z d => sideAgeObservation (pop 0 z (ξ (w.2 j)) (ζ (w.2 j)), d)) t)
      =ᵐ[(ν.map E).prod Q] fun w t => eveSidePopulation w.1.1
        (fun j z d => pop 0 z (ξ (w.2 j)) (ζ (w.2 j)) d) t := by
    have := hη.isProbabilityMeasure
    have : IsProbabilityMeasure (ν.map E) := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).mpr inferInstance
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hQ] with w hw
    funext t
    unfold eveSidePopulation
    congr 1
    apply congrArg Measure.sum
    funext j
    split_ifs with hj
    · obtain ⟨a, ha⟩ := eveJumpTime_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.coe_ne_top hj)
      have hz : 0 ≤ eveDaughterSize w.1.1 j := by
        rw [eveDaughterSize_of_rank ha]
        exact ((discountedJump_pos_iff _ _).mp ha.1).le
      exact sideAgeObservation_eq_pop_of_unit (fun u => (hξ.isDriver u).cadlag (w.2 j)) hb₀ (hw j) hz _
    · rfl
  refine ⟨(Measure.map_congr hL).symm.trans (hh.trans (Measure.map_congr hR)), ?_⟩
  let K (z : ℝ) (w : Ω) := pop 0 z (ξ w) (ζ w)
  have hK : Measurable (fun p : ℝ × Ω => K p.1 p.2) :=
    (measurable_arrayPop 0).comp (measurable_fst.prodMk ((measurable_drivingArray hξ).comp measurable_snd))
  have hY : Measurable (fun w : DLoc × (ℕ → Ω) => fun t =>
      eveSidePopulation w.1.1 (fun j z d => sideAgeObservation (K z (w.2 j), d)) t) :=
    Measurable.of_eval fun t => measurable_eveSidePopulation measurable_fst (fun j =>
      measurable_sideAgeObservation.comp
        ((hK.comp (measurable_snd.fst.prodMk ((measurable_pi_apply j).comp measurable_fst.snd))).prodMk
          measurable_snd.snd)) t
  exact hY.aemeasurable.congr hR

end GrowthFragmentationArea.N6
