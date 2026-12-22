/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N4.Helpers
public import GrowthFragmentationMartingales.Proofs.P52.ClockEsscherHorizon
public import GrowthFragmentationMartingales.Proofs.ExistsCellDriving
public import GrowthFragmentationMartingales.Proofs.Entrance.CanonicalWindow

/-!
# Esscher change of measure at first passage

On each strict passage slice, the strong Markov property integrates the remaining
increment in the deterministic endpoint density. Exhausting the finite passage
event gives the change of law for the complete mark, including the passage time.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N4

open GrowthFragmentationMartingales
open N13 (esscherDensity)
open N17 (passageMark windowDriver measurable_windowDriver windowDriver_coe)
open BGW.Skorokhod (DLoc)

variable {c cm cp : Characteristics} {ωm ωp : ℝ} {Ω Ω' : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Ω'] {ν : Measure Ω} {ν' : Measure Ω'}
  {η : Ω → Path} {η' : Ω' → Path} {ζ : Ω → ℝ≥0∞} {ζ' : Ω' → ℝ≥0∞}

private theorem psi_lower_root (h : IsStanding c ωm ωp) (hm : cm.IsShiftOf c ωm) :
    cm.Psi (ωp - ωm) = 0 := by
  rw [hm _ (sub_nonneg.mpr h.lt.le), sub_add_cancel, h.kappa_upper]

private theorem lintegral_exp_marginal (hη : IsDriver cm η ζ ν) (hk : cm.killing = 0)
    {q : ℝ} (hq : 0 ≤ q) (hf : cm.Psi q ≠ ⊤) (t : ℝ≥0) :
    (∫⁻ v, ENNReal.ofReal (Real.exp (q * η v t)) ∂ν) =
      ENNReal.ofReal (Real.exp (t * (cm.Psi q).toReal)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (DriverLLN.integrable_exp_marginal cm η ζ ν hη hk t hq hf)
    (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact congrArg ENNReal.ofReal (DriverLLN.mgf_marginal cm η ζ ν hη hk t hq hf)

private theorem lintegral_horizon (h : IsStanding c ωm ωp) (hm : cm.IsShiftOf c ωm)
    (hp : cp.IsShiftOf c ωp) (hη : IsDriver cm η ζ ν) (hη' : IsDriver cp η' ζ' ν')
    (T : ℝ≥0) {G : (Iic T → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ v, ENNReal.ofReal (Real.exp ((ωp - ωm) * η v T)) * G (N6.driverPast η T v) ∂ν) =
      ∫⁻ v, G (N6.driverPast η' T v) ∂ν' := by
  let a := ωp - ωm
  have ha : 0 < a := sub_pos.mpr h.lt
  obtain ⟨r, hr, hfin⟩ := h.kappa_ne_top_Icc
  have hmfin (q : ℝ) (hq : q ∈ Icc 0 r) : cm.Psi (q + a) ≠ ⊤ := by
    rw [hm _ (add_nonneg hq.1 ha.le), show q + a + ωm = q + ωp by dsimp [a]; ring]
    exact hfin _ ⟨by linarith [hq.1, h.lt], by linarith [hq.2]⟩
  have he (q : ℝ) (hq : 0 ≤ q) : cp.Psi q = cm.Psi (q + a) := by
    rw [hp _ hq, hm _ (add_nonneg hq ha.le), show q + a + ωm = q + ωp by dsimp [a]; ring]
  have hk := N13.killing_eq_zero_of_shift h.kappa_lower hm
  have hk' := N13.killing_eq_zero_of_shift h.kappa_upper hp
  have hroot : cm.Psi a = 0 := psi_lower_root h hm
  have hinc (s t : ℝ≥0) (hst : s ≤ t) :
      (ν.withDensity (fun v => esscherDensity a 0 (t - s : ℝ) (η v t - η v s))).map
        (fun v => η v t - η v s) = ν'.map (fun v => η' v t - η' v s) := by
    let X (v : Ω) := η v t - η v s
    let Y (v : Ω') := η' v t - η' v s
    let D (v : Ω) := esscherDensity a 0 (t - s : ℝ) (X v)
    let P := ν.withDensity D
    have hX : Measurable X := (hη.measurable t).sub (hη.measurable s)
    have hY : Measurable Y := (hη'.measurable t).sub (hη'.measurable s)
    have hD : Measurable D := (N13.measurable_esscherDensity _ _ _).comp hX
    have hmgf (q : ℝ) (hq : q ∈ Icc 0 r) :
        mgf X P q = Real.exp (((t : ℝ) - s) * (cm.Psi (q + a)).toReal) := by
      change (∫ v, Real.exp (q * X v) ∂(ν.withDensity D)) = _
      rw [integral_withDensity_eq_integral_toReal_smul hD
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have heq (v : Ω) : (D v).toReal • Real.exp (q * X v) =
          Real.exp ((q + a) * X v) := by
        dsimp only [D, esscherDensity, mul_zero, sub_zero, smul_eq_mul]
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]
        congr 1
        ring
      simp_rw [heq]
      exact DriverLLN.mgf_increment cm η ζ ν hη hk hst
        (add_nonneg hq.1 ha.le) (hmfin q hq)
    have hP : IsProbabilityMeasure P := by
      have hh := hmgf 0 ⟨le_rfl, hr.le⟩
      simp only [zero_add, hroot, EReal.toReal_zero, mul_zero, Real.exp_zero, mgf_zero',
        measureReal_def] at hh
      have hf : P univ ≠ ⊤ := by
        intro ht
        simp [ht] at hh
      exact ⟨by rw [← ENNReal.ofReal_toReal hf, hh, ENNReal.ofReal_one]⟩
    let _ := hη'.isProbabilityMeasure
    change P.map X = ν'.map Y
    have : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hP
    have : IsProbabilityMeasure (ν'.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
    apply Measure.ext_of_charFun
    funext u
    rw [← complexMGF_mul_I hX.aemeasurable, ← complexMGF_mul_I hY.aemeasurable]
    apply GrowthFragmentationMartingales.N4.complexMGF_eq_imaginary_of_mgf hX hY hr
    · intro q hq
      rw [hmgf q hq, DriverLLN.mgf_increment cp η' ζ' ν' hη' hk' hst hq.1
        (he q hq.1 ▸ hmfin q hq), he q hq.1]
    · intro q hq
      rw [hmgf q hq]
      exact Real.exp_pos _
  have hmap := P52.map_horizon_esscher_of_increment hη hη' hinc T
  have hpast : Measurable (N6.driverPast η T) := measurable_pi_iff.mpr fun s => hη.measurable s
  have hpast' : Measurable (N6.driverPast η' T) := measurable_pi_iff.mpr fun s => hη'.measurable s
  have hD : Measurable (fun v => esscherDensity a 0 T (η v T)) :=
    (N13.measurable_esscherDensity _ _ _).comp (hη.measurable T)
  change (ν.withDensity (fun v => esscherDensity a 0 T (η v T))).map (N6.driverPast η T) =
    ν'.map (N6.driverPast η' T) at hmap
  have heq := congrArg (fun m => ∫⁻ z, G z ∂m) hmap
  rw [lintegral_map hG hpast, lintegral_map hG hpast'] at heq
  change (∫⁻ v, (G ∘ N6.driverPast η T) v ∂ν.withDensity _) = _ at heq
  rw [lintegral_withDensity_eq_lintegral_mul _ hD (hG.comp hpast)] at heq
  simpa only [esscherDensity, mul_zero, sub_zero, a, Pi.mul_apply, Function.comp_apply] using heq

open N17 (upperPassage measurable_upperPassage measurable_passageMark beforeCut_passageMark)
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

private theorem measurable_future (hη : IsDriver cm η ζ ν) {S : Ω → ℝ≥0}
    (hS : Measurable S) : Measurable (fun v => futurePath (η v) (S v)) := by
  apply measurable_pi_iff.mpr
  intro t
  exact (DLoc.measurable_eval₂.comp
    ((GrowthFragmentationMartingales.N4.measurable_driverPath hη).prodMk (hS.add_const t))).sub
    (DLoc.measurable_eval₂.comp
      ((GrowthFragmentationMartingales.N4.measurable_driverPath hη).prodMk hS))

private theorem map_mark_future (hη : IsDriver cm η ζ ν) (hk : cm.killing = 0)
    (x : ℝ) (T : ℝ≥0) :
    let M (v : Ω) := passageMark x (η v)
    let E := {v | (M v).2.1 < (T : ℝ≥0∞)}
    let F (v : Ω) := futurePath (η v) (M v).2.1.toNNReal
    (ν.restrict E).map (fun v => (M v, F v)) =
      ((ν.restrict E).map M).prod (ν.map η) := by
  intro M E F
  let _ := hη.isProbabilityMeasure
  have hm : Measurable M := measurable_passageMark hη measurable_const
  have hτ : Measurable fun v => upperPassage x (η v) :=
    measurable_upperPassage measurable_const hη.measurable hη.cadlag
  have hf : Measurable F := measurable_future hη hτ.ennreal_toNNReal
  have hηm : Measurable η := measurable_pi_iff.mpr hη.measurable
  apply Measure.ext_prod
  intro A B hA hB
  let S := A ∩ {p : ℝ × ℝ≥0∞ × Path | p.2.1 < (T : ℝ≥0∞)}
  have hS : MeasurableSet S := hA.inter (measurableSet_lt
    (measurable_fst.comp measurable_snd) measurable_const)
  let R := M ⁻¹' S ∩ {v | upperPassage x (η v) < ζ v}
  have hR : R =ᵐ[ν] M ⁻¹' A ∩ E := by
    filter_upwards [DriverLLN.ae_lifetime_eq_top cm η ζ ν hη hk] with v hv
    apply propext
    change (M v ∈ A ∧ (M v).2.1 < (T : ℝ≥0∞)) ∧ upperPassage x (η v) < ζ v ↔ _
    rw [hv]
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, hz.2.trans ENNReal.coe_lt_top⟩⟩
  have hr := N6.map_driverRestart_stopped hη hτ (hm hS) (beforeCut_passageMark hη x hS)
  have heval := congrArg (fun m : Measure (Path × ℝ≥0∞) => m (B ×ˢ univ)) hr
  have hpair : Measurable (fun v => (F v, ζ v - ((M v).2.1.toNNReal : ℝ≥0∞))) :=
    hf.prodMk (hη.measurable_lifetime.sub
      (measurable_coe_nnreal_ennreal.comp hτ.ennreal_toNNReal))
  change ((ν.restrict R).map (fun v => (F v, ζ v - ((M v).2.1.toNNReal : ℝ≥0∞))))
    (B ×ˢ univ) = (ν R • ν.map (fun v => (η v, ζ v))) (B ×ˢ univ) at heval
  rw [Measure.map_apply hpair (hB.prod MeasurableSet.univ),
    Measure.restrict_apply (hpair (hB.prod MeasurableSet.univ)),
    Measure.smul_apply, Measure.map_apply (hηm.prodMk hη.measurable_lifetime)
      (hB.prod MeasurableSet.univ), smul_eq_mul] at heval
  have hleft : (fun v => (F v, ζ v - ((M v).2.1.toNNReal : ℝ≥0∞))) ⁻¹' (B ×ˢ univ) =
      F ⁻¹' B := by ext v; simp
  have hright : (fun v => (η v, ζ v)) ⁻¹' (B ×ˢ univ) = η ⁻¹' B := by ext v; simp
  rw [hleft, hright] at heval
  have hRB : F ⁻¹' B ∩ R =ᵐ[ν] F ⁻¹' B ∩ (M ⁻¹' A ∩ E) := by
    filter_upwards [hR] with v hv
    simp only [mem_inter_iff, hv]
  rw [measure_congr hRB, measure_congr hR] at heval
  rw [Measure.map_apply (hm.prodMk hf) (hA.prod hB),
    Measure.restrict_apply ((hm.prodMk hf) (hA.prod hB)),
    Measure.prod_prod, Measure.map_apply hm hA, Measure.restrict_apply (hm hA),
    Measure.map_apply hηm hB, Set.mk_preimage_prod]
  rw [show M ⁻¹' A ∩ F ⁻¹' B ∩ E = F ⁻¹' B ∩ (M ⁻¹' A ∩ E) by
    ext v; simp only [mem_inter_iff]; tauto]
  exact heval

/-- On a strict passage slice, integration of the deterministic endpoint density
reduces to integration of the passage density against the stopped mark. -/
private theorem lintegral_endpoint_on_passage (hη : IsDriver cm η ζ ν) (hk : cm.killing = 0)
    {x q : ℝ} (hq : 0 ≤ q) (hqf : cm.Psi q ≠ ⊤)
    (hhit : ∀ᵐ v ∂ν, upperPassage x (η v) < ⊤ →
      η v (upperPassage x (η v)).toNNReal = x)
    (T : ℝ≥0) {G : ℝ × ℝ≥0∞ × Path → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ v in {v | upperPassage x (η v) < (T : ℝ≥0∞)},
      ENNReal.ofReal (Real.exp (q * η v T - T * (cm.Psi q).toReal)) *
        G (passageMark x (η v)) ∂ν) =
    ∫⁻ v in {v | upperPassage x (η v) < (T : ℝ≥0∞)},
      ENNReal.ofReal (Real.exp (q * x - (upperPassage x (η v)).toReal * (cm.Psi q).toReal)) *
        G (passageMark x (η v)) ∂ν := by
  let _ := hη.isProbabilityMeasure
  let M (v : Ω) := passageMark x (η v)
  let E := {v | upperPassage x (η v) < (T : ℝ≥0∞)}
  let F (v : Ω) := futurePath (η v) (M v).2.1.toNNReal
  let ψ := (cm.Psi q).toReal
  let W (p : ℝ × ℝ≥0∞ × Path) := ENNReal.ofReal (Real.exp (q * x - p.2.1.toReal * ψ))
  let J (p : (ℝ × ℝ≥0∞ × Path) × Path) :=
    W p.1 * G p.1 *
      ENNReal.ofReal (Real.exp
        (q * (windowDriver p.2).1 (T - p.1.2.1.toNNReal) - ((T - p.1.2.1.toNNReal : ℝ≥0) : ℝ) * ψ))
  have hm : Measurable M := measurable_passageMark hη measurable_const
  have hτ : Measurable (fun v => upperPassage x (η v)) :=
    measurable_upperPassage measurable_const hη.measurable hη.cadlag
  have hf : Measurable F := measurable_future hη hτ.ennreal_toNNReal
  have hηm : Measurable η := measurable_pi_iff.mpr hη.measurable
  have hE : MeasurableSet E := measurableSet_lt hτ measurable_const
  have hW : Measurable W :=
    (measurable_const.sub ((measurable_fst.comp measurable_snd).ennreal_toReal.mul_const ψ)).exp.ennreal_ofReal
  have hJ : Measurable J := by
    have hs : Measurable (fun p : (ℝ × ℝ≥0∞ × Path) × Path => T - p.1.2.1.toNNReal) :=
      measurable_const.sub ((measurable_fst.comp (measurable_snd.comp measurable_fst)).ennreal_toNNReal)
    have hv := DLoc.measurable_eval₂.comp ((measurable_windowDriver.comp measurable_snd).prodMk hs)
    exact ((hW.mul hG).comp measurable_fst).mul
      ((hv.const_mul q).sub ((measurable_coe_nnreal_real.comp hs).mul_const ψ)).exp.ennreal_ofReal
  have he : ∀ᵐ v ∂ν.restrict E, J (M v, F v) =
      ENNReal.ofReal (Real.exp (q * η v T - T * ψ)) * G (M v) := by
    filter_upwards [ae_restrict_mem hE, hhit.filter_mono (ae_mono Measure.restrict_le_self)] with v hv hh
    let s := (M v).2.1.toNNReal
    have hfin : (M v).2.1 < ⊤ := hv.trans ENNReal.coe_lt_top
    have hs : s ≤ T := ENNReal.coe_le_coe.mp
      ((ENNReal.coe_toNNReal hfin.ne).trans_le hv.le)
    have hxv := hh hfin
    have hF : IsCadlag (F v) := by
      exact (PlanarMapsGrowthFragmentations.isCadlag_comp_monotone (hη.cadlag v)
        (continuous_const.add continuous_id) (fun _ _ hle => add_le_add_right hle s)).sub IsCadlag.const
    change W (M v) * G (M v) *
      ENNReal.ofReal (Real.exp (q * (windowDriver (F v)).1 (T - s) - (↑(T - s) : ℝ) * ψ)) = _
    rw [show windowDriver (F v) = (⟨F v, hF⟩ : DLoc) from windowDriver_coe (⟨F v, hF⟩ : DLoc),
      mul_comm (W (M v)) (G (M v)), mul_assoc, mul_comm _ (G (M v))]
    congr 1
    dsimp only [W]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, NNReal.coe_sub hs]
    change ENNReal.ofReal (Real.exp (q * x - (s : ℝ) * ψ +
      (q * (η v (s + (T - s)) - η v s) - ((T : ℝ) - s) * ψ))) = _
    rw [add_tsub_cancel_of_le hs, show η v s = x from hxv]
    congr 2
    ring
  calc
    _ = ∫⁻ v in E, J (M v, F v) ∂ν := (lintegral_congr_ae he).symm
    _ = ∫⁻ p, J p ∂(((ν.restrict E).map M).prod (ν.map η)) := by
      have hmap : (ν.restrict E).map (fun v => (M v, F v)) =
          ((ν.restrict E).map M).prod (ν.map η) := map_mark_future hη hk x T
      rw [← hmap, lintegral_map hJ (hm.prodMk hf)]
    _ = ∫⁻ p, W p * G p ∂((ν.restrict E).map M) := by
      rw [lintegral_prod _ hJ.aemeasurable]
      apply lintegral_congr
      intro p
      have hj : Measurable (fun y : Path => ENNReal.ofReal (Real.exp
          (q * (windowDriver y).1 (T - p.2.1.toNNReal) - (↑(T - p.2.1.toNNReal) : ℝ) * ψ))) :=
        (((DLoc.measurable_eval _).comp measurable_windowDriver).const_mul q).sub_const
          ((↑(T - p.2.1.toNNReal) : ℝ) * ψ) |>.exp.ennreal_ofReal
      dsimp only [J]
      rw [lintegral_const_mul _ hj, lintegral_map hj hηm]
      have hnormalized :
          (∫⁻ v, ENNReal.ofReal (Real.exp (q * (windowDriver (η v)).1 (T - p.2.1.toNNReal) -
            (↑(T - p.2.1.toNNReal) : ℝ) * ψ)) ∂ν) = 1 := by
        simp_rw [show ∀ v, (windowDriver (η v)).1 = η v from fun v =>
          congrArg Subtype.val (windowDriver_coe (⟨η v, hη.cadlag v⟩ : DLoc)), sub_eq_neg_add,
          Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [lintegral_const_mul _
          (((hη.measurable _).const_mul q).exp.ennreal_ofReal),
          lintegral_exp_marginal hη hk hq hqf, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
      rw [hnormalized, mul_one]
    _ = _ := lintegral_map (hW.mul hG) hm


private theorem iUnion_passage_horizons {A : Type*} (η : A → Path) (x : ℝ) :
    (⋃ n : ℕ, {v | upperPassage x (η v) < ((n : ℝ≥0) : ℝ≥0∞)}) =
      {v | upperPassage x (η v) < ⊤} := by
  ext v
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    exact hn.trans ENNReal.coe_lt_top
  · intro hv
    obtain ⟨n, hn⟩ := exists_nat_gt (upperPassage x (η v)).toNNReal
    exact ⟨n, by rwa [← ENNReal.coe_toNNReal hv.ne, ENNReal.coe_lt_coe]⟩

private def passageSlice {A : Type*} (Y : A → Path) (x : ℝ) (T : ℝ≥0∞) :=
  {v | upperPassage x (Y v) < T}

private theorem measurableSet_passageSlice (hy : IsDriver cm η ζ ν) (x : ℝ) (T : ℝ≥0∞) :
    MeasurableSet (passageSlice η x T) :=
  measurableSet_lt (measurable_upperPassage measurable_const hy.measurable hy.cadlag) measurable_const

private theorem mono_passageSlice {A : Type*} (Y : A → Path) (x : ℝ) :
    Monotone (passageSlice Y x) := fun _ _ ht _ hv => hv.trans_le ht

private theorem directed_passageSlice {A : Type*} (Y : A → Path) (x : ℝ) :
    Directed (· ⊆ ·) (fun n : ℕ => passageSlice Y x (n : ℝ≥0∞)) :=
  fun i j => ⟨max i j, mono_passageSlice Y x (by exact_mod_cast le_max_left i j),
    mono_passageSlice Y x (by exact_mod_cast le_max_right i j)⟩

private theorem iUnion_passageSlice {A : Type*} (Y : A → Path) (x : ℝ) :
    (⋃ n : ℕ, passageSlice Y x (n : ℝ≥0∞)) = passageSlice Y x ⊤ := by
  simpa only [passageSlice, ENNReal.coe_natCast] using iUnion_passage_horizons Y x

theorem lintegral_mark_esscher (h : IsStanding c ωm ωp) (hm : cm.IsShiftOf c ωm)
    (hp : cp.IsShiftOf c ωp) (hη : IsDriver cm η ζ ν) (hη' : IsDriver cp η' ζ' ν')
    {x : ℝ} (hhit : ∀ᵐ v ∂ν, upperPassage x (η v) < ⊤ →
      η v (upperPassage x (η v)).toNNReal = x)
    (hfinite : ∀ᵐ v ∂ν', upperPassage x (η' v) < ⊤)
    {G : ℝ × ℝ≥0∞ × Path → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ v, G (passageMark x (η' v)) ∂ν') =
      ENNReal.ofReal (Real.exp ((ωp - ωm) * x)) *
        ∫⁻ v in {v | upperPassage x (η v) < ⊤}, G (passageMark x (η v)) ∂ν := by
  classical
  let a := ωp - ωm
  have ha : 0 ≤ a := sub_nonneg.mpr h.lt.le
  have hr : cm.Psi a = 0 := psi_lower_root h hm
  have hk := N13.killing_eq_zero_of_shift h.kappa_lower hm
  have hslice (T : ℝ≥0) :
      (∫⁻ v in passageSlice η' x T, G (passageMark x (η' v)) ∂ν') =
        ENNReal.ofReal (Real.exp (a * x)) *
          ∫⁻ v in passageSlice η x T, G (passageMark x (η v)) ∂ν := by
    let P (f : Iic T → ℝ) : Path := fun t => f ⟨min t T, min_le_right _ _⟩
    let K (f : Iic T → ℝ) := passageMark x (windowDriver (P f)).1
    let L (f : Iic T → ℝ) := if (K f).2.1 < (T : ℝ≥0∞) then G (K f) else 0
    have hP : Measurable P := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have hK : Measurable K :=
      N17.measurable_passageMark_dloc measurable_const (measurable_windowDriver.comp hP)
    have hL : Measurable L := (hG.comp hK).ite
      (measurableSet_lt (measurable_fst.comp (measurable_snd.comp hK)) measurable_const)
      measurable_const
    have hLpast (y : Path) (hy : IsCadlag y) :
        L (fun t => y t) = (passageSlice id x T).indicator (fun z => G (passageMark x z)) y := by
      let f := N5.driverPrefix T (⟨y, hy⟩ : DLoc)
      have hPf : P (fun t => y t) = f.1 := rfl
      have hEq : EqOn y f.1 (Iic T) := fun t ht => by
        change y t = y (min t T)
        rw [min_eq_left (show t ≤ T from ht)]
      have hKf : K (fun t => y t) = passageMark x f.1 := by
        dsimp only [K]
        rw [hPf, windowDriver_coe]
      by_cases hv : y ∈ passageSlice id x T
      · have hv' : upperPassage x y < (T : ℝ≥0∞) := hv
        have ht := N17.upperPassage_eq_of_eqOn_before hEq hv'
        have htime := ENNReal.coe_le_coe.mp
          ((ENNReal.coe_toNNReal (ne_top_of_lt hv')).trans_le hv'.le)
        have hmark : passageMark x f.1 = passageMark x y := by
          unfold passageMark
          rw [ht]
          congr 2
          funext t
          exact (hEq ((min_le_right _ _).trans htime)).symm
        rw [indicator_of_mem hv]
        simp only [L, hKf, hmark]
        exact ite_eq_left hv
      · have hn : ¬ upperPassage x f.1 < (T : ℝ≥0∞) := by
          intro hlt
          apply hv
          change upperPassage x y < (T : ℝ≥0∞)
          rwa [N17.upperPassage_eq_of_eqOn_before hEq.symm hlt]
        rw [indicator_of_notMem hv]
        simp only [L, hKf]
        exact ite_eq_right hn
    have ht := lintegral_horizon h hm hp hη hη' T hL
    have hl (v : Ω) : L (N6.driverPast η T v) =
        (passageSlice η x T).indicator (fun w => G (passageMark x (η w))) v :=
      hLpast (η v) (hη.cadlag v)
    have hl' (v : Ω') : L (N6.driverPast η' T v) =
        (passageSlice η' x T).indicator (fun w => G (passageMark x (η' w))) v :=
      hLpast (η' v) (hη'.cadlag v)
    simp_rw [hl, hl'] at ht
    have hi (v : Ω) : ENNReal.ofReal (Real.exp (a * η v T)) *
        (passageSlice η x T).indicator (fun w => G (passageMark x (η w))) v =
        (passageSlice η x T).indicator (fun w => ENNReal.ofReal (Real.exp (a * η w T)) *
          G (passageMark x (η w))) v := by
      by_cases hv : v ∈ passageSlice η x T
      · rw [indicator_of_mem hv, indicator_of_mem hv]
      · rw [indicator_of_notMem hv, indicator_of_notMem hv, mul_zero]
    change (∫⁻ v, ENNReal.ofReal (Real.exp (a * η v T)) *
      (passageSlice η x T).indicator (fun w => G (passageMark x (η w))) v ∂ν) = _ at ht
    simp_rw [hi] at ht
    rw [lintegral_indicator (measurableSet_passageSlice hη x T),
      lintegral_indicator (measurableSet_passageSlice hη' x T)] at ht
    have hstop := lintegral_endpoint_on_passage hη hk ha (hr ▸ EReal.zero_ne_top) hhit T hG
    simp only [hr, EReal.toReal_zero, mul_zero, sub_zero] at hstop
    change (∫⁻ v in passageSlice η x T, _ ∂ν) =
      (∫⁻ v in passageSlice η x T, _ ∂ν) at hstop
    have hgm : Measurable (fun v => G (passageMark x (η v))) :=
      hG.comp (measurable_passageMark hη measurable_const)
    rw [← ht, hstop, lintegral_const_mul _ hgm]
  have hae : passageSlice η' x ⊤ =ᵐ[ν'] univ := hfinite.mono fun _ hv => propext (iff_true_intro hv)
  rw [← Measure.restrict_univ (μ := ν'), ← Measure.restrict_congr_set hae]
  change (∫⁻ v in passageSlice η' x ⊤, _ ∂ν') = _ * ∫⁻ v in passageSlice η x ⊤, _ ∂ν
  rw [← iUnion_passageSlice η x, ← iUnion_passageSlice η' x,
    setLIntegral_iUnion_of_directed _ (directed_passageSlice η' x),
    setLIntegral_iUnion_of_directed _ (directed_passageSlice η x), ENNReal.mul_iSup]
  congr 1
  funext n
  simpa only [ENNReal.coe_natCast] using hslice (n : ℝ≥0)

/-- The non-passage part of the normalized endpoint expectation tends to zero
when a smaller Laplace parameter has a strictly smaller exponent. -/
theorem lintegral_normalized_passage (hη : IsDriver cm η ζ ν) (hk : cm.killing = 0)
    {x q r : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) (hqf : cm.Psi q ≠ ⊤)
    (hrf : cm.Psi r ≠ ⊤) (hgap : (cm.Psi r).toReal < (cm.Psi q).toReal)
    (hhit : ∀ᵐ v ∂ν, upperPassage x (η v) < ⊤ →
      η v (upperPassage x (η v)).toNNReal = x) :
    (∫⁻ v in {v | upperPassage x (η v) < ⊤},
      ENNReal.ofReal (Real.exp (q * x - (upperPassage x (η v)).toReal * (cm.Psi q).toReal))
        ∂ν) = 1 := by
  let ψ := (cm.Psi q).toReal
  let δ := (cm.Psi r).toReal - ψ
  let W (v : Ω) :=
    ENNReal.ofReal (Real.exp (q * x - (upperPassage x (η v)).toReal * ψ))
  let B (n : ℕ) := ∫⁻ v in passageSlice η x (n : ℝ≥0∞), W v ∂ν
  let H (n : ℕ) (v : Ω) := ENNReal.ofReal (Real.exp (q * η v (n : ℝ≥0) - (n : ℝ) * ψ))
  let R (n : ℕ) := ∫⁻ v in (passageSlice η x (n : ℝ≥0∞))ᶜ, H n v ∂ν
  have hsum (n : ℕ) : B n + R n = 1 := by
    have Hstop := lintegral_endpoint_on_passage hη hk (hr.trans hrq) hqf hhit
      (n : ℝ≥0) (G := fun _ => 1) measurable_const
    have hb : (∫⁻ v in passageSlice η x (n : ℝ≥0∞), H n v ∂ν) = B n := by
      simpa only [mul_one, passageSlice, H, B, W, ψ, ENNReal.coe_natCast, NNReal.coe_natCast]
        using Hstop
    rw [← hb, show R n = _ from rfl, lintegral_add_compl _ (measurableSet_passageSlice hη x _)]
    dsimp only [H]
    simp_rw [sub_eq_neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_const_mul _ (((hη.measurable _).const_mul q).exp.ennreal_ofReal),
      lintegral_exp_marginal hη hk (hr.trans hrq) hqf, NNReal.coe_natCast,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp [ψ]
  have hbound (n : ℕ) :
      R n ≤ ENNReal.ofReal (Real.exp ((q - r) * x + (n : ℝ) * δ)) := by
    let C := (passageSlice η x (n : ℝ≥0∞))ᶜ
    have hC : MeasurableSet C := (measurableSet_passageSlice hη x _).compl
    have hg : Measurable (fun v => ENNReal.ofReal (Real.exp (r * η v (n : ℝ≥0)))) :=
      ((hη.measurable _).const_mul r).exp.ennreal_ofReal
    calc
      _ ≤ ∫⁻ v in C, ENNReal.ofReal (Real.exp ((q - r) * x - (n : ℝ) * ψ)) *
          ENNReal.ofReal (Real.exp (r * η v (n : ℝ≥0))) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hC, hhit.filter_mono (ae_mono Measure.restrict_le_self)]
          with v hv hh
        have hle : ((n : ℝ≥0) : ℝ≥0∞) ≤ upperPassage x (η v) := by
          simpa only [C, mem_compl_iff, passageSlice, mem_ofPred_eq, not_lt, ENNReal.coe_natCast]
            using hv
        have hlevel : η v (n : ℝ≥0) ≤ x := by
          rcases hle.lt_or_eq with ht | ht
          · exact N17.le_level_before_upperPassage ht
          · have hv' : upperPassage x (η v) < ⊤ := ht ▸ ENNReal.coe_lt_top
            rw [← ENNReal.toNNReal_coe (n : ℝ≥0), ht, hh hv']
        dsimp only [H]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hrq) (sub_nonneg.mpr hlevel)]
      _ ≤ ∫⁻ v, ENNReal.ofReal (Real.exp ((q - r) * x - (n : ℝ) * ψ)) *
          ENNReal.ofReal (Real.exp (r * η v (n : ℝ≥0))) ∂ν :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        rw [lintegral_const_mul _ hg, lintegral_exp_marginal hη hk hr hrf, NNReal.coe_natCast,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        dsimp [δ]
        ring
  have hr0 : Tendsto R atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) * δ) atTop atBot :=
      (tendsto_mul_const_atBot_of_neg (sub_neg.mpr hgap)).2 tendsto_natCast_atTop_atTop
    have ht' : Tendsto (fun n : ℕ => (q - r) * x + (n : ℝ) * δ) atTop atBot :=
      tendsto_atBot_add_const_left _ _ ht
    have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp ht')
    simp only [ENNReal.ofReal_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) hbound
  have hm : Monotone B := fun i j hij =>
    lintegral_mono' (Measure.restrict_mono
      (mono_passageSlice η x (by exact_mod_cast hij)) le_rfl) le_rfl
  have hlim := (tendsto_atTop_iSup hm).add hr0
  have hs : (fun n => B n + R n) = fun _ => (1 : ℝ≥0∞) := funext hsum
  rw [hs, add_zero] at hlim
  change (∫⁻ v in passageSlice η x ⊤, W v ∂ν) = _
  rw [← iUnion_passageSlice η x, setLIntegral_iUnion_of_directed W (directed_passageSlice η x)]
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end GrowthFragmentationArea.N4
