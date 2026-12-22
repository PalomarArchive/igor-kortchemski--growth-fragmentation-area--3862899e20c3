/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N1Bridges
public import GrowthFragmentationMartingales.Proofs.Entrance.FirstPassage
public import GrowthFragmentationMartingales.Proofs.Entrance.LayerMoment
public import GrowthFragmentationMartingales.Proofs.Entrance.CycleLaw
public import GrowthFragmentationMartingales.Proofs.S42.SpectralPassage
public import GrowthFragmentationMartingales.Proofs.C35.Lifetime
public import GrowthFragmentationMartingales.Proofs.T33.ShiftedLaw
public import GrowthFragmentationMartingales.Proofs.ExistsShift
public import GrowthFragmentationMartingales.Proofs.Lemma2_1
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Helpers for Node N4

Basic passage and spectral-negativity lemmas for the spectrally negative drivers `η^±`, and the
negative drift of the lower driver.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.Xi (signedJump)
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)
open BGW.Skorokhod (DLoc)
open GrowthFragmentationMartingales.N17 (measurable_upperPassage passageMark measurable_passageMark
  beforeCut_passageMark)

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

/-- The first passage above a positive level agrees with the strict-crossing infimum when the
path starts at `0`. -/
theorem passageAbove_eq_upperPassage {y : Path} (hy0 : y 0 = 0) {x : ℝ} (hx : 0 < x) :
    passageAbove y x = N17.upperPassage x y := by
  unfold passageAbove N17.upperPassage
  simp only [iInf_and]
  apply le_antisymm
  · refine le_iInf fun t => le_iInf fun h => ?_
    have ht : 0 < t := lt_of_le_of_ne (bot_le : (0 : ℝ≥0) ≤ t) fun h0 => by
      have hy0' : y t = 0 := by rw [← h0]; exact hy0
      exact hx.not_ge (le_of_lt (hy0' ▸ h))
    exact iInf_le_of_le t (iInf_le_of_le ht (iInf_le_of_le h le_rfl))
  · refine le_iInf fun t => le_iInf fun ht => le_iInf fun h => ?_
    exact iInf_le_of_le t (iInf_le_of_le h le_rfl)

/-- The tilted Lévy measure of a spectrally negative characteristic has no mass on `(0, ∞)`. -/
theorem tiltedLevy_Ioi_eq_zero_local {c : Characteristics} (w : ℝ)
    (hc : c.levy (Ioi 0) = 0) : tiltedLevy c w (Ioi 0) = 0 := by
  have himage := N2Shift.imageLevy_apply_eq_zero_of_subset_Ici (c := c)
    measurableSet_Ioi (Ioi_subset_Ici_self (a := (0 : ℝ)))
  have hb : N2Shift.baseLevy c (Ioi 0) = 0 := by
    rw [N2Shift.baseLevy, Measure.add_apply, hc, himage, zero_add]
  rw [N2Shift.tiltedLevy_eq, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_eq_zero.mpr hb, lintegral_zero_measure]

/-- A driver whose shifted characteristics have no positive jumps has no positive jumps almost
surely, for any root `ω` of `κ` (not necessarily the admissible root). -/
theorem ae_signedJump_nonpos_of_shift_of_root {c c' : Characteristics} {ω : ℝ}
    (hω : 0 < ω) (hκ : c.kappa ω = 0) (hneg : c.levy (Ioi 0) = 0)
    (hfin : ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Icc ω (ω + r), c.kappa q ≠ ⊤)
    (hs : c'.IsShiftOf c ω)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) : ∀ᵐ w ∂μ, ∀ s, 0 < s → signedJump (y w) s ≤ 0 := by
  obtain ⟨c₀, hk₀, _, hl, hs₀⟩ := exists_shift_tilted c ω hω hκ hfin
  have hk' : c'.killing = 0 := N13.killing_eq_zero_of_shift hκ hs
  have hψ (r : ℝ) (hr : 0 ≤ r) : c'.Psi r = c₀.Psi r := (hs r hr).trans (hs₀ r hr).symm
  let hy₀ : IsDriver c₀ y ζ μ :=
    { hy with
      laplace := fun s t hst r hr hfin => by
        rw [← hψ r hr, hk₀, ← hk']
        exact hy.laplace s t hst r hr (hψ r hr ▸ hfin)
      lifetime_gt := fun t => by rw [hk₀, ← hk']; exact hy.lifetime_gt t }
  exact N28.ae_signedJump_nonpos hy₀
    (show c₀.levy (Ioi 0) = 0 by rw [hl, tiltedLevy_Ioi_eq_zero_local ω hneg])

/-- At the lower root, the shifted Laplace exponent has a strictly negative right derivative at
zero. Adapted from the proof of `Corollary3_5`. -/
private theorem mean_lt_zero_of_exp_local {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {X : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hX : Integrable X ν)
    (hexp : Integrable (fun v => Real.exp (a * X v)) ν)
    (hm : mgf X ν a = 1) (hnd : ¬ X =ᵐ[ν] 0) : (∫ v, X v ∂ν) < 0 := by
  let D v := Real.exp (a * X v) - (a * X v + 1)
  have hD : Integrable D ν := hexp.sub ((hX.const_mul a).add (integrable_const 1))
  have hD0 : 0 ≤ D := fun v => sub_nonneg.mpr (Real.add_one_le_exp _)
  have hdpos : 0 < ∫ v, D v ∂ν := by
    refine lt_of_le_of_ne (integral_nonneg hD0) fun he => hnd ?_
    have hzero := (integral_eq_zero_iff_of_nonneg hD0 hD).mp he.symm
    filter_upwards [hzero] with v hv
    by_contra hn
    exact (Real.add_one_lt_exp (mul_ne_zero ha.ne' hn)).ne (sub_eq_zero.mp hv).symm
  have he : (∫ v, D v ∂ν) = -(a * ∫ v, X v ∂ν) := by
    have hlin : Integrable (fun v => a * X v + 1) ν :=
      (hX.const_mul a).add (integrable_const 1)
    change (∫ v, Real.exp (a * X v) - (a * X v + 1) ∂ν) = _
    rw [integral_sub hexp hlin, integral_add (hX.const_mul a) (integrable_const 1),
      integral_const_mul]
    change mgf X ν a - (a * (∫ v, X v ∂ν) + ∫ _ : Ω, (1 : ℝ) ∂ν) = _
    simp [hm]
  rw [he] at hdpos
  exact lt_of_not_ge fun h => (not_lt_of_ge (mul_nonneg ha.le h)) (neg_pos.mp hdpos)

/-- The lower driver has a strictly negative drift: its exponent has a negative right derivative
at zero. -/
theorem lower_shift_derivative {c c' : Characteristics} {wm wp : ℝ}
    (hu : c.IsUpperRoot wp) (hl : c.IsLowerRoot wm wp)
    (hs : c'.IsShiftOf c wm)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {η : Ω → Path} {l : Ω → ℝ≥0∞}
    (hη : IsDriver c' η l ν) :
    ∃ d : ℝ, d < 0 ∧ HasDerivWithinAt (fun q => (c'.Psi q).toReal) d (Ici 0) 0 := by
  obtain ⟨_, hlt, hroot, hfin, d, hder⟩ := hl
  have hk := N13.killing_eq_zero_of_shift hroot hs
  have hzero : c'.Psi 0 = 0 := by simpa [hroot] using hs 0 le_rfl
  have hder' : HasDerivWithinAt (fun q => (c'.Psi q).toReal) d (Ici 0) 0 := by
    have hcomp := hder.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).add_const wm).hasDerivWithinAt
      (show MapsTo (fun q : ℝ => q + wm) (Ici 0) (Ici wm) from fun q hq => by
        exact le_add_of_nonneg_left hq) (by simp)
    refine (show HasDerivWithinAt (fun q : ℝ => c.kappaReal (q + wm)) d (Ici 0) 0 by
      simpa only [Function.comp_def, id_eq, mul_one] using hcomp).congr
      (fun q hq => congrArg EReal.toReal (hs q hq)) ?_
    exact congrArg EReal.toReal (hs 0 le_rfl)
  let a := wp - wm
  have ha : 0 < a := sub_pos.mpr hlt
  have heq : c'.Psi a = 0 := by
    rw [hs a ha.le, show a + wm = wp by dsimp [a]; ring, hu.2.2.1]
  have hnear : ∀ᶠ q in 𝓝[>] 0, c'.Psi q ≠ ⊤ :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨a, ha, fun q hq => by
      change c'.Psi q ≠ ⊤
      rw [hs q hq.1.le]
      exact hfin _ ⟨by linarith [hq.1], by dsimp [a] at hq; linarith [hq.2]⟩⟩
  let _ : IsProbabilityMeasure ν := hη.isProbabilityMeasure
  have hfa : c'.Psi a ≠ ⊤ := heq ▸ EReal.zero_ne_top
  have hm := DriverLLN.integrable_marginal_and_integral_eq c' η l ν hη hk hzero ha hfa hder' hnear 1
  have hnd : ¬ (fun v => η v 1) =ᵐ[ν] 0 := by
    intro hz
    obtain ⟨du, hdu, hdu'⟩ := hu.2.2.2
    have hne : ∀ᶠ z in 𝓝[>] wp, c.kappaReal z ≠ 0 :=
      (hdu'.eventually_ne hdu.ne' (c := 0)).filter_mono
        (nhdsWithin_mono _ fun _ hz => ne_of_gt hz)
    have hright : ∀ᶠ z in 𝓝[>] wp, wp < z := self_mem_nhdsWithin
    obtain ⟨z, hzne, hzfin, hzgt⟩ :=
      (hne.and ((hu.2.1.filter_mono nhdsWithin_le_nhds).and hright)).exists
    let q := z - wm
    have hq : 0 ≤ q := by dsimp [q]; linarith
    have hshift : c'.Psi q = c.kappa z := by rw [hs q hq, show q + wm = z by dsimp [q]; ring]
    have hmgf := DriverLLN.mgf_marginal c' η l ν hη hk 1 hq (hshift ▸ hzfin)
    have hz' : mgf (fun v => η v 1) ν q = 1 := by
      change (∫ v, Real.exp (q * η v 1) ∂ν) = _
      rw [integral_congr_ae (g := fun _ => 1) (hz.mono fun v hv => by simp [hv])]
      simp
    rw [hz', hshift] at hmgf
    apply hzne
    unfold Characteristics.kappaReal
    exact Real.exp_injective (by simpa using hmgf.symm)
  have he := DriverLLN.mgf_marginal c' η l ν hη hk 1 ha.le hfa
  have hneg := mean_lt_zero_of_exp_local ha hm.1
    (DriverLLN.integrable_exp_marginal c' η l ν hη hk 1 ha.le hfa) (by simpa [heq] using he) hnd
  exact ⟨d, by simpa [hm.2] using hneg, hder'⟩

/-- A nonzero mean for the shifted driver gives an eventual linear bound in the drift direction
(universe-polymorphic version of `N22.ae_linear_drift`). -/
private theorem eventually_linear_lower_local {y : Path} {M : ℕ → ℝ} {d : ℝ} (hd : 0 < d)
    (hbound : ∀ n : ℕ, ∀ t : ℝ≥0, n ≤ t → t < n + 1 → |y t - y n| ≤ M n)
    (hy : Tendsto (fun n : ℕ => y n / (n : ℝ)) atTop (𝓝 d))
    (hM : Tendsto (fun n : ℕ => M n / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ t : ℝ≥0 in atTop, d / 2 * (t : ℝ) ≤ y t := by
  let z (t : ℝ≥0) := y t - d / 2 * (t : ℝ)
  have hdiv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => z n / (n : ℝ)) atTop (𝓝 (d / 2)) := by
    have h := hy.sub (tendsto_const_nhds (x := d / 2))
    rw [show d - d / 2 = d / 2 by ring] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [z, sub_div, hn0]
  have hosc : Tendsto (fun n : ℕ => (M n + d / 2) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, add_mul] using hM.add (hdiv.const_mul (d / 2))
  have hz : Tendsto z atTop atTop := by
    refine DriverLLN.tendsto_atTop_of_nat_div_of_block_div (half_pos hd) ?_ hlim hosc
    intro n t hn ht
    have hn' : (n : ℝ) ≤ t := by exact_mod_cast hn
    have ht' : (t : ℝ) < (n : ℝ) + 1 := by exact_mod_cast ht
    rw [show z t - z n = (y t - y n) + -(d / 2 * ((t : ℝ) - n)) by
      simp only [z, NNReal.coe_natCast]; ring]
    refine (abs_add_le _ _).trans (add_le_add (hbound n t hn ht) ?_)
    rw [abs_neg, abs_of_nonneg (mul_nonneg (half_pos hd).le (sub_nonneg.mpr hn'))]
    nlinarith
  exact (tendsto_atTop.mp hz 0).mono fun t ht => sub_nonneg.mp ht

/-- A driver whose exponent has a negative nonzero right derivative at zero drifts to `-∞`
almost surely (universe-polymorphic version of `N22.ae_linear_drift`). -/
theorem ae_tendsto_atBot_of_neg_deriv {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {η : Ω → Path} {ζ : Ω → ℝ≥0∞} (hη : IsDriver c η ζ ν)
    (hk : c.killing = 0) (hzero : c.Psi 0 = 0) {d : ℝ} (hd : d < 0)
    (hder : HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0) :
    ∀ᵐ w ∂ν, Tendsto (η w) atTop atBot := by
  let _ : IsProbabilityMeasure ν := hη.isProbabilityMeasure
  obtain ⟨r, hr, hfin⟩ := DriverLLN.exists_psi_ne_top_Ioo_of_deriv c hd.ne hzero hder
  let a := r / 2
  have ha : 0 < a := half_pos hr
  have hfa : c.Psi a ≠ ⊤ := hfin a ⟨ha, half_lt_self hr⟩
  have hnear : ∀ᶠ q in 𝓝[>] 0, c.Psi q ≠ ⊤ :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨r, hr, hfin⟩
  have hm := DriverLLN.integrable_marginal_and_integral_eq c η ζ ν hη hk hzero ha hfa hder hnear 1
  have hn := DriverLLN.tendsto_nat_div c η ζ ν hη hk hm.1 hr hfin
  rw [show (∫ v, η v 1 ∂ν) = d by simpa using hm.2] at hn
  filter_upwards [DriverLLN.ae_lifetime_eq_top c η ζ ν hη hk, hn,
    DriverLLN.ae_tendsto_blockOscillation_div c η ν hη hk hzero ha hfa hder hnear hr hfin]
    with v hv hn' hosc
  have hb := DriverLLN.abs_increment_le_blockOscillation c η ν hη v
  have hb' (n : ℕ) (t : ℝ≥0) (hn : (n : ℝ≥0) ≤ t) (ht : t < n + 1) :
      |(-η v t) - (-η v n)| ≤ DriverLLN.blockOscillation η v n := by
    rw [neg_sub_neg, abs_sub_comm]
    exact hb n t hn ht
  have h := eventually_linear_lower_local (neg_pos.mpr hd) hb'
    (by simpa only [neg_div] using hn'.neg) hosc
  have h' : ∀ᶠ t : ℝ≥0 in atTop, η v t ≤ d / 2 * (t : ℝ) := by
    filter_upwards [h] with t ht
    linarith
  have hd2 : d / 2 < 0 := by linarith
  have hlin : Tendsto (fun s : ℝ≥0 => d / 2 * (s : ℝ)) atTop atBot := by
    rw [tendsto_atBot]
    intro M
    refine eventually_atTop.mpr ⟨⟨max 0 (M / (d / 2)), le_max_left _ _⟩, ?_⟩
    intro s hs
    have hs' : M / (d / 2) ≤ (s : ℝ) :=
      le_trans (le_max_right _ _) (NNReal.coe_le_coe.mpr hs)
    have hmul := mul_le_mul_of_nonpos_left hs' hd2.le
    rwa [mul_div_cancel₀ _ (ne_of_lt hd2)] at hmul
  rw [tendsto_atBot]
  intro M
  filter_upwards [h', hlin.eventually (eventually_le_atBot M)] with s hs hMs
  exact hs.trans hMs

/-- Positive drift version of `driver_tendsto_atTop`, universe-polymorphic. -/
theorem driver_tendsto_atTop_local (c : Characteristics) (hkill : c.killing = 0)
    (hzero : c.Psi 0 = 0)
    (hd : ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (fun q => (c.Psi q).toReal) d (Ici 0) 0) :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (η : Ω → Path) (ζ : Ω → ℝ≥0∞),
      IsDriver c η ζ μ → ∀ᵐ ω ∂μ, ζ ω = ⊤ ∧ Tendsto (η ω) atTop atTop := by
  obtain ⟨d, hd, hder⟩ := hd
  obtain ⟨r, hr, hfin⟩ := DriverLLN.exists_psi_ne_top_Ioo_of_deriv c hd.ne' hzero hder
  let a : ℝ := r / 2
  have ha : 0 < a := half_pos hr
  have hfa : c.Psi a ≠ ⊤ := hfin a ⟨ha, half_lt_self hr⟩
  have hfin' : ∀ᶠ q in 𝓝[>] 0, c.Psi q ≠ ⊤ :=
    (nhdsGT_basis (0 : ℝ)).mem_iff.mpr ⟨r, hr, hfin⟩
  intro Ω _ μ η ζ h
  let _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hmoment := DriverLLN.integrable_marginal_and_integral_eq c η ζ μ h hkill hzero ha hfa hder hfin' 1
  have hmean : (∫ ω, η ω 1 ∂μ) = d := by simpa using hmoment.2
  have hnat := DriverLLN.tendsto_nat_div c η ζ μ h hkill hmoment.1 hr hfin
  rw [hmean] at hnat
  have hosc := DriverLLN.ae_tendsto_blockOscillation_div c η μ h hkill hzero ha hfa hder hfin' hr hfin
  filter_upwards [DriverLLN.ae_lifetime_eq_top c η ζ μ h hkill, hnat, hosc] with ω hlife hnat' hosc'
  refine ⟨hlife, DriverLLN.tendsto_atTop_of_nat_div_of_block_div hd ?_ hnat' hosc'⟩
  exact DriverLLN.abs_increment_le_blockOscillation c η μ h ω

/-- All drivers of a shift at the admissible root have infinite lifetime and drift to infinity. -/
theorem shifted_driver_tendsto_atTop_local {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {η : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hη : IsDriver c' η ζ μ) : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (η w) atTop atTop := by
  obtain ⟨hk, hzero, hd⟩ := N17.shift_positive_mean hc hs
  exact driver_tendsto_atTop_local c' hk hzero hd μ η ζ hη

/-- The stopped path and the restarted path are independent at the upper passage time, and the
restarted path has the law of the original driver. -/
theorem measure_passagePath_inter_future {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {η : Ω → Path} {ζ : Ω → ℝ≥0∞} (hη : IsDriver c η ζ ν)
    (hk : c.killing = 0) {x : ℝ} (hx : 0 < x)
    {U V : Set Path} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    let E := {w | passageAbove (η w) x < ⊤}
    let Q (w : Ω) : Path := fun t => η w (min t (passageAbove (η w) x).toNNReal)
    let F (w : Ω) : Path := futurePath (η w) (passageAbove (η w) x).toNNReal
    ν (E ∩ Q ⁻¹' U ∩ F ⁻¹' V) = ν (E ∩ Q ⁻¹' U) * ν (η ⁻¹' V) := by
  intro E Q F
  let τ (w : Ω) := N17.upperPassage x (η w)
  let T (w : Ω) := (τ w).toNNReal
  have hTeq (w : Ω) : T w = (passageAbove (η w) x).toNNReal := by
    simp only [T, τ, passageAbove_eq_upperPassage (hη.zero w) hx]
  have hEeq : E = {w | τ w < ⊤} := by
    ext w; simp only [E, τ, mem_ofPred_eq, passageAbove_eq_upperPassage (hη.zero w) hx]
  have hQeq : ∀ w, Q w = fun t => η w (min t (T w)) := by
    intro w; funext t; simp only [Q, hTeq w]
  have hFeq : ∀ w, F w = futurePath (η w) (T w) := by
    intro w; simp only [F, hTeq w]
  have hTmeas : Measurable T := ENNReal.measurable_toNNReal.comp
    (measurable_upperPassage measurable_const hη.measurable hη.cadlag)
  have hηpath : Measurable (fun w : Ω => η w) := measurable_pi_iff.mpr hη.measurable
  have hQm : Measurable Q := by
    rw [funext hQeq]
    apply measurable_pi_iff.mpr
    intro t
    exact DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hη).prodMk
      ((measurable_const : Measurable fun _ : Ω => t).min hTmeas))
  have hFm : Measurable F := by
    rw [funext hFeq]
    apply measurable_pi_iff.mpr
    intro t
    exact (DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hη).prodMk
        (hTmeas.add_const t))).sub
      (DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hη).prodMk hTmeas))
  let S : Set (ℝ × ℝ≥0∞ × Path) := univ ×ˢ (univ ×ˢ U)
  have hS : MeasurableSet S := MeasurableSet.univ.prod (MeasurableSet.univ.prod hU)
  let A : Set Ω := (fun w => passageMark x (η w)) ⁻¹' S
  have hA : MeasurableSet A := (measurable_passageMark hη measurable_const) hS
  have hAeq : A = Q ⁻¹' U := by
    ext w
    simp only [A, S, mem_preimage, mem_prod, mem_univ, true_and]
    have hpath : (passageMark x (η w)).2.2 = fun t => η w (min t (T w)) := rfl
    rw [show Q w = (passageMark x (η w)).2.2 from (hQeq w).trans hpath.symm]
  have hBC := beforeCut_passageMark hη x hS
  have hrestart := N6.map_driverRestart_stopped hη
    (measurable_upperPassage measurable_const hη.measurable hη.cadlag) hA hBC
  let E' : Set Ω := A ∩ {w | τ w < ζ w}
  have hlife : ∀ᵐ w ∂ν, ζ w = ⊤ := DriverLLN.ae_lifetime_eq_top c η ζ ν hη hk
  have hE'a : E' =ᵐ[ν] A ∩ E := by
    filter_upwards [hlife] with w hw
    simp only [E', E, mem_inter_iff, mem_ofPred_eq, hEeq, hw, lt_top_iff_ne_top]
  have hF' : Measurable (fun w : Ω => futurePath (η w) (T w)) := by
    apply measurable_pi_iff.mpr
    intro s
    exact (DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hη).prodMk
        (hTmeas.add_const s))).sub
      (DLoc.measurable_eval₂.comp ((N4.measurable_driverPath hη).prodMk hTmeas))
  have hHm : Measurable (fun w : Ω => (futurePath (η w) (T w), ζ w - (T w : ℝ≥0∞))) :=
    hF'.prodMk (hη.measurable_lifetime.sub (measurable_coe_nnreal_ennreal.comp hTmeas))
  have hproj := congrArg (fun m : Measure (Path × ℝ≥0∞) => m.map Prod.fst) hrestart
  rw [Measure.map_map measurable_fst hHm, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_map measurable_fst ((measurable_pi_iff.mpr hη.measurable).prodMk
      hη.measurable_lifetime)] at hproj
  have hproj' : (ν.restrict E').map (fun w => futurePath (η w) (T w)) = ν E' • ν.map η := by
    simpa only [Function.comp_def] using hproj
  have hV' := congrArg (fun m : Measure Path => m V) hproj'
  rw [Measure.map_apply hF' hV, Measure.restrict_apply (hF' hV), inter_comm,
      Measure.smul_apply, Measure.map_apply hηpath hV, smul_eq_mul] at hV'
  -- replace E' by A ∩ E
  have hE'V : E' ∩ (fun w => futurePath (η w) (T w)) ⁻¹' V
      =ᵐ[ν] (A ∩ E) ∩ (fun w => futurePath (η w) (T w)) ⁻¹' V := by
    filter_upwards [hE'a] with w hw
    simp only [mem_inter_iff, hw]
  rw [measure_congr hE'V, measure_congr hE'a, hAeq] at hV'
  have hG : (fun w => futurePath (η w) (T w)) = F := (funext hFeq).symm
  rw [hG] at hV'
  simpa only [inter_comm, inter_left_comm, inter_assoc] using hV'

end GrowthFragmentationArea
