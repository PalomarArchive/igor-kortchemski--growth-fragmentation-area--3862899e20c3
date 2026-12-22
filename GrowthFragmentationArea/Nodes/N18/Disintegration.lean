/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N18.CanonicalScaling
public import GrowthFragmentationArea.Nodes.N18.AreaConditioning
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N18

private theorem lintegral_radial_tail {D k r : ℝ} (hD : 0 < D) (hk : 0 < k) (hr : 0 < r) :
    (∫⁻ s in Ioi r, ENNReal.ofReal (D * k * s ^ (-1 - k))) =
      ENNReal.ofReal (D * r ^ (-k)) := by
  have ha : -1 - k < -1 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_Ioi_rpow_of_lt ha hr).const_mul (D * k))
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
      mul_nonneg (mul_nonneg hD.le hk.le) (Real.rpow_nonneg (hr.trans hs).le _))]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hr,
    show -1 - k + 1 = -k by ring]
  congr 1
  field_simp [hk.ne']

theorem disintegrate {N : Measure CellSys} {α q δ D : ℝ}
    (hq : 0 < q) (hδ : 0 < δ) (hD : 0 < D)
    (hpos : ∀ᵐ X ∂N, 0 < sysArea q X)
    (hscale : ∀ b : ℝ, 0 < b → N.map (scaleSys α b) = ENNReal.ofReal (b ^ δ) • N)
    (htail : ∀ r : ℝ, 0 < r → N {X | r < sysArea q X} = ENNReal.ofReal (D * r ^ (-(δ / q))))
    (B : Set CellSys) (hB : MeasurableSet B) :
    let K : ℝ → Measure CellSys := fun r =>
      (ENNReal.ofReal (1 / D) • N.restrict {X | 1 < sysArea q X}).map
        (fun X => areaNormalization α q (r, X))
    N B = ∫⁻ r in Ioi 0, K r B * ENNReal.ofReal (D * (δ / q) * r ^ (-1 - δ / q)) := by
  let k := δ / q
  have hk : 0 < k := div_pos hδ hq
  let A := sysArea q
  have hA := measurable_sysArea q
  let F (X : CellSys) := areaNormalization α q (1, X)
  have hF : Measurable F := (measurable_areaNormalization α q).comp measurable_prodMk_left
  let S (r : ℝ) := {X | r < A X}
  have hS (r : ℝ) : MeasurableSet (S r) := measurableSet_lt measurable_const hA
  let P := ENNReal.ofReal (1 / D) • N.restrict (S 1)
  let L := P.map F
  have hTailOne : N (S 1) = ENNReal.ofReal D := by simpa [S, A] using htail 1 one_pos
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    change (ENNReal.ofReal (1 / D) • N.restrict (S 1)) univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, hTailOne]
    change ENNReal.ofReal (1 / D) * ENNReal.ofReal D = 1
    rw [← ENNReal.ofReal_mul (by positivity), one_div, inv_mul_cancel₀ hD.ne', ENNReal.ofReal_one]
  let _ : IsProbabilityMeasure P := hP
  let _ : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr hP
  have hBeta (r a : ℝ) (hr : 0 < r) (ha : 0 < a) :
      r ^ (1 / q) * (1 / a) ^ (1 / q) = (r / a) ^ (1 / q) := by
    rw [← Real.mul_rpow hr.le (by positivity)]
    congr 1
    ring
  have hNorm (r : ℝ) (hr : 0 < r) (X : CellSys) (hx : 0 < A X) :
      scaleSys α (r ^ (1 / q)) (F X) = areaNormalization α q (r, X) := by
    change scaleSys α (r ^ (1 / q)) (scaleSys α ((1 / A X) ^ (1 / q)) X) = _
    rw [scaleSys_mul α (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos (by positivity) _),
      hBeta r (A X) hr hx]
    rfl
  have hFinv (b : ℝ) (hb : 0 < b) (X : CellSys) (hx : 0 < A X) :
      F (scaleSys α b X) = F X := by
    change scaleSys α ((1 / sysArea q (scaleSys α b X)) ^ (1 / q)) (scaleSys α b X) = _
    rw [sysArea_scaleSys α hb, scaleSys_mul α (Real.rpow_pos_of_pos (by positivity) _) hb]
    have he : 1 / (b ^ q * A X) = (b ^ q)⁻¹ * (1 / A X) := by
      field_simp
    rw [he, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (Real.rpow_nonneg hb.le _),
      ← Real.rpow_mul hb.le, show q * (1 / q) = 1 by field_simp, Real.rpow_one,
      mul_comm b⁻¹, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
    rfl
  have hRect (r : ℝ) (hr : 0 < r) (E : Set CellSys) (hE : MeasurableSet E) :
      N (F ⁻¹' E ∩ S r) = L E * ENNReal.ofReal (D * r ^ (-k)) := by
    let b := r ^ (1 / q)
    have hb : 0 < b := Real.rpow_pos_of_pos hr _
    have hbq : b ^ q = r := by
      dsimp [b]
      rw [← Real.rpow_mul hr.le, one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one]
    have hpre : (scaleSys α b) ⁻¹' (F ⁻¹' E ∩ S r) =ᵐ[N] F ⁻¹' E ∩ S 1 := by
      filter_upwards [hpos] with X hx
      apply propext
      change ((F (scaleSys α b X) ∈ E ∧ r < sysArea q (scaleSys α b X)) ↔
        F X ∈ E ∧ 1 < A X)
      rw [hFinv b hb X hx, sysArea_scaleSys α hb, hbq]
      have hiff : r < r * A X ↔ 1 < A X := by
        simpa using (mul_lt_mul_iff_right₀ hr : r * 1 < r * A X ↔ 1 < A X)
      rw [hiff]
    have hmul : ENNReal.ofReal (b ^ δ) * N (F ⁻¹' E ∩ S r) = N (F ⁻¹' E ∩ S 1) := by
      change (ENNReal.ofReal (b ^ δ) • N) (F ⁻¹' E ∩ S r) = _
      rw [← hscale b hb,
        Measure.map_apply (measurable_scaleSys α b) ((hF hE).inter (hS r)), measure_congr hpre]
    have hL : L E = ENNReal.ofReal (1 / D) * N (F ⁻¹' E ∩ S 1) := by
      rw [show L = P.map F from rfl, Measure.map_apply hF hE]
      change (ENNReal.ofReal (1 / D) • N.restrict (S 1)) (F ⁻¹' E) = _
      rw [Measure.smul_apply, Measure.restrict_apply (hF hE)]
      rfl
    have hpow : b ^ δ = r ^ k := by
      rw [← Real.rpow_mul hr.le]
      congr 1
      dsimp [k]
      ring
    rw [hL, ← hmul, hpow]
    have hcoef : ENNReal.ofReal (1 / D) * ENNReal.ofReal (r ^ k) *
        ENNReal.ofReal (D * r ^ (-k)) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        Real.rpow_neg hr.le]
      have he : 1 / D * r ^ k * (D * (r ^ k)⁻¹) = 1 := by
        field_simp [hD.ne', (Real.rpow_pos_of_pos hr k).ne']
      rw [he, ENNReal.ofReal_one]
    calc
      _ = 1 * N (F ⁻¹' E ∩ S r) := (one_mul _).symm
      _ = _ := by rw [← hcoef]; ac_rfl
  let R := Ioi (0 : ℝ)
  let U (r : ℝ) : Set R := Subtype.val ⁻¹' Ioi r
  let T (X : CellSys) : R := ⟨if 0 < A X then A X else 1, by split_ifs with h; exact h; exact one_pos⟩
  have hT : Measurable T := (hA.ite (hS 0) measurable_const).subtype_mk
  let rad (r : ℝ) := ENNReal.ofReal (D * k * r ^ (-1 - k))
  have hrad : Measurable rad := ((measurable_id.pow_const _).const_mul _).ennreal_ofReal
  let ν := (volume.restrict (Ioi 0)).withDensity rad
  let νR := ν.comap (Subtype.val : R → ℝ)
  have hEmb : MeasurableEmbedding (Subtype.val : R → ℝ) := MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hνR (r : ℝ) (hr : 0 < r) : νR (U r) = ENNReal.ofReal (D * r ^ (-k)) := by
    rw [hEmb.comap_apply, show Subtype.val '' U r = Ioi r by
      exact image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hr.trans hx⟩, rfl⟩)]
    change ν (Ioi r) = _
    rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hr.le)]
    exact lintegral_radial_tail hD hk hr
  let J := N.map (fun X => (F X, T X))
  have hJ (r : ℝ) (hr : 0 < r) (E : Set CellSys) (hE : MeasurableSet E) :
      J (E ×ˢ U r) = L E * νR (U r) := by
    rw [show J = N.map (fun X => (F X, T X)) from rfl,
      Measure.map_apply (hF.prodMk hT) (hE.prod (measurable_subtype_coe measurableSet_Ioi))]
    have hpre : (fun X => (F X, T X)) ⁻¹' (E ×ˢ U r) =ᵐ[N] F ⁻¹' E ∩ S r := by
      filter_upwards [hpos] with X hx
      have hx' : 0 < A X := hx
      simp [T, U, S, hx']
    rw [measure_congr hpre, hRect r hr E hE, hνR r hr]
  let seq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hseq (n : ℕ) : 0 < seq n := by dsimp [seq]; positivity
  have hcover : ⋃ n, U (seq n) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, U, mem_preimage, mem_Ioi]
    obtain ⟨n, hn⟩ := exists_nat_gt (x.1⁻¹)
    refine ⟨n, ?_⟩
    have hh : x.1⁻¹ < (n : ℝ) + 1 := by linarith
    simpa [seq, inv_inv] using
      (inv_lt_inv₀ (by positivity : 0 < (n : ℝ) + 1) (inv_pos.mpr x.2)).mpr hh
  have hmono : Monotone (fun n => U (seq n)) := by
    intro i j hij
    apply preimage_mono
    apply Ioi_subset_Ioi
    exact inv_anti₀ (by positivity : 0 < (i : ℝ) + 1) (by exact_mod_cast Nat.succ_le_succ hij)
  let C := range U
  have hC : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace R) := by
    change _ = (borel ℝ).comap Subtype.val
    rw [borel_eq_generateFrom_Ioi, MeasurableSpace.comap_generateFrom]
    congr 1
    ext s
    simp [C, U]
  have hπ : IsPiSystem C := by
    rintro s ⟨a, rfl⟩ t ⟨b, rfl⟩ _
    refine ⟨max a b, ?_⟩
    ext x
    simp [U, max_lt_iff]
  have hfss : νR.FiniteSpanningSetsIn C :=
    ⟨fun n => U (seq n), fun n => mem_range_self _, fun n => by rw [hνR _ (hseq n)]; simp, hcover⟩
  let _ : SigmaFinite νR := hfss.sigmaFinite
  have hJR : L.prod νR = J := by
    apply Measure.prod_eq_generateFrom generateFrom_measurableSet hC isPiSystem_measurableSet hπ
      L.toFiniteSpanningSetsIn hfss
    rintro E hE _ ⟨r, rfl⟩
    by_cases hr : 0 < r
    · exact hJ r hr E hE
    have hu : U r = univ := eq_univ_of_forall fun x => (le_of_not_gt hr).trans_lt x.2
    have hun : (⋃ n, E ×ˢ U (seq n)) = E ×ˢ univ := by rw [← prod_iUnion, hcover]
    rw [hu, ← Measure.prod_prod, ← hun,
      (show Monotone (fun n => E ×ˢ U (seq n)) from fun i j hij =>
        prod_mono_right (hmono hij)).measure_iUnion,
      (show Monotone (fun n => E ×ˢ U (seq n)) from fun i j hij =>
        prod_mono_right (hmono hij)).measure_iUnion]
    congr 1
    funext n
    rw [hJ _ (hseq n) E hE, Measure.prod_prod]
  let W (p : CellSys × R) := scaleSys α (p.2.1 ^ (1 / q)) p.1
  have hW : Measurable W :=
    (measurable_scaleSys_param α).comp
      (measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).pow_const _))
  have hWT : W ∘ (fun X => (F X, T X)) =ᵐ[N] id := by
    filter_upwards [hpos] with X hx
    change scaleSys α ((T X).1 ^ (1 / q)) (F X) = X
    have hx' : 0 < A X := hx
    rw [show (T X).1 = A X by simp [T, hx'], hNorm _ hx X hx]
    change scaleSys α ((A X / A X) ^ (1 / q)) X = X
    rw [div_self hx'.ne', Real.one_rpow, scaleSys_one]
  have hd : (L.prod νR).map W = N := by
    rw [hJR, show J = N.map (fun X => (F X, T X)) from rfl, Measure.map_map hW (hF.prodMk hT),
      Measure.map_congr hWT, Measure.map_id]
  have hνmap : νR.map Subtype.val = ν := by
    rw [hEmb.map_comap, Subtype.range_coe]
    change ν.restrict (Ioi 0) = ν
    rw [restrict_withDensity measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_self]
  let I := B.indicator (fun _ : CellSys => (1 : ℝ≥0∞))
  have hI : Measurable I := measurable_const.indicator hB
  have hinner (r : R) : (∫⁻ Y, I (W (Y, r)) ∂L) =
      (P.map (fun X => areaNormalization α q (r.1, X))) B := by
    have hMr : Measurable (fun X => areaNormalization α q (r.1, X)) :=
      (measurable_areaNormalization α q).comp measurable_prodMk_left
    have hWr : Measurable fun Y => I (W (Y, r)) := (hI.comp hW).comp measurable_prodMk_right
    rw [show L = P.map F from rfl, lintegral_map hWr hF, ← lintegral_indicator_one hB]
    rw [show (∫⁻ X, B.indicator 1 X ∂P.map (fun X => areaNormalization α q (r.1, X))) =
      ∫⁻ X, I (areaNormalization α q (r.1, X)) ∂P from lintegral_map hI hMr]
    apply lintegral_congr_ae
    filter_upwards [(Measure.smul_absolutelyContinuous (μ := N.restrict (S 1))).ae_le
      ((ae_restrict_mem (hS 1)).mono fun X hX => zero_lt_one.trans (show 1 < A X from hX))] with X hx
    exact congrArg I (hNorm r.1 r.2 X hx)
  let K (r : ℝ) := P.map (fun X => areaNormalization α q (r, X))
  have hKm : Measurable fun r : ℝ => K r B := by
    have hm : Measurable (fun p : ℝ × CellSys => I (areaNormalization α q p)) :=
      hI.comp (measurable_areaNormalization α q)
    have hmm := hm.lintegral_prod_right' (ν := P)
    convert hmm using 1
    funext r
    rw [← lintegral_indicator_one hB]
    exact lintegral_map hI ((measurable_areaNormalization α q).comp measurable_prodMk_left)
  change N B = ∫⁻ r in Ioi 0, K r B * rad r
  rw [← hd, ← lintegral_indicator_one hB]
  change (∫⁻ X, I X ∂(L.prod νR).map W) = _
  rw [lintegral_map hI hW]
  change (∫⁻ p, (I ∘ W) p ∂L.prod νR) = _
  rw [lintegral_prod_symm' _ (hI.comp hW)]
  change (∫⁻ r : R, ∫⁻ Y, I (W (Y, r)) ∂L ∂νR) = _
  simp_rw [hinner]
  change (∫⁻ r : R, K r.1 B ∂νR) = _
  rw [← lintegral_map hKm measurable_subtype_coe, hνmap, lintegral_withDensity_eq_lintegral_mul _ hrad hKm]
  exact lintegral_congr fun _ => mul_comm _ _

end GrowthFragmentationArea.N18
