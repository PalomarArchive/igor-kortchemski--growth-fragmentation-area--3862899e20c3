/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N10.Positivity
public import GrowthFragmentationArea.Nodes.N5b.AreaLaw
public import Mathlib.MeasureTheory.Function.EssSup

/-! # The lower endpoint of the area law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N10

open GrowthFragmentationMartingales

section Product

variable {ι : Type*} [Countable ι] {ρ : Measure ℝ≥0∞} [IsProbabilityMeasure ρ]

/-- The expected weighted sum equals the sum of the weights when the marks have mean one. -/
theorem lintegral_productSum (hmean : ∫⁻ x, x ∂ρ = 1) (g : ι → ℝ≥0∞) :
    (∫⁻ z : ι → ℝ≥0∞, ∑' i, g i * z i ∂Measure.infinitePi (fun _ => ρ)) = ∑' i, g i := by
  rw [lintegral_tsum (f := fun i (z : ι → ℝ≥0∞) => g i * z i)
    (fun i => (measurable_const.mul (measurable_pi_apply i)).aemeasurable)]
  apply tsum_congr
  intro i
  rw [lintegral_const_mul _ (measurable_pi_apply i)]
  have he := (measurePreserving_eval_infinitePi (fun _ : ι => ρ) i).lintegral_comp measurable_id
  change (∫⁻ z : ι → ℝ≥0∞, z i ∂Measure.infinitePi (fun _ => ρ)) = (∫⁻ x, x ∂ρ) at he
  rw [he, hmean, mul_one]

/-- A summable weighted sum can fall arbitrarily close to the sum of the weights
times any strict upper bound for the lower endpoint of the mark law. -/
theorem measure_productSum_lt_pos (hmean : ∫⁻ x, x ∂ρ = 1) (g : ι → ℝ≥0∞)
    (hg : (∑' i, g i) ≠ ⊤) {a b : ℝ≥0∞} (ha : 0 < ρ (Iio a))
    (hab : (∑' i, g i) * a < b) :
    0 < (Measure.infinitePi (fun _ : ι => ρ)) {z | (∑' i, g i * z i) < b} := by
  classical
  let L := (∑' i, g i) * a
  obtain ⟨d, hd, hdb⟩ : ∃ d : ℝ≥0∞, 0 < d ∧ L + d < b := by
    have hh : 0 < b - L := tsub_pos_iff_lt.mpr hab
    obtain ⟨d, hd, hds⟩ := exists_between hh
    exact ⟨d, hd, by
      rw [add_comm]
      apply lt_of_lt_of_le (ENNReal.add_lt_add_right (ne_of_lt (hab.trans_le le_top)) hds)
      exact tsub_add_cancel_of_le hab.le |>.le⟩
  obtain ⟨s, hs⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_tsum_compl_atTop_zero hg).eventually (Iio_mem_nhds hd))
  let T := (s : Set ι)ᶜ
  let P := Measure.infinitePi (fun _ : ι => ρ)
  let Y (z : ι → ℝ≥0∞) := ∑' i : T, g i * z i
  have hY : Measurable Y := Measurable.tsum fun i => measurable_const.mul (measurable_pi_apply i.1)
  have hEY : ∫⁻ z, Y z ∂P < d := by
    rw [← lintegral_map (f := fun z : T → ℝ≥0∞ => ∑' i : T, g i * z i)
      (Measurable.tsum fun i => measurable_const.mul (measurable_pi_apply i))
      (measurable_pi_iff.mpr fun i : T => measurable_pi_apply i.1),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => ρ) Subtype.val_injective,
      lintegral_productSum hmean]
    exact hs s le_rfl
  have htail : 0 < P (Y ⁻¹' Iio d) := by
    by_contra! hzero
    have hae : ∀ᵐ z ∂P, d ≤ Y z := by
      rw [ae_iff]
      rw [show {z | ¬d ≤ Y z} = Y ⁻¹' Iio d by ext z; exact not_le]
      exact nonpos_iff_eq_zero.mp hzero
    have hle := lintegral_mono_ae hae
    simp only [lintegral_const, measure_univ, mul_one] at hle
    exact (not_lt_of_ge hle) hEY
  let U : Set (↑(s : Set ι) → ℝ≥0∞) := (univ : Set ↑(s : Set ι)).pi (fun _ => Iio a)
  let X (z : ι → ℝ≥0∞) (i : (s : Set ι)) := z i
  have hU : MeasurableSet U := MeasurableSet.pi (to_countable _) fun _ _ => measurableSet_Iio
  have hx : 0 < P (X ⁻¹' U) := by
    rw [show X ⁻¹' U = (s : Set ι).pi (fun _ => Iio a) by
      ext z
      exact ⟨fun hz i hi => hz (⟨i, hi⟩ : ↑(s : Set ι)) (mem_univ _),
        fun hz i _ => hz i.1 i.2⟩]
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iio)]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => ha.ne')
  have hind : IndepFun X Y P := by
    have hi : iIndepFun (fun (i : ι) (z : ι → ℝ≥0∞) => z i) P :=
      iIndepFun_infinitePi (P := fun _ : ι => ρ) (X := fun _ x => x) (fun _ => measurable_id)
    exact (hi.indepFun_set (s : Set ι) T disjoint_compl_right
      (fun i => measurable_pi_apply i)).comp measurable_id
      (Measurable.tsum fun i : T => measurable_const.mul (measurable_pi_apply i))
  refine lt_of_lt_of_le ?_ (measure_mono (s := X ⁻¹' U ∩ Y ⁻¹' Iio d) ?_)
  · rw [hind.measure_inter_preimage_eq_mul U (Iio d) hU measurableSet_Iio]
    exact ENNReal.mul_pos hx.ne' htail.ne'
  · intro z hz
    rw [Set.mem_ofPred_eq, ← ENNReal.sum_add_tsum_compl s (fun i => g i * z i)]
    have hbnd : (∑ i ∈ s, g i * z i) ≤ L := by
      calc
        _ ≤ ∑ i ∈ s, g i * a := Finset.sum_le_sum fun i hi =>
          mul_le_mul' le_rfl (show z i < a from hz.1 (⟨i, hi⟩ : ↑(s : Set ι)) (mem_univ _)).le
        _ = (∑ i ∈ s, g i) * a := (Finset.sum_mul ..).symm
        _ ≤ L := mul_le_mul' (ENNReal.sum_le_tsum s) le_rfl
    exact (add_le_add hbnd (show Y z < d from hz.2).le).trans_lt hdb

end Product

/-- The sum of the ranked Eve weights equals the jump-power sum of the driver. -/
theorem ae_sum_birthW_eq_driverJumpPowerSum {c : Characteristics} {ωm ωp α : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    ∀ᵐ w ∂μ, (∑' j, N5b.birthW α ωm (ξ w) (ζ w) j) =
      N5.driverJumpPowerSum ωm (ξ w []) (ζ w []) ⊤ := by
  have hroot : c.IsRoot ωm := ⟨h.pos.le, h.kappa_lower⟩
  simpa only [N5b.birthW, ENNReal.rpow_one, one_mul, N5b.birthWeight_eq_ofReal_eveWeight h.pos]
    using N19.ae_sum_daughter_birthWeight_rpow hξ hroot h.isAdmissible.1 α (r := 1) zero_lt_one

/-- The intrinsic area has positive probability of lying below any positive threshold. -/
theorem measure_genLimit_lt_pos {c : Characteristics} {ωm ωp α : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) {b : ℝ≥0∞} (hb : 0 < b) :
    0 < (μ.map (fun w => genLimit α 1 (ξ w) (ζ w) ωm)) (Iio b) := by
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let G (w : Ω) := genLimit α 1 (ξ w) (ζ w) ωm
  let ρ := μ.map G
  let : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  let P := Measure.infinitePi (fun _ : ℕ => ρ)
  -- The lower endpoint is finite because the area has mean one.
  let m := essInf id ρ
  have hmean : ∫⁻ x, x ∂ρ = 1 := by
    change (∫⁻ x, id x ∂μ.map G) = 1
    rw [lintegral_map measurable_id (measurable_genLimit_one hξ)]
    exact h.lintegral_genLimit hξ
  have hm : ∀ᵐ x ∂ρ, m ≤ x := ae_essInf_le (by isBoundedDefault)
  have hm1 : m ≤ 1 := by
    have hh := lintegral_mono_ae hm
    simpa [hmean] using hh
  have hpos (a : ℝ≥0∞) (ha : m < a) : 0 < ρ (Iio a) := by
    by_contra! hn
    have hae : ∀ᵐ x ∂ρ, a ≤ id x := by
      rw [ae_iff]
      rw [show {x | ¬a ≤ id x} = Iio a by ext x; exact not_le]
      exact nonpos_iff_eq_zero.mp hn
    exact ha.not_ge (le_essInf_of_ae_le a hae)
  suffices m = 0 by exact hpos b (this ▸ hb)
  by_contra hm0
  -- On the subunit-weight event, the smoothing sum can fall strictly below the endpoint.
  let g (w : Ω) := N5b.birthW α ωm (ξ w) (ζ w)
  let F (p : Ω × (ℕ → ℝ≥0∞)) := N5b.smoothSum α ωm (ξ p.1) (ζ p.1) p.2
  have hF : Measurable F := N5b.measurable_smoothSum hξ h.pos α
  have hweights := ae_sum_birthW_eq_driverJumpPowerSum (α := α) h hξ
  have hlt : 0 < μ {w | (∑' j, g w j) < 1} := by
    have he : {w | (∑' j, g w j) < 1} =ᵐ[μ]
        {w | N5.driverJumpPowerSum ωm (ξ w []) (ζ w []) ⊤ < 1} :=
      hweights.mono fun w hw => by simp only [Set.mem_ofPred_eq, g, hw]
    rw [measure_congr he]
    exact measure_driverJumpPowerSum_lt_one_pos α h hξ
  have hzero : (μ.prod P) (F ⁻¹' Iio m) = 0 := by
    rw [← Measure.map_apply hF measurableSet_Iio]
    have he : (μ.prod P).map F = ρ := by
      simpa only [ρ, G, P, F, N5b.smoothSum, N5b.birthW, eveWeight] using h.map_genLimit_smoothing hξ
    rw [he]
    have he := ae_iff.mp hm
    rw [show {x | ¬m ≤ x} = Iio m by ext x; exact not_le] at he
    exact he
  rw [Measure.prod_apply (hF measurableSet_Iio), lintegral_eq_zero_iff'] at hzero
  · have hnot : ¬ ∀ᵐ w ∂μ, ¬ (∑' j, g w j) < 1 := by
      rw [ae_iff]
      simpa only [not_not] using hlt.ne'
    apply hnot
    filter_upwards [hzero] with w hw
    intro hs
    let s := ∑' j, g w j
    have hmfin : m ≠ ⊤ := (hm1.trans_lt ENNReal.one_lt_top).ne
    obtain ⟨a, hma, hsa⟩ : ∃ a : ℝ≥0∞, m < a ∧ s * a < m := by
      have hsm : s * m < m := by
        simpa only [one_mul] using ENNReal.mul_lt_mul_left hm0 hmfin hs
      have hc : Continuous (fun a : ℝ≥0∞ => s * a) :=
        ENNReal.continuous_const_mul hs.ne_top
      have hh := (hc.continuousAt (x := m)).eventually_lt continuousAt_const hsm
      let : (𝓝[>] m).NeBot := nhdsGT_neBot_of_exists_gt ⟨⊤, lt_top_iff_ne_top.mpr hmfin⟩
      exact ((eventually_nhdsWithin_of_eventually_nhds hh : ∀ᶠ a in 𝓝[>] m, s * a < m).and
        (self_mem_nhdsWithin : ∀ᶠ a in 𝓝[>] m, a ∈ Ioi m)).exists.imp
        (fun _ ha => ⟨ha.2, ha.1⟩)
    exact (measure_productSum_lt_pos hmean (g w) hs.ne_top (hpos a hma) hsa).ne' hw
  · exact (measurable_measure_prodMk_left (hF measurableSet_Iio)).aemeasurable

end GrowthFragmentationArea.N10
