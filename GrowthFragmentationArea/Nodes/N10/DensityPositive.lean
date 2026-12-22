/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N10.SmallArea
public import GrowthFragmentationArea.Nodes.N5bDecay

/-! # Positivity of the density from the smoothing transform and positivity on a tail -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N10

open GrowthFragmentationMartingales

private theorem productSum_interval_lower {ρ : Measure ℝ≥0∞} [IsProbabilityMeasure ρ]
    (hmean : ∫⁻ x, x ∂ρ = 1) (hρtop : ρ {⊤} = 0)
    (hsmall : ∀ b : ℝ≥0∞, 0 < b → 0 < ρ (Iio b))
    {a : ℝ → ℝ} (ha : ContinuousOn a (Ioi 0))
    (hρ : ρ.map ENNReal.toReal = volume.withDensity (fun x => ENNReal.ofReal (a x)))
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) (htail : ∀ x ≥ R, 0 < a x)
    (g : ℕ → ℝ≥0∞) (hg : (∑' i, g i) ≠ ⊤)
    (j : ℕ) (hj : 0 < (g j).toReal) (hj' : (g j).toReal < r / (2 * R)) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℝ, 0 < d → d ≤ 1 →
      ENNReal.ofReal B * ENNReal.ofReal d ≤
        (Measure.infinitePi (fun _ : ℕ => ρ))
          {z | (∑' i, g i * z i).toReal ∈ Ioo r (r + d)} := by
  classical
  let P := Measure.infinitePi (fun _ : ℕ => ρ)
  let s : Finset ℕ := {j}
  let T := (s : Set ℕ)ᶜ
  let Y (z : ℕ → ℝ≥0∞) := ∑' i : T, g i * z i
  let X (z : ℕ → ℝ≥0∞) := (z j).toReal
  let w := (g j).toReal
  have hw : 0 < w := hj
  have hY : Measurable Y := Measurable.tsum fun i => measurable_const.mul (measurable_pi_apply i.1)
  have hX : Measurable X := ENNReal.measurable_toReal.comp (measurable_pi_apply j)
  have hEY : ∫⁻ z, Y z ∂P = ∑' i : T, g i := by
    rw [← lintegral_map (f := fun z : T → ℝ≥0∞ => ∑' i : T, g i * z i)
      (Measurable.tsum fun i => measurable_const.mul (measurable_pi_apply i))
      (measurable_pi_iff.mpr fun i : T => measurable_pi_apply i.1),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ρ) Subtype.val_injective,
      lintegral_productSum hmean]
  have hT : (∑' i : T, g i) ≠ ⊤ :=
    ((ENNReal.tsum_comp_le_tsum_of_injective (f := (Subtype.val : T → ℕ)) Subtype.val_injective g).trans_lt hg.lt_top).ne
  have hYfin : ∀ᵐ z ∂P, Y z < ⊤ := ae_lt_top hY (hEY.trans_ne hT)
  let sum (z : T → ℝ≥0∞) := ∑' i : T, g i * z i
  have hm : Measurable sum := Measurable.tsum fun i => measurable_const.mul (measurable_pi_apply i)
  have hmapY : P.map Y = (Measure.infinitePi (fun _ : T => ρ)).map
      (fun z : T → ℝ≥0∞ => ∑' i : T, g i * z i) := by
    let restrict (z : ℕ → ℝ≥0∞) (i : T) := z i.1
    have hrest : Measurable restrict := measurable_pi_iff.mpr fun i : T => measurable_pi_apply i.1
    change P.map (sum ∘ restrict) = _
    rw [← Measure.map_map hm hrest]
    congr 1
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ρ)
      (f := Subtype.val) Subtype.val_injective
  let D := Iio (ENNReal.ofReal (r / 2))
  have hD : 0 < P.map Y D := by
    rw [hmapY, Measure.map_apply hm (show MeasurableSet D from measurableSet_Iio)]
    have hb : 0 < ENNReal.ofReal (r / 2) := ENNReal.ofReal_pos.mpr (by positivity)
    have hc : Continuous (fun x : ℝ≥0∞ => (∑' i : T, g i) * x) :=
      ENNReal.continuous_const_mul hT
    have hh := (hc.continuousAt (x := 0)).eventually_lt continuousAt_const
      (show (∑' i : T, g i) * 0 < ENNReal.ofReal (r / 2) by simpa using hb)
    obtain ⟨b, hb', hb''⟩ := ((eventually_nhdsWithin_of_eventually_nhds hh :
      ∀ᶠ x in 𝓝[>] (0 : ℝ≥0∞), (∑' i : T, g i) * x < ENNReal.ofReal (r / 2)).and
      self_mem_nhdsWithin).exists
    exact measure_productSum_lt_pos hmean (fun i : T => g i) hT (hsmall b hb'') hb'
  have hind : IndepFun Y X P := by
    have hi : iIndepFun (fun (i : ℕ) (z : ℕ → ℝ≥0∞) => z i) P :=
      iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ x => x) (fun _ => measurable_id)
    exact ((hi.indepFun_set (s : Set ℕ) T disjoint_compl_right
      (fun i => measurable_pi_apply i)).comp
      (ENNReal.measurable_toReal.comp (measurable_pi_apply (⟨j, by simp [s]⟩ : ↑(s : Set ℕ))))
      (Measurable.tsum fun i : T => measurable_const.mul (measurable_pi_apply i))).symm
  have hmapX : P.map X = ρ.map ENNReal.toReal := by
    rw [show X = ENNReal.toReal ∘ (fun z : ℕ → ℝ≥0∞ => z j) from rfl,
      ← Measure.map_map ENNReal.measurable_toReal (measurable_pi_apply j), Measure.infinitePi_map_eval]
  have hsplit : ∀ᵐ z ∂P, (∑' i, g i * z i).toReal = w * X z + (Y z).toReal := by
    filter_upwards [hYfin, N5b.ae_eval_lt_top hρtop j] with z hz hzj
    have hgfin : g j ≠ ⊤ := ((ENNReal.le_tsum j).trans_lt hg.lt_top).ne
    rw [← ENNReal.sum_add_tsum_compl s (fun i => g i * z i)]
    simp only [s, Finset.sum_singleton]
    exact (ENNReal.toReal_add (ENNReal.mul_ne_top hgfin hzj.ne) hz.ne).trans (by
      rw [ENNReal.toReal_mul])
  -- The translated and rescaled intervals lie in a fixed compact subset of the positive tail.
  let K := Icc (r / (2 * w)) ((r + 1) / w)
  have hKR : ∀ x ∈ K, R ≤ x := by
    intro x hx
    have h := (lt_div_iff₀ (show 0 < 2 * R by positivity)).mp hj'
    exact ((le_div_iff₀ (show 0 < 2 * w by positivity)).mpr (by nlinarith)).trans hx.1
  have hK0 : K ⊆ Ioi 0 := fun x hx => hR.trans_le (hKR x hx)
  have hKn : K.Nonempty := nonempty_Icc.mpr (by
    rw [show r / (2 * w) = (r / 2) / w by ring]
    exact div_le_div_of_nonneg_right (by linarith) hw.le)
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hKn (ha.mono hK0)
  have hminpos := htail x₀ (hKR x₀ hx₀)
  refine ⟨(P.map Y D).toReal * (a x₀ / w), mul_pos
    ((ENNReal.toReal_pos_iff).mpr ⟨hD, measure_lt_top _ _⟩) (div_pos hminpos hw), ?_⟩
  intro d hd hd1
  let E := {p : ℝ≥0∞ × ℝ | w * p.2 + p.1.toReal ∈ Ioo r (r + d)}
  have hE : MeasurableSet E :=
    ((measurable_snd.const_mul w).add (ENNReal.measurable_toReal.comp measurable_fst)) measurableSet_Ioo
  have hEq : P {z | (∑' i, g i * z i).toReal ∈ Ioo r (r + d)} =
      ((P.map Y).prod (P.map X)) E := by
    rw [← hind.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable,
      Measure.map_apply (hY.prodMk hX) hE]
    apply measure_congr
    filter_upwards [hsplit] with z hz
    change ((∑' i, g i * z i).toReal ∈ Ioo r (r + d)) =
      (w * X z + (Y z).toReal ∈ Ioo r (r + d))
    rw [hz]
  rw [hEq, Measure.prod_apply hE]
  have hlocal (y : ℝ≥0∞) (hy : y ∈ D) :
      ENNReal.ofReal (a x₀ / w * d) ≤ (P.map X) (Prod.mk y ⁻¹' E) := by
    have hy' : y.toReal < r / 2 :=
      ENNReal.toReal_lt_of_lt_ofReal hy
    let l := (r - y.toReal) / w
    let u := (r + d - y.toReal) / w
    have hJ : Ioo l u ⊆ K := by
      intro x hx
      have hl : r / (2 * w) ≤ l := by
        rw [show r / (2 * w) = (r / 2) / w by ring]
        exact div_le_div_of_nonneg_right (by linarith) hw.le
      have hu : u ≤ (r + 1) / w :=
        div_le_div_of_nonneg_right (by linarith [ENNReal.toReal_nonneg (a := y)]) hw.le
      exact ⟨hl.trans hx.1.le, hx.2.le.trans hu⟩
    have hpre : Prod.mk y ⁻¹' E = Ioo l u := by
      ext x
      simp only [E, l, u, mem_preimage, mem_ofPred_eq, mem_Ioo, div_lt_iff₀ hw, lt_div_iff₀ hw]
      constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
    rw [hmapX, hρ, hpre, withDensity_apply _ measurableSet_Ioo]
    calc
      _ = ENNReal.ofReal (a x₀) * volume (Ioo l u) := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul hminpos.le]
        congr 1
        dsimp [l, u]
        ring
      _ = ∫⁻ _ in Ioo l u, ENNReal.ofReal (a x₀) := by rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo fun x hx =>
        ENNReal.ofReal_le_ofReal (hmin (hJ hx))
  calc
    ENNReal.ofReal _ * ENNReal.ofReal d =
        (∫⁻ _ in D, ENNReal.ofReal (a x₀ / w * d) ∂P.map Y) := by
      rw [setLIntegral_const, ENNReal.ofReal_mul (ENNReal.toReal_nonneg (a := P.map Y D)),
        ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_mul (div_nonneg hminpos.le hw.le)]
      ac_rfl
    _ ≤ ∫⁻ y in D, (P.map X) (Prod.mk y ⁻¹' E) ∂P.map Y :=
      setLIntegral_mono' measurableSet_Iio hlocal
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

/-- Positivity far out in the tail propagates to every positive argument. -/
theorem areaDensity_pos_of_tail {c : Characteristics} {ωm ωp α : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ)
    {R : ℝ} (hR : 0 < R) (htail : ∀ x ≥ R, 0 < areaDensity α ωm μ ξ ζ x)
    (r : ℝ) (hr : 0 < r) : 0 < areaDensity α ωm μ ξ ζ r := by
  classical
  let : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let G (w : Ω) := genLimit α 1 (ξ w) (ζ w) ωm
  let ρ := μ.map G
  let : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
  let P := Measure.infinitePi (fun _ : ℕ => ρ)
  let g (w : Ω) := N5b.birthW α ωm (ξ w) (ζ w)
  let F (p : Ω × (ℕ → ℝ≥0∞)) := N5b.smoothSum α ωm (ξ p.1) (ζ p.1) p.2
  let a := areaDensity α ωm μ ξ ζ
  have h11 := theorem1_1_proof c ωm ωp α h Ω μ ξ ζ hξ
  have ha : ContinuousOn a (Ioi 0) := h11.2.2.2.1.continuousOn
  have hρ : ρ.map ENNReal.toReal = volume.withDensity (fun x => ENNReal.ofReal (a x)) :=
    (N5b.areaLaw_eq_map_genLimit_toReal hξ).symm.trans h11.2.1
  have hρtop : ρ {⊤} = 0 := by
    rw [show ρ = μ.map G from rfl, Measure.map_apply (measurable_genLimit_one hξ)
      (measurableSet_singleton _)]
    have he := ae_iff.mp (h.ae_genLimit_lt_top (α := α) hξ)
    rwa [show {w | ¬G w < ⊤} = G ⁻¹' {⊤} by ext w; simp] at he
  have hmean : ∫⁻ x, x ∂ρ = 1 := by
    change (∫⁻ x, id x ∂μ.map G) = 1
    rw [lintegral_map measurable_id (measurable_genLimit_one hξ)]
    exact h.lintegral_genLimit hξ
  have hF : Measurable (fun p => (F p).toReal) :=
    ENNReal.measurable_toReal.comp (N5b.measurable_smoothSum hξ h.pos α)
  have hweight : ∀ᵐ w ∂μ, (∑' j, g w j) ≠ ⊤ := by
    have hroot : c.IsRoot ωm := ⟨h.pos.le, h.kappa_lower⟩
    have he := ae_sum_birthW_eq_driverJumpPowerSum (α := α) h hξ
    have hi : (∫⁻ w, ∑' j, g w j ∂μ) = 1 := (lintegral_congr_ae he).trans
      (N5.lintegral_driverJumpPowerSum_top (hξ.isDriver []) hroot h.isAdmissible.1)
    exact (ae_lt_top (Measurable.tsum fun j => N5b.measurable_birthW hξ h.pos α j)
      (hi.trans_ne ENNReal.one_ne_top)).mono fun _ hw => hw.ne
  let d (n : ℕ) := 1 / (n + 1 : ℝ)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hd1 (n : ℕ) : d n ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    simp
  let E (n : ℕ) := (fun p => (F p).toReal) ⁻¹' Ioo r (r + d n)
  have hE (n : ℕ) : MeasurableSet (E n) := hF measurableSet_Ioo
  let M (n : ℕ) (w : Ω) := P (Prod.mk w ⁻¹' E n)
  have hM (n : ℕ) : Measurable (M n) := measurable_measure_prodMk_left (hE n)
  -- Extract a uniform lower bound on a set of weights of positive measure.
  let H (k : ℕ) := {w | ∀ n : ℕ, ENNReal.ofReal (d k) * ENNReal.ofReal (d n) ≤ M n w}
  have hH (k : ℕ) : MeasurableSet (H k) := by
    rw [show H k = ⋂ n : ℕ, {w | ENNReal.ofReal (d k) * ENNReal.ofReal (d n) ≤ M n w} by
      ext w; simp [H]]
    exact MeasurableSet.iInter fun n => measurableSet_le measurable_const (hM n)
  have hcover : ∀ᵐ w ∂μ, w ∈ ⋃ k, H k := by
    filter_upwards [hweight, h.ae_negJumpSize_pos (α := α) hξ] with w hw hp
    have ht := (ENNReal.summable_toReal hw).tendsto_atTop_zero
    obtain ⟨j, hj⟩ := (ht.eventually (Iio_mem_nhds (div_pos hr (by positivity : 0 < 2 * R)))).exists
    have hj0 : 0 < (g w j).toReal := by
      dsimp [g, N5b.birthW, eveWeight]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (hp j).le _)]
      exact Real.rpow_pos_of_pos (hp j) _
    obtain ⟨B, hB, hbound⟩ := productSum_interval_lower hmean hρtop
      (fun b hb => measure_genLimit_lt_pos (α := α) h hξ hb) ha hρ hR hr htail
      (g w) hw j hj0 hj
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hB
    refine mem_iUnion.mpr ⟨k, fun n => ?_⟩
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hk.le) le_rfl).trans (hbound _ (hd n) (hd1 n))
  have hmass : μ (⋃ k, H k) ≠ 0 := by
    have he : (⋃ k, H k) =ᵐ[μ] (univ : Set Ω) := hcover.mono fun w hw => by simp [hw]
    rw [measure_congr he, measure_univ]
    exact one_ne_zero
  obtain ⟨k, hk⟩ := exists_measure_pos_of_not_measure_iUnion_null hmass
  let L := d k * (μ (H k)).toReal
  have hL : 0 < L := mul_pos (hd k) (ENNReal.toReal_pos_iff.mpr ⟨hk, measure_lt_top _ _⟩)
  have hlower (n : ℕ) : ENNReal.ofReal L * ENNReal.ofReal (d n) ≤
      areaLaw α ωm μ ξ ζ (Ioo r (r + d n)) := by
    rw [N5b.areaLaw_eq_map_smoothSum h hξ, Measure.map_apply hF measurableSet_Ioo,
      Measure.prod_apply (hE n)]
    calc
      _ = ∫⁻ _ in H k, ENNReal.ofReal (d k) * ENNReal.ofReal (d n) ∂μ := by
        rw [setLIntegral_const, show ENNReal.ofReal L = ENNReal.ofReal (d k) * μ (H k) by
          rw [ENNReal.ofReal_mul (hd k).le, ENNReal.ofReal_toReal (measure_ne_top _ _)]]
        ac_rfl
      _ ≤ ∫⁻ w in H k, M n w ∂μ := setLIntegral_mono' (hH k) fun _ hw => hw n
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  by_contra! hzero
  have hlim := (ha r hr).eventually (Iio_mem_nhds (show a r < L / 2 by linarith))
  obtain ⟨ε, hε, hloc⟩ := Metric.mem_nhdsWithin_iff.mp hlim
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hupper : areaLaw α ωm μ ξ ζ (Ioo r (r + d n)) ≤
      ENNReal.ofReal (L / 2) * ENNReal.ofReal (d n) := by
    rw [h11.2.1, withDensity_apply _ measurableSet_Ioo, ← show volume (Ioo r (r + d n)) =
      ENNReal.ofReal (d n) by rw [Real.volume_Ioo]; congr 1; ring, ← setLIntegral_const]
    apply setLIntegral_mono' measurableSet_Ioo
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    apply le_of_lt (hloc ⟨?_, hr.trans hx.1⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
    change d n < ε at hn
    linarith [hx.2]
  have hbad := (hlower n).trans hupper
  rw [← ENNReal.ofReal_mul hL.le, ← ENNReal.ofReal_mul (by positivity)] at hbad
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbad
  nlinarith [hd n]

end GrowthFragmentationArea.N10
