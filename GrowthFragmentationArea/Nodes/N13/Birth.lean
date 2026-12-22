/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N13.Conditional
public import GrowthFragmentationArea.Nodes.N15.Drift
public import GrowthFragmentationArea.Nodes.N15.Scaling
public import GrowthFragmentationMartingales.Proofs.S42.FiniteCellSuprema
public import GrowthFragmentationMartingales.Proofs.P41.GenHistory

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N13

open GrowthFragmentationMartingales
open PlanarMapsGrowthFragmentations (CadlagPath)
open N6 N20 N26

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private theorem eq_of_rightContinuous_evalRat {f g : Path}
    (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    (h : CadlagPath.evalRat f = CadlagPath.evalRat g) : f = g := by
  funext t
  let R : Set ℝ≥0 := range fun q : ℚ => Real.toNNReal q
  have hne : (𝓝[>] t ⊓ 𝓟 R).NeBot := by
    refine inf_principal_neBot_iff.mpr fun U hU => ?_
    obtain ⟨v, htv, hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
    obtain ⟨q, _, hq, hq'⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).mp htv
    exact ⟨_, hv ⟨hq, hq'⟩, q, rfl⟩
  have hf' := (hf t).tendsto.mono_left (inf_le_left (b := 𝓟 R))
  have hg' := (hg t).tendsto.mono_left (inf_le_left (b := 𝓟 R))
  refine tendsto_nhds_unique hf' (hg'.congr' ?_)
  filter_upwards [mem_inf_of_right (mem_principal_self R)] with s hs
  obtain ⟨q, rfl⟩ := hs
  exact (congrFun h q).symm

private theorem measurable_convertedJump {S : Type*} [MeasurableSpace S]
    {X : S → Path} (hX : ∀ t, Measurable fun w => X w t)
    (hRight : ∀ w, IsRightContinuous (X w))
    (hRealize : ∀ w, ∃ z y l, IsCadlag y ∧ X w = cellProcess α z y l) (j : ℕ) :
    Measurable fun w => negJumpSize (toCPath (X w)).val j := by
  classical
  have hcad : MeasurableSet {w | IsCadlag (X w)} := by
    let E : CadlagPath ℝ → ℚ → ℝ := fun f => CadlagPath.evalRat f
    have hm : Measurable (fun w => CadlagPath.evalRat (X w)) :=
      measurable_pi_iff.mpr fun q => hX (Real.toNNReal q)
    convert hm (CadlagPath.measurableEmbedding_evalRat (E := ℝ)).measurableSet_range using 1
    ext w
    change IsCadlag (X w) ↔ CadlagPath.evalRat (X w) ∈ range E
    constructor
    · intro hw
      exact ⟨⟨X w, hw⟩, rfl⟩
    · rintro ⟨f, hf⟩
      rw [eq_of_rightContinuous_evalRat (hRight w) f.isCadlag.isRightContinuous hf.symm]
      exact f.isCadlag
  have hr := (N21.measurable_ranked_birth_of_cell_history hX hRealize j).2
  have hm : Measurable (fun w => if IsCadlag (X w) then negJumpSize (X w) j
      else negJumpSize (fun _ => 0) j) := hr.ite hcad measurable_const
  convert hm using 1
  funext w
  by_cases hw : IsCadlag (X w) <;> simp [toCPath, hw]

theorem measurable_birthMasses_generation (hξ : IsCellDriving c ξ ζ μ) (α : ℝ) (n : ℕ) :
    Measurable[genFiltration α 1 ξ ζ n]
      (fun w => birthMasses n (cellSys α 1 (ξ w) (ζ w))) := by
  have hdrivers (w : Ω) (u : Ulam) : IsCadlag (ξ w u) := (hξ.isDriver u).cadlag w
  let m := genFiltration α 1 ξ ζ n
  have hcoord (p : {u : Ulam // u.length = n} × ℕ) : Measurable[m]
      (fun w => birthMasses n (cellSys α 1 (ξ w) (ζ w)) p) := by
    let X (w : Ω) := cell α 1 (ξ w) (ζ w) p.1.val
    have hX (t : ℝ≥0) : Measurable[m] (fun w => X w t) :=
      @N21.measurable_cell_eval_generation Ω mΩ α 1 ξ ζ n p.1.val p.1.property.le t
    have hreal (w : Ω) : ∃ z y l, IsCadlag y ∧ X w = cellProcess α z y l := by
      refine ⟨initialSize α 1 (ξ w) (ζ w) p.1.val, ξ w p.1.val, ζ w p.1.val,
        hdrivers w p.1.val, ?_⟩
      unfold X
      cases p.1.val <;> rfl
    exact @measurable_convertedJump α Ω m X hX
      (fun w => N28.isRightContinuous_cell_all (hdrivers w) p.1.val)
      hreal p.2
  let : MeasurableSpace Ω := m
  exact measurable_pi_iff.mpr hcoord

/-- Passing from a parent and jump rank to the corresponding daughter. -/
def daughterIndex (n : ℕ) : ({u : Ulam // u.length = n} × ℕ) ≃ {u : Ulam // u.length = n + 1} where
  toFun p := ⟨p.2 :: p.1.val, congrArg Nat.succ p.1.property⟩
  invFun u := match u with
    | ⟨[], h⟩ => nomatch h
    | ⟨j :: v, h⟩ => (⟨v, Nat.succ.inj h⟩, j)
  left_inv := by rintro ⟨⟨v, hv⟩, j⟩; rfl
  right_inv := by
    rintro ⟨_ | ⟨j, v⟩, h⟩
    · cases h
    · rfl

theorem ae_birthMasses_eq_initialSize (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (α : ℝ) (n : ℕ) :
    ∀ᵐ w ∂μ, ∀ p, birthMasses n (cellSys α 1 (ξ w) (ζ w)) p =
      initialSize α 1 (ξ w) (ζ w) (daughterIndex n p).val := by
  filter_upwards [h.ae_cell_cadlag hξ α] with w hw p
  simp only [birthMasses, cellSys, toCPath_eq_of_cadlag (hw p.1.val)]
  rfl

private theorem summable_of_tsum_sizeWeight_lt_top {ι : Type*} {x : ι → ℝ} {q : ℝ}
    (hq : 0 < q) (hx : ∀ i, 0 ≤ x i) (hfin : (∑' i, N19.sizeWeight q (x i)) < ⊤) :
    Summable fun i => x i ^ q := by
  have he (i : ι) : N19.sizeWeight q (x i) = ENNReal.ofReal (x i ^ q) := by
    rcases (hx i).eq_or_lt with hz | hz
    · simp [N19.sizeWeight, ← hz, Real.zero_rpow hq.ne']
    · simp [N19.sizeWeight, hz]
  simp_rw [he] at hfin
  have hs := (ENNReal.tsum_coe_ne_top_iff_summable_coe
    (f := fun i => Real.toNNReal (x i ^ q))).mp hfin.ne
  simpa only [Real.coe_toNNReal _ (Real.rpow_nonneg (hx _) _)] using hs

theorem ae_summable_birthPowers (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (α : ℝ) (n : ℕ) :
    ∀ᵐ w ∂μ, Summable (fun p => birthMasses n (cellSys α 1 (ξ w) (ζ w)) p ^ ωm) := by
  have hroot : c.IsRoot ωm := ⟨h.pos.le, h.kappa_lower⟩
  have hneg : c.levy (Iio 0) ≠ 0 := h.levy_Iio.trans_ne ENNReal.top_ne_zero
  have hint := N19.lintegral_genSum hξ hroot hneg (x := 1) zero_lt_one α (n + 1)
  have hfin := ae_lt_top (measurable_genSum hξ α 1 ωm (n + 1))
    (hint.trans_ne ENNReal.ofReal_ne_top)
  filter_upwards [hfin, N19.ae_genSum_eq_genBirthSum hξ α 1 ωm (n + 1),
    ae_birthMasses_eq_initialSize h hξ α n] with w hw he hb
  let x (u : {u : Ulam // u.length = n + 1}) := initialSize α 1 (ξ w) (ζ w) u.val
  have hx : ∀ u, 0 ≤ x u := fun u => initialSize_nonneg zero_le_one (ξ w) (ζ w) u.val
  rw [he] at hw
  have hsum : (∑' u, N19.sizeWeight ωm (x u)) < ⊤ := hw
  have hs := summable_of_tsum_sizeWeight_lt_top h.pos hx hsum
  have heq : (fun p => birthMasses n (cellSys α 1 (ξ w) (ζ w)) p ^ ωm) =
      (fun u => x u ^ ωm) ∘ daughterIndex n := funext fun p =>
    congrArg (fun z : ℝ => z ^ ωm) (hb p)
  rw [heq]
  exact (daughterIndex n).summable_iff.mpr hs

end GrowthFragmentationArea.N13
