/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N2Area
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.ProductMeasure

/-!
# Node N5b: smoothing inequality for the characteristic function of the area

This module derives the two-weight smoothing inequality for the characteristic function of the
intrinsic area from the smoothing transform of node N2 (`map_genLimit_smoothing`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

private lemma n5b_negJump_nonneg (f : Path) (s : ℝ≥0) : 0 ≤ negJump f s := by
  unfold negJump
  split_ifs with h
  · exact sub_nonneg.mpr h.2.le
  · exact le_rfl

private lemma n5b_negJumpSize_nonneg (f : Path) (j : ℕ) : 0 ≤ negJumpSize f j := by
  unfold negJumpSize
  split_ifs
  · exact n5b_negJump_nonneg _ _
  · exact le_rfl

/-- The `j`-th birth weight `γ_j = |Δ_j|^{ω₋}` of the Eve cell. -/
noncomputable def eveWeight (α ωm : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (j : ℕ) : ℝ :=
  negJumpSize (cell α 1 y l []) j ^ ωm

lemma eveWeight_nonneg (α ωm : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (j : ℕ) :
    0 ≤ eveWeight α ωm y l j :=
  Real.rpow_nonneg (n5b_negJumpSize_nonneg _ _) _

omit [MeasurableSpace Ω] in
/-- The dependency's daughter birth weight equals the Eve weight embedded in `ℝ≥0∞`. -/
lemma N5b.birthWeight_eq_ofReal_eveWeight (hωm : 0 < ωm) (ω : Ω) (j : ℕ) :
    N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 ωm ω [j] =
      ENNReal.ofReal (eveWeight α ωm (ξ ω) (ζ ω) j) := by
  unfold N19.birthWeight N19.sizeWeight N6.initialSize eveWeight
  by_cases hz : 0 < negJumpSize (cell α 1 (ξ ω) (ζ ω) []) j
  · simp [hz]
  · have hnonneg := n5b_negJumpSize_nonneg (cell α 1 (ξ ω) (ζ ω) []) j
    have h0 : negJumpSize (cell α 1 (ξ ω) (ζ ω) []) j = 0 := le_antisymm (le_of_not_gt hz) hnonneg
    simp [h0, Real.zero_rpow hωm.ne']

lemma measurable_eveWeight (hξ : IsCellDriving c ξ ζ μ) (hωm : 0 < ωm) (α : ℝ) (j : ℕ) :
    Measurable fun ω => eveWeight α ωm (ξ ω) (ζ ω) j := by
  have hm : Measurable fun ω => N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 ωm ω [j] :=
    N19.measurable_birthWeight hξ α 1 ωm [j]
  have heq : (fun ω => eveWeight α ωm (ξ ω) (ζ ω) j) =
      fun ω => (N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 ωm ω [j]).toReal := by
    funext ω
    rw [N5b.birthWeight_eq_ofReal_eveWeight (ξ := ξ) (ζ := ζ) hωm ω j,
      ENNReal.toReal_ofReal (eveWeight_nonneg α ωm (ξ ω) (ζ ω) j)]
  exact heq ▸ ENNReal.measurable_toReal.comp hm

namespace N5b

/-- The birth weight `W_j = ofReal γ_j` in `[0, ∞]`. -/
noncomputable def birthW (α ωm : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (eveWeight α ωm y l j)

/-- The smoothing sum `F(ω, z) = ∑_j W_j(ω) z_j` in `[0, ∞]`. -/
noncomputable def smoothSum (α ωm : ℝ) (y : Ulam → Path) (l : Ulam → ℝ≥0∞) (z : ℕ → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∑' j, birthW α ωm y l j * z j

lemma measurable_birthW (hξ : IsCellDriving c ξ ζ μ) (hωm : 0 < ωm) (α : ℝ) (j : ℕ) :
    Measurable fun ω => birthW α ωm (ξ ω) (ζ ω) j :=
  ENNReal.measurable_ofReal.comp (measurable_eveWeight hξ hωm α j)

lemma measurable_smoothSum (hξ : IsCellDriving c ξ ζ μ) (hωm : 0 < ωm) (α : ℝ) :
    Measurable fun p : Ω × (ℕ → ℝ≥0∞) => smoothSum α ωm (ξ p.1) (ζ p.1) p.2 := by
  exact Measurable.tsum fun j =>
    ((measurable_birthW hξ hωm α j).comp measurable_fst).mul
      ((measurable_pi_apply j).comp measurable_snd)

end N5b

namespace N5b

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

lemma areaLaw_eq_map_smoothSum (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    areaLaw α ωm μ ξ ζ =
      (μ.prod (Measure.infinitePi fun _ : ℕ => μ.map (fun ω => genLimit α 1 (ξ ω) (ζ ω) ωm))).map
        (fun p : Ω × (ℕ → ℝ≥0∞) => (smoothSum α ωm (ξ p.1) (ζ p.1) p.2).toReal) := by
  let G : Ω → ℝ≥0∞ := fun ω => genLimit α 1 (ξ ω) (ζ ω) ωm
  let Z : Measure (ℕ → ℝ≥0∞) := Measure.infinitePi fun _ : ℕ => μ.map G
  let F : Ω × (ℕ → ℝ≥0∞) → ℝ≥0∞ := fun p => smoothSum α ωm (ξ p.1) (ζ p.1) p.2
  have hF : Measurable F := measurable_smoothSum hξ h.pos α
  have hsm : (μ.prod Z).map F = μ.map G := by
    simpa only [G, Z, F, smoothSum, birthW, eveWeight] using h.map_genLimit_smoothing hξ
  calc
    areaLaw α ωm μ ξ ζ = (μ.map G).map ENNReal.toReal := by
      rw [areaLaw, Measure.map_map ENNReal.measurable_toReal (measurable_genLimit_one hξ)]
      rfl
    _ = ((μ.prod Z).map F).map ENNReal.toReal := by rw [hsm]
    _ = (μ.prod Z).map (fun p => (F p).toReal) := by
      rw [Measure.map_map ENNReal.measurable_toReal hF]
      rfl

end N5b

namespace N5b

lemma tsum_nat_eq_add_add (f : ℕ → ℝ≥0∞) :
    ∑' j, f j = f 0 + f 1 + ∑' k, f (k + 2) := by
  let s : Finset ℕ := {0, 1}
  have h := ENNReal.sum_add_tsum_compl (s := s) (f := f)
  have hs : ∑ i ∈ s, f i = f 0 + f 1 := by simp [s]
  rw [hs] at h
  rw [← h]
  congr 1
  let e : ℕ ≃ ↥((s : Set ℕ)ᶜ) :=
    { toFun := fun k => ⟨k + 2, by simp [s]⟩
      invFun := fun n => n.1 - 2
      left_inv := fun k => by simp
      right_inv := fun n => by
        ext
        have hn := n.2
        simp [s] at hn
        change n.1 - 2 + 2 = n.1
        omega }
  rw [← (Equiv.tsum_eq e (fun n : ↥((s : Set ℕ)ᶜ) => f n.1))]
  apply tsum_congr
  intro k
  rfl

lemma ae_eval_lt_top {ρ : Measure ℝ≥0∞} [IsProbabilityMeasure ρ] (hρ : ρ {⊤} = 0) (j : ℕ) :
    ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ => ρ), z j < ⊤ := by
  rw [ae_iff]
  have hpre : {z : ℕ → ℝ≥0∞ | ¬ z j < ⊤} = (fun z => z j) ⁻¹' {⊤} := by
    ext z; simp
  rw [hpre, ← Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton ⊤),
    Measure.infinitePi_map_eval]
  exact hρ

lemma norm_integral_exp_tsum_le {ρ : Measure ℝ≥0∞} [IsProbabilityMeasure ρ]
    (hρtop : ρ {⊤} = 0) (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (θ : ℝ)
    (hfin : ∀ᵐ z ∂(Measure.infinitePi fun _ : ℕ => ρ),
      (∑' j, ENNReal.ofReal (a j) * z j) < ⊤) :
    ‖∫ z : ℕ → ℝ≥0∞,
        Complex.exp (((∑' j, ENNReal.ofReal (a j) * z j).toReal * θ : ℝ) * Complex.I)
        ∂(Measure.infinitePi fun _ : ℕ => ρ)‖ ≤
      ‖∫ x : ℝ≥0∞, Complex.exp (((x.toReal * (a 0 * θ) : ℝ) * Complex.I)) ∂ρ‖ *
      ‖∫ x : ℝ≥0∞, Complex.exp (((x.toReal * (a 1 * θ) : ℝ) * Complex.I)) ∂ρ‖ := by
  let Z : Measure (ℕ → ℝ≥0∞) := Measure.infinitePi fun _ : ℕ => ρ
  let R : (ℕ → ℝ≥0∞) → ℝ≥0∞ := fun z => ∑' k : ℕ, ENNReal.ofReal (a (k + 2)) * z (k + 2)
  let X : (ℕ → ℝ≥0∞) → ℝ≥0∞ × ℝ≥0∞ := fun z => (z 0, z 1)
  let Y : (ℕ → ℝ≥0∞) → ℝ≥0∞ := R
  have hXmeas : Measurable X :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hYmeas : Measurable Y :=
    Measurable.tsum fun k => measurable_const.mul (measurable_pi_apply (k + 2))
  have hae : ∀ᵐ z ∂Z,
      Complex.exp (((∑' j, ENNReal.ofReal (a j) * z j).toReal * θ : ℝ) * Complex.I) =
        Complex.exp ((((z 0).toReal * (a 0 * θ) + (z 1).toReal * (a 1 * θ)) : ℝ) * Complex.I) *
          Complex.exp ((((R z).toReal * θ : ℝ) * Complex.I)) := by
    filter_upwards [hfin, ae_eval_lt_top hρtop 0, ae_eval_lt_top hρtop 1] with z hz hz0 hz1
    have hsplit : (∑' j, ENNReal.ofReal (a j) * z j) =
        ENNReal.ofReal (a 0) * z 0 + ENNReal.ofReal (a 1) * z 1 + R z := by
      simpa [R] using tsum_nat_eq_add_add (fun j => ENNReal.ofReal (a j) * z j)
    have h0fin : ENNReal.ofReal (a 0) * z 0 < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz0
    have h1fin : ENNReal.ofReal (a 1) * z 1 < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz1
    have hRfin : R z < ⊤ := by
      by_contra hR
      have hRt : R z = ⊤ := eq_top_iff.mpr (not_lt.mp hR)
      rw [hsplit, hRt] at hz
      simp at hz
    have hsum1 : ENNReal.ofReal (a 0) * z 0 + ENNReal.ofReal (a 1) * z 1 < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨h0fin, h1fin⟩
    have htoReal : ((∑' j, ENNReal.ofReal (a j) * z j).toReal) * θ =
        ((z 0).toReal * (a 0 * θ) + (z 1).toReal * (a 1 * θ)) + (R z).toReal * θ := by
      rw [hsplit, ENNReal.toReal_add hsum1.ne hRfin.ne, ENNReal.toReal_add h0fin.ne h1fin.ne,
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha 0),
        ENNReal.toReal_ofReal (ha 1)]
      ring
    rw [htoReal]
    have harg : (((z 0).toReal * (a 0 * θ) + (z 1).toReal * (a 1 * θ)) + (R z).toReal * θ : ℝ) * Complex.I =
        (((z 0).toReal * (a 0 * θ) + (z 1).toReal * (a 1 * θ)) : ℝ) * Complex.I +
          (((R z).toReal * θ : ℝ) * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_add]
  rw [integral_congr_ae hae]
  let S : Set ℕ := {n | n = 0 ∨ n = 1}
  let T : Set ℕ := {n | 2 ≤ n}
  have h_ind0 : IndepFun (fun z (i : S) => z i) (fun z (i : T) => z i) Z := by
    refine iIndepFun.indepFun_set (f := fun (i : ℕ) (z : ℕ → ℝ≥0∞) => z i) S T ?_ ?_ ?_
    · simp only [S, T, Set.disjoint_left, Set.mem_ofPred_eq]
      intro n hn0 hn2
      omega
    · exact iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ x => x) (by fun_prop)
    · intro i; exact measurable_pi_apply i
  let pairFn : (S → ℝ≥0∞) → ℝ≥0∞ × ℝ≥0∞ :=
    fun u => (u ⟨0, by simp [S]⟩, u ⟨1, by simp [S]⟩)
  let tailFn : (T → ℝ≥0∞) → ℝ≥0∞ :=
    fun u => ∑' k : ℕ, ENNReal.ofReal (a (k + 2)) * u ⟨k + 2, by simp [T]⟩
  have hpair_meas : Measurable pairFn :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have htail_meas : Measurable tailFn :=
    Measurable.tsum fun k => measurable_const.mul (measurable_pi_apply _)
  have h_ind : IndepFun X Y Z := by
    have h := h_ind0.comp hpair_meas htail_meas
    refine h.congr ?_ ?_
    · exact ae_of_all _ fun z => rfl
    · exact ae_of_all _ fun z => by
        simp only [Function.comp_apply, Y, R, tailFn]
  let f : ℝ≥0∞ × ℝ≥0∞ → ℂ := fun p =>
    Complex.exp (((p.1.toReal * (a 0 * θ) + p.2.toReal * (a 1 * θ)) : ℝ) * Complex.I)
  let g : ℝ≥0∞ → ℂ := fun x => Complex.exp (((x.toReal * θ : ℝ) * Complex.I))
  have hf_meas0 : Measurable f := by
    unfold f
    fun_prop
  have hg_meas0 : Measurable g := by
    unfold g
    fun_prop
  have hf_meas : AEStronglyMeasurable f (Z.map X) := hf_meas0.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g (Z.map Y) := hg_meas0.aestronglyMeasurable
  have hint_eq : ∫ z, Complex.exp ((((z 0).toReal * (a 0 * θ) + (z 1).toReal * (a 1 * θ)) : ℝ) * Complex.I) *
        Complex.exp ((((R z).toReal * θ : ℝ) * Complex.I)) ∂Z =
      (∫ z, f (X z) ∂Z) * (∫ z, g (Y z) ∂Z) := by
    have h := h_ind.integral_fun_comp_mul_comp hXmeas.aemeasurable hYmeas.aemeasurable hf_meas hg_meas
    simpa only [f, g, X, Y] using h
  rw [hint_eq]
  have hg_norm : ‖∫ z, g (Y z) ∂Z‖ ≤ 1 := by
    calc
      ‖∫ z, g (Y z) ∂Z‖ ≤ ∫ z, ‖g (Y z)‖ ∂Z := norm_integral_le_integral_norm _
      _ = ∫ _z : ℕ → ℝ≥0∞, (1 : ℝ) ∂Z := by
        apply integral_congr_ae
        refine ae_of_all _ fun z => ?_
        simp only [g]
        rw [Complex.norm_exp_ofReal_mul_I]
      _ = 1 := by simp [Z]
  have hfirst : ∫ z, f (X z) ∂Z =
      (∫ x : ℝ≥0∞, Complex.exp (((x.toReal * (a 0 * θ) : ℝ) * Complex.I)) ∂ρ) *
        (∫ x : ℝ≥0∞, Complex.exp (((x.toReal * (a 1 * θ) : ℝ) * Complex.I)) ∂ρ) := by
    have hmapX : Z.map X = ρ.prod ρ := by
      simpa only [X] using Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => ρ) (i := 0) (j := 1) (by norm_num)
    rw [← integral_map hXmeas.aemeasurable hf_meas, hmapX]
    have hfun : f = fun p : ℝ≥0∞ × ℝ≥0∞ =>
        (fun x : ℝ≥0∞ => Complex.exp (((x.toReal * (a 0 * θ) : ℝ) * Complex.I))) p.1 *
          (fun y : ℝ≥0∞ => Complex.exp (((y.toReal * (a 1 * θ) : ℝ) * Complex.I))) p.2 := by
      funext p
      simp only [f]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hfun]
    convert integral_prod_mul (μ := ρ) (ν := ρ)
      (f := fun x : ℝ≥0∞ => Complex.exp (((x.toReal * (a 0 * θ) : ℝ) * Complex.I)))
      (g := fun y : ℝ≥0∞ => Complex.exp (((y.toReal * (a 1 * θ) : ℝ) * Complex.I))) using 2
  rw [hfirst]
  calc
    ‖(∫ x : ℝ≥0∞, Complex.exp (((x.toReal * (a 0 * θ) : ℝ) * Complex.I)) ∂ρ) *
        (∫ x : ℝ≥0∞, Complex.exp (((x.toReal * (a 1 * θ) : ℝ) * Complex.I)) ∂ρ) *
        (∫ z, g (Y z) ∂Z)‖
      = ‖(∫ x : ℝ≥0∞, Complex.exp (((x.toReal * (a 0 * θ) : ℝ) * Complex.I)) ∂ρ) *
          (∫ x : ℝ≥0∞, Complex.exp (((x.toReal * (a 1 * θ) : ℝ) * Complex.I)) ∂ρ)‖ *
          ‖∫ z, g (Y z) ∂Z‖ := by rw [norm_mul]
    _ ≤ ‖(∫ x : ℝ≥0∞, Complex.exp (((x.toReal * (a 0 * θ) : ℝ) * Complex.I)) ∂ρ) *
          (∫ x : ℝ≥0∞, Complex.exp (((x.toReal * (a 1 * θ) : ℝ) * Complex.I)) ∂ρ)‖ * 1 := by
        gcongr
    _ = _ := by rw [mul_one, norm_mul]

end N5b

namespace N5b

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

lemma areaLaw_eq_map_genLimit_toReal (hξ : IsCellDriving c ξ ζ μ) :
    areaLaw α ωm μ ξ ζ =
      (μ.map (fun ω => genLimit α 1 (ξ ω) (ζ ω) ωm)).map ENNReal.toReal := by
  rw [areaLaw, Measure.map_map ENNReal.measurable_toReal (measurable_genLimit_one hξ)]
  rfl

lemma charFun_eq_integral_map_toReal {ρ : Measure ℝ≥0∞} [IsFiniteMeasure ρ] (s : ℝ) :
    charFun (ρ.map ENNReal.toReal) s =
      ∫ x : ℝ≥0∞, Complex.exp (((x.toReal * s : ℝ) * Complex.I)) ∂ρ := by
  rw [charFun_apply_real]
  have hcont : Continuous fun x : ℝ => Complex.exp (s * x * Complex.I) := by fun_prop
  rw [integral_map ENNReal.measurable_toReal.aemeasurable hcont.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  push_cast
  ring

set_option linter.style.haveILetI false in
lemma charFun_two_factor_bound (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) (θ : ℝ) :
    ‖charFun (areaLaw α ωm μ ξ ζ) θ‖ ≤
      ∫ ω, ‖charFun (areaLaw α ωm μ ξ ζ) (eveWeight α ωm (ξ ω) (ζ ω) 0 * θ)‖ *
        ‖charFun (areaLaw α ωm μ ξ ζ) (eveWeight α ωm (ξ ω) (ζ ω) 1 * θ)‖ ∂μ := by
  haveI hμ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  let G : Ω → ℝ≥0∞ := fun ω => genLimit α 1 (ξ ω) (ζ ω) ωm
  let νe : Measure ℝ≥0∞ := μ.map G
  let Z : Measure (ℕ → ℝ≥0∞) := Measure.infinitePi fun _ : ℕ => νe
  let Q : Measure (Ω × (ℕ → ℝ≥0∞)) := μ.prod Z
  haveI hνe : IsProbabilityMeasure νe := by unfold νe; infer_instance
  haveI hZ : IsProbabilityMeasure Z := by unfold Z; infer_instance
  haveI hQ : IsProbabilityMeasure Q := by unfold Q; infer_instance
  haveI hν : IsProbabilityMeasure (areaLaw α ωm μ ξ ζ) := h.isProbabilityMeasure_areaLaw hξ
  let ν := areaLaw α ωm μ ξ ζ
  let a : Ω → ℕ → ℝ := fun ω j => eveWeight α ωm (ξ ω) (ζ ω) j
  let F : Ω × (ℕ → ℝ≥0∞) → ℝ≥0∞ := fun p => smoothSum α ωm (ξ p.1) (ζ p.1) p.2
  have hFmeas : Measurable F := measurable_smoothSum hξ h.pos α
  have hνeq : ν = Q.map (fun p => (F p).toReal) := areaLaw_eq_map_smoothSum h hξ
  have hνe_top : νe {⊤} = 0 := by
    have hGmeas : Measurable G := measurable_genLimit_one hξ
    have hpre : (G ⁻¹' {⊤} : Set Ω) = {ω | ¬ G ω < ⊤} := by ext ω; simp
    rw [show νe = μ.map G from rfl, Measure.map_apply hGmeas (measurableSet_singleton ⊤), hpre,
      ← ae_iff]
    exact h.ae_genLimit_lt_top hξ
  have hFtop : Q {p | F p = ⊤} = 0 := by
    have hmap : Q.map F = νe := by
      simpa only [Q, Z, νe, G, F, smoothSum, birthW, eveWeight] using h.map_genLimit_smoothing hξ
    change Q (F ⁻¹' {⊤}) = 0
    rw [← Measure.map_apply hFmeas (measurableSet_singleton ⊤), hmap, hνe_top]
  have hfin_ae : ∀ᵐ ω ∂μ, ∀ᵐ z ∂Z, smoothSum α ωm (ξ ω) (ζ ω) z < ⊤ := by
    have hQfin : ∀ᵐ p ∂Q, F p < ⊤ := by
      rw [ae_iff]
      have hset : {p : Ω × (ℕ → ℝ≥0∞) | ¬ F p < ⊤} = {p | F p = ⊤} := by
        ext p; simp
      rw [hset]
      exact hFtop
    have hmeas : MeasurableSet {p : Ω × (ℕ → ℝ≥0∞) | F p < ⊤} :=
      hFmeas (measurableSet_lt measurable_id measurable_const)
    exact (Measure.ae_prod_iff_ae_ae hmeas).mp hQfin
  -- Rewrite the characteristic function as an iterated integral
  have hchar : charFun ν θ =
      ∫ ω, ∫ z, Complex.exp ((((smoothSum α ωm (ξ ω) (ζ ω) z).toReal * θ : ℝ) * Complex.I)) ∂Z ∂μ := by
    rw [hνeq, charFun_apply_real]
    have hφmeas : Measurable fun p : Ω × (ℕ → ℝ≥0∞) => (F p).toReal :=
      ENNReal.measurable_toReal.comp hFmeas
    have hcont : Continuous fun x : ℝ => Complex.exp (((θ * x : ℝ) * Complex.I)) := by fun_prop
    have hf_ae : AEStronglyMeasurable (fun x : ℝ => Complex.exp (((θ * x : ℝ) * Complex.I)))
        (Q.map (fun p => (F p).toReal)) := hcont.measurable.aestronglyMeasurable
    have hrewrite : ∫ x : ℝ, Complex.exp (θ * x * Complex.I)
          ∂(Q.map (fun p => (F p).toReal)) =
        ∫ x : ℝ, Complex.exp (((θ * x : ℝ) * Complex.I))
          ∂(Q.map (fun p => (F p).toReal)) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      push_cast
      ring
    rw [hrewrite, integral_map hφmeas.aemeasurable hf_ae]
    have hfun : Integrable (fun p : Ω × (ℕ → ℝ≥0∞) =>
        Complex.exp (((θ * (F p).toReal : ℝ) * Complex.I))) Q := by
      refine Integrable.of_bound (C := 1) ?_ ?_
      · exact (hcont.measurable.comp hφmeas).aestronglyMeasurable
      · refine ae_of_all _ fun p => ?_
        rw [Complex.norm_exp_ofReal_mul_I]
    rw [integral_prod _ hfun]
    apply integral_congr_ae
    refine ae_of_all _ fun ω => ?_
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    simp only [F]
    ring
  -- Inner bound, almost everywhere in ω
  have hinner : ∀ᵐ ω ∂μ,
      ‖∫ z : ℕ → ℝ≥0∞,
          Complex.exp ((((smoothSum α ωm (ξ ω) (ζ ω) z).toReal * θ : ℝ) * Complex.I)) ∂Z‖ ≤
        ‖charFun ν (a ω 0 * θ)‖ * ‖charFun ν (a ω 1 * θ)‖ := by
    filter_upwards [hfin_ae] with ω hωfin
    have hlocal := norm_integral_exp_tsum_le (ρ := νe) hνe_top (a ω)
      (fun j => eveWeight_nonneg α ωm (ξ ω) (ζ ω) j) θ hωfin
    have hleft : (∫ z : ℕ → ℝ≥0∞,
          Complex.exp ((((smoothSum α ωm (ξ ω) (ζ ω) z).toReal * θ : ℝ) * Complex.I)) ∂Z) =
        ∫ z : ℕ → ℝ≥0∞,
          Complex.exp ((((∑' j, ENNReal.ofReal (a ω j) * z j).toReal * θ : ℝ) * Complex.I)) ∂Z := by
      apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      rfl
    rw [hleft]
    have hchar0 : charFun ν (a ω 0 * θ) =
        ∫ x : ℝ≥0∞, Complex.exp (((x.toReal * (a ω 0 * θ) : ℝ) * Complex.I)) ∂νe := by
      rw [show ν = νe.map ENNReal.toReal from areaLaw_eq_map_genLimit_toReal hξ]
      exact charFun_eq_integral_map_toReal (ρ := νe) (a ω 0 * θ)
    have hchar1 : charFun ν (a ω 1 * θ) =
        ∫ x : ℝ≥0∞, Complex.exp (((x.toReal * (a ω 1 * θ) : ℝ) * Complex.I)) ∂νe := by
      rw [show ν = νe.map ENNReal.toReal from areaLaw_eq_map_genLimit_toReal hξ]
      exact charFun_eq_integral_map_toReal (ρ := νe) (a ω 1 * θ)
    rw [hchar0, hchar1]
    exact hlocal
  -- Boundedness
  have hInner_bound : ∀ ω, ‖∫ z : ℕ → ℝ≥0∞,
      Complex.exp ((((smoothSum α ωm (ξ ω) (ζ ω) z).toReal * θ : ℝ) * Complex.I)) ∂Z‖ ≤ 1 := by
    intro ω
    calc
      ‖∫ z : ℕ → ℝ≥0∞,
          Complex.exp ((((smoothSum α ωm (ξ ω) (ζ ω) z).toReal * θ : ℝ) * Complex.I)) ∂Z‖
        ≤ ∫ z : ℕ → ℝ≥0∞,
            ‖Complex.exp ((((smoothSum α ωm (ξ ω) (ζ ω) z).toReal * θ : ℝ) * Complex.I))‖ ∂Z :=
          norm_integral_le_integral_norm _
      _ = ∫ _z : ℕ → ℝ≥0∞, (1 : ℝ) ∂Z := by
        apply integral_congr_ae
        refine ae_of_all _ fun z => ?_
        exact Complex.norm_exp_ofReal_mul_I _
      _ = 1 := by simp [Z]
  have hInner_meas : Measurable fun ω : Ω => ∫ z : ℕ → ℝ≥0∞,
      Complex.exp ((((smoothSum α ωm (ξ ω) (ζ ω) z).toReal * θ : ℝ) * Complex.I)) ∂Z := by
    have hmeas : StronglyMeasurable fun p : Ω × (ℕ → ℝ≥0∞) =>
        Complex.exp ((((smoothSum α ωm (ξ p.1) (ζ p.1) p.2).toReal * θ : ℝ) * Complex.I)) := by
      have hcont : Continuous fun x : ℝ => Complex.exp (((x * θ : ℝ) * Complex.I)) := by fun_prop
      simpa only [Function.comp_def] using
        (hcont.measurable.comp ((ENNReal.measurable_toReal.comp
          (measurable_smoothSum hξ h.pos α)))).stronglyMeasurable
    exact hmeas.integral_prod_right'.measurable
  have hInner_int : Integrable (fun ω : Ω => ‖∫ z : ℕ → ℝ≥0∞,
      Complex.exp ((((smoothSum α ωm (ξ ω) (ζ ω) z).toReal * θ : ℝ) * Complex.I)) ∂Z‖) μ := by
    refine Integrable.of_bound (C := 1) ?_ ?_
    · exact hInner_meas.norm.aestronglyMeasurable
    · exact ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hInner_bound ω
  have hRHS_meas : Measurable fun ω : Ω =>
      ‖charFun ν (a ω 0 * θ)‖ * ‖charFun ν (a ω 1 * θ)‖ := by
    have ha0 : Measurable fun ω : Ω => a ω 0 * θ :=
      (measurable_eveWeight hξ h.pos α 0).mul measurable_const
    have ha1 : Measurable fun ω : Ω => a ω 1 * θ :=
      (measurable_eveWeight hξ h.pos α 1).mul measurable_const
    exact (measurable_charFun.comp ha0).norm.mul ((measurable_charFun.comp ha1).norm)
  have hRHS_int : Integrable (fun ω : Ω =>
      ‖charFun ν (a ω 0 * θ)‖ * ‖charFun ν (a ω 1 * θ)‖) μ := by
    refine Integrable.of_bound (C := 1) hRHS_meas.aestronglyMeasurable ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h0 : ‖charFun ν (a ω 0 * θ)‖ ≤ 1 := norm_charFun_le_one (μ := ν) _
    have h1 : ‖charFun ν (a ω 1 * θ)‖ ≤ 1 := norm_charFun_le_one (μ := ν) _
    nlinarith [norm_nonneg (charFun ν (a ω 0 * θ)), norm_nonneg (charFun ν (a ω 1 * θ))]
  calc
    ‖charFun ν θ‖ = ‖∫ ω, ∫ z : ℕ → ℝ≥0∞,
        Complex.exp ((((smoothSum α ωm (ξ ω) (ζ ω) z).toReal * θ : ℝ) * Complex.I)) ∂Z ∂μ‖ := by
      rw [hchar]
    _ ≤ ∫ ω, ‖∫ z : ℕ → ℝ≥0∞,
        Complex.exp ((((smoothSum α ωm (ξ ω) (ζ ω) z).toReal * θ : ℝ) * Complex.I)) ∂Z‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖charFun ν (a ω 0 * θ)‖ * ‖charFun ν (a ω 1 * θ)‖ ∂μ :=
      integral_mono_ae hInner_int hRHS_int hinner

end N5b

end GrowthFragmentationArea
