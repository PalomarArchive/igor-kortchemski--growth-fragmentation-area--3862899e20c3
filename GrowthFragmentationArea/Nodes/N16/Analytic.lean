/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N16.LargeArea

/-!
# Node N16: analytic input for Corollary 4.5

This file proves the pointwise `liminf` bound on the likelihood ratios
`a(ℬ(n), r) / a(r)` from Corollary 3.7 and the asymptotics of Theorem 1.2(i), together with the
identification of the upper martingale with the `ω₊`-power sum of the birth masses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N16

open GrowthFragmentationArea GrowthFragmentationMartingales

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} {n : ℕ}

/-- Almost surely, the upper martingale `𝓜⁺(n)` is the `ω₊`-power sum of the birth masses
`ℬ(n)`. -/
theorem ae_upperMart_eq_tsum_birthMasses (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) (n : ℕ) :
    ∀ᵐ ω ∂μ, upperMart α ωp ξ ζ n ω =
      ∑' j : {u : Ulam // u.length = n} × ℕ,
        birthMasses n (cellSys α 1 (ξ ω) (ζ ω)) j ^ ωp := by
  classical
  have hωp : 0 < ωp := h.pos.trans h.lt
  let I := {u : Ulam // u.length = n} × ℕ
  let p : I := (⟨List.replicate n 0, List.length_replicate⟩, 0)
  have nodeInfiniteI : Infinite I :=
    Infinite.of_injective (fun j : ℕ => (p.1, j)) (fun _ _ he => congrArg Prod.snd he)
  let e : ℕ ≃ I := @Classical.choice (ℕ ≃ I)
    (@nonempty_equiv_of_countable ℕ I inferInstance inferInstance inferInstance nodeInfiniteI)
  filter_upwards [N19.ae_genSum_eq_genBirthSum hξ α 1 ωp (n + 1),
    N13.ae_birthMasses_eq_initialSize h hξ α n,
    N13.ae_summable_birthPowers h hξ α n] with ω hgen hbirth hsumm
  let b : I → ℝ := fun p => birthMasses n (cellSys α 1 (ξ ω) (ζ ω)) p
  let x : ℕ → ℝ := fun j => b (e j)
  have hsum_m_N : Summable fun j : ℕ => x j ^ ωm :=
    (e.summable_iff (f := fun p : I => b p ^ ωm)).mpr hsumm
  have hx : IsLm ωm x := ⟨fun j => birthMasses_nonneg n _ (e j), hsum_m_N⟩
  have hsum_p_N : Summable fun j : ℕ => x j ^ ωp :=
    N12.summable_rpow_of_isLm h.pos h.lt.le hx
  have hsum_p_I : Summable fun p : I => b p ^ ωp :=
    (e.summable_iff (f := fun p : I => b p ^ ωp)).mp hsum_p_N
  have hof : (∑' p : I, ENNReal.ofReal (b p ^ ωp)) =
      ENNReal.ofReal (∑' p : I, b p ^ ωp) :=
    (ENNReal.ofReal_tsum_of_nonneg
      (fun p => Real.rpow_nonneg (birthMasses_nonneg n _ p) _) hsum_p_I).symm
  have hterm : ∀ q : I,
      N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 ωp ω (N13.daughterIndex n q).val =
        ENNReal.ofReal (b q ^ ωp) := by
    intro q
    change N19.sizeWeight ωp
      (N6.initialSize α 1 (ξ ω) (ζ ω) (N13.daughterIndex n q).val) = _
    rw [← hbirth q]
    unfold N19.sizeWeight
    split_ifs with hbq
    · rfl
    · have hb0 : b q = 0 := le_antisymm (not_lt.mp hbq) (birthMasses_nonneg n _ q)
      rw [hb0, Real.zero_rpow hωp.ne', ENNReal.ofReal_zero]
  have hgen' : genSum α 1 (ξ ω) (ζ ω) ωp (n + 1) =
      ENNReal.ofReal (∑' p : I, b p ^ ωp) := by
    rw [hgen]
    unfold N19.genBirthSum
    calc
      (∑' u : {u : Ulam // u.length = n + 1},
          N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 ωp ω u.1)
          = ∑' q : I,
              N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 ωp ω (N13.daughterIndex n q).val := by
            exact ((N13.daughterIndex n).tsum_eq
              (fun u : {u : Ulam // u.length = n + 1} =>
                N19.birthWeight (ξ := ξ) (ζ := ζ) α 1 ωp ω u.1)).symm
      _ = ∑' q : I, ENNReal.ofReal (b q ^ ωp) := tsum_congr hterm
      _ = ENNReal.ofReal (∑' p : I, b p ^ ωp) := hof
  calc
    upperMart α ωp ξ ζ n ω = (genSum α 1 (ξ ω) (ζ ω) ωp (n + 1)).toReal := rfl
    _ = (ENNReal.ofReal (∑' p : I, b p ^ ωp)).toReal := by rw [hgen']
    _ = ∑' p : I, b p ^ ωp := ENNReal.toReal_ofReal
      (tsum_nonneg fun p => Real.rpow_nonneg (birthMasses_nonneg n _ p) _)

/-- Pointwise lower bound on the likelihood ratio `L r = a(ℬ(n), r)/a(r)`. -/
theorem ae_eventually_le_lik (h12 : Theorem1_2) (h37 : Corollary3_7)
    (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ a : ℝ, a < upperMart α ωp ξ ζ n ω →
      ∀ᶠ r : ℝ in atTop, a ≤ lik α ωm μ ξ ζ n r ω := by
  classical
  have nodeProbμ : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  obtain ⟨C, hCpos, hC⟩ := (h12 c ωm ωp α h Ω μ ξ ζ hξ).1
  have hωp : 0 < ωp := h.pos.trans h.lt
  have hKpos : 0 < C * (ωp / ωm) := mul_pos hCpos (div_pos hωp h.pos)
  have hAtend : Tendsto (fun r : ℝ =>
      areaDensity α ωm μ ξ ζ r / r ^ (-1 - ωp / ωm)) atTop (𝓝 (C * (ωp / ωm))) :=
    (h12 c ωm ωp α h Ω μ ξ ζ hξ).2.1 C hC
  have haDpos : ∀ r : ℝ, 0 < r → 0 < areaDensity α ωm μ ξ ζ r :=
    (h12 c ωm ωp α h Ω μ ξ ζ hξ).2.2
  let I := {u : Ulam // u.length = n} × ℕ
  let p : I := (⟨List.replicate n 0, List.length_replicate⟩, 0)
  have nodeInfiniteI : Infinite I :=
    Infinite.of_injective (fun j : ℕ => (p.1, j)) (fun _ _ he => congrArg Prod.snd he)
  let e : ℕ ≃ I := @Classical.choice (ℕ ≃ I)
    (@nonempty_equiv_of_countable ℕ I inferInstance inferInstance inferInstance nodeInfiniteI)
  filter_upwards [ae_upperMart_eq_tsum_birthMasses (α := α) h hξ n,
    N13.ae_birthMasses_eq_initialSize h hξ α n,
    N13.ae_summable_birthPowers h hξ α n,
    N13.ae_positive_initialSize_zeroLine h hξ α (n + 1)] with ω hMsum hbirth hsumm hpos0
  let b : I → ℝ := fun p => birthMasses n (cellSys α 1 (ξ ω) (ζ ω)) p
  let x : ℕ → ℝ := fun j => b (e j)
  have hsum_m_N : Summable fun j : ℕ => x j ^ ωm :=
    (e.summable_iff (f := fun p : I => b p ^ ωm)).mpr hsumm
  have hx : IsLm ωm x := ⟨fun j => birthMasses_nonneg n _ (e j), hsum_m_N⟩
  let u0 : {u : Ulam // u.length = n + 1} := ⟨List.replicate (n + 1) 0, by simp⟩
  let p0 : I := (N13.daughterIndex n).symm u0
  have hbp0 : 0 < b p0 := by
    rw [show b p0 = N6.initialSize α 1 (ξ ω) (ζ ω) (N13.daughterIndex n p0).val from
      hbirth p0]
    have hd : (N13.daughterIndex n p0).val = List.replicate (n + 1) 0 := by
      change ((N13.daughterIndex n) ((N13.daughterIndex n).symm u0)).val = _
      rw [Equiv.apply_symm_apply]
    rw [hd]
    exact hpos0
  have hx0 : x ≠ 0 := by
    intro hzero
    have hx_at : x (e.symm p0) = 0 := congrFun hzero _
    have hb_eq : b p0 = 0 := by simpa [x] using hx_at
    linarith
  have hMup : upperMart α ωp ξ ζ n ω = ∑' j : ℕ, x j ^ ωp := by
    have hreindex : (∑' j : ℕ, x j ^ ωp) = ∑' q : I, b q ^ ωp :=
      e.tsum_eq (fun q : I => b q ^ ωp)
    exact hMsum.trans hreindex.symm
  have hweightedLaw : weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm x =
      weightedLaw μ (fun ω => area α 1 ωm (ξ ω) (ζ ω)) ωm b :=
    @N13.weightedLaw_equiv Ω _ μ nodeProbμ (fun ω => area α 1 ωm (ξ ω) (ζ ω))
      (measurable_area hξ) ℕ I inferInstance inferInstance e ωm b
  have hweightedDensity : weightedDensity α ωm μ ξ ζ x = weightedDensity α ωm μ ξ ζ b :=
    congrArg distDensity hweightedLaw
  have hliminf := h37 c ωm ωp α h Ω μ ξ ζ hξ x hx hx0 C hC
  rw [hweightedDensity] at hliminf
  intro a haM
  by_cases ha0 : a ≤ 0
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hnn : 0 ≤ lik α ωm μ ξ ζ n r ω := by
      rw [lik]
      exact div_nonneg
        (@weightedDensity_nonneg Ω I inferInstance inferInstance μ nodeProbμ α ωm ξ ζ b r)
        (haDpos r hr).le
    exact ha0.trans hnn
  · have ha_pos : 0 < a := lt_of_not_ge ha0
    have haS : a < ∑' j : ℕ, x j ^ ωp := by simpa [hMup] using haM
    obtain ⟨b', hab, hbS⟩ := exists_between haS
    have hbpos : 0 < b' := ha_pos.trans hab
    have hSpos : 0 < ∑' j : ℕ, x j ^ ωp := hbpos.trans hbS
    let K : ℝ := C * (ωp / ωm)
    have hKb_lt : K * b' < K * (∑' j : ℕ, x j ^ ωp) :=
      mul_lt_mul_of_pos_left hbS hKpos
    have hENNlt : ENNReal.ofReal (K * b') <
        liminf (fun r : ℝ => ENNReal.ofReal (r ^ (1 + ωp / ωm) *
          weightedDensity α ωm μ ξ ζ b r)) atTop :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hKpos hSpos)).mpr hKb_lt)
        hliminf
    have hev_lim := eventually_lt_of_lt_liminf hENNlt
    have hev_num : ∀ᶠ r : ℝ in atTop, K * b' <
        r ^ (1 + ωp / ωm) * weightedDensity α ωm μ ξ ζ b r := by
      filter_upwards [hev_lim] with r hr
      exact (ENNReal.ofReal_lt_ofReal_iff'.mp hr).1
    have hK_lt_ratio : K < K * b' / a := by
      rw [lt_div_iff₀ ha_pos]
      nlinarith [mul_lt_mul_of_pos_left hab hKpos]
    have hev_A_lt : ∀ᶠ r : ℝ in atTop,
        areaDensity α ωm μ ξ ζ r / r ^ (-1 - ωp / ωm) < K * b' / a := by
      have h := (Metric.tendsto_nhds.mp hAtend (K * b' / a - K) (by linarith))
      filter_upwards [h] with r hr
      rw [Real.dist_eq, abs_lt] at hr
      linarith [hr.2]
    have hev_A_pos : ∀ᶠ r : ℝ in atTop,
        0 < areaDensity α ωm μ ξ ζ r / r ^ (-1 - ωp / ωm) := by
      have h := (Metric.tendsto_nhds.mp hAtend (K / 2) (half_pos hKpos))
      filter_upwards [h] with r hr
      rw [Real.dist_eq, abs_lt] at hr
      linarith [hr.1]
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_num, hev_A_lt, hev_A_pos] with r hr hnum hAlt hApos
    let R : ℝ := r ^ (1 + ωp / ωm)
    have hRpos : 0 < R := Real.rpow_pos_of_pos hr _
    let A : ℝ := areaDensity α ωm μ ξ ζ r / r ^ (-1 - ωp / ωm)
    have hd_eq : areaDensity α ωm μ ξ ζ r = A / R := by
      dsimp [A, R]
      rw [div_div, ← Real.rpow_add hr,
        show (-1 - ωp / ωm) + (1 + ωp / ωm) = 0 by ring, Real.rpow_zero, div_one]
    have hdpos : 0 < areaDensity α ωm μ ξ ζ r := by
      rw [hd_eq]
      exact div_pos hApos hRpos
    have haA : a * A < K * b' := by
      have h := (lt_div_iff₀ ha_pos).mp hAlt
      simpa [mul_comm] using h
    have hdiv : (a * A) / R < (K * b') / R := div_lt_div_of_pos_right haA hRpos
    have hw_gt : (K * b') / R < weightedDensity α ωm μ ξ ζ b r := by
      rw [div_lt_iff₀ hRpos]
      rw [mul_comm (weightedDensity α ωm μ ξ ζ b r) R]
      exact hnum
    have hlt : a * areaDensity α ωm μ ξ ζ r < weightedDensity α ωm μ ξ ζ b r := by
      calc
        a * areaDensity α ωm μ ξ ζ r = (a * A) / R := by rw [hd_eq]; ring
        _ < (K * b') / R := hdiv
        _ < weightedDensity α ωm μ ξ ζ b r := hw_gt
    rw [lik]
    exact (le_div_iff₀ hdpos).mpr hlt.le

end GrowthFragmentationArea.N16
