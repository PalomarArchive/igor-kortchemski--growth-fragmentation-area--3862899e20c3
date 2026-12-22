/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Defs
public import GrowthFragmentationArea.Nodes.N1Bridges
public import GrowthFragmentationArea.Nodes.N15.Scaling
public import GrowthFragmentationMartingales.Proofs.P22.CellAdapted
public import GrowthFragmentationMartingales.Proofs.Area.RealTime
public import GrowthFragmentationMartingales.Proofs.DriverLLN.Basic
public import GrowthFragmentationMartingales.Proofs.Entrance.LampertiTail
public import SelfSimilarMarkovChains.MainStatements
public import BGW.Probability.TimeChange.AbsorptionTail
public import Mathlib.Probability.ConditionalExpectation

/-!
# Node N15: drift of the driver to `-∞` and càdlàg regularity of cells

Under the standing assumptions, `Ψ(ω₋) < 0`. The exponential of `q (ξ_t + c t)` with
`q = ω₋` and `c = -(Ψ(q) + k)/q > 0` is a martingale, hence a nonnegative supermartingale; the
crossing inequality `measureReal_exists_lt_le_exp` bounds the probability that `ξ_t + c t`
ever exceeds `n` by `e^{-q n}`, so `ξ` tends to `-∞` almost surely. The Lamperti transform
of a càdlàg driver tending to `-∞` is càdlàg, so all cells of the cell system are càdlàg
almost surely, and `cellSys` is almost everywhere measurable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales
open SelfSimilarMarkovChains

variable {c : Characteristics} {ωm ωp : ℝ}

/-! ## Independence of increments from the past -/

private theorem indep_increment_past_driver {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hξ : IsDriver c ξ ζ ν) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω => ξ ω t - ξ ω s) inferInstance)
      (SelfSimilarMarkovChains.pathFiltration (fun u ω => ξ ω u) hξ.measurable s) ν := by
  classical
  let m (r : ℝ≥0) : MeasurableSpace Ω := MeasurableSpace.comap (fun ω => ξ ω r) inferInstance
  let mΔ (_ : Unit) : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω => ξ ω t - ξ ω s) (inferInstance : MeasurableSpace ℝ)
  let M (S : Finset (Iic s)) := ⨆ r ∈ S, m r
  have hmΔ : mΔ () ≤ ‹MeasurableSpace Ω› :=
    ((hξ.measurable t).sub (hξ.measurable s)).comap_le
  have hM : Monotone M := fun _ _ h => biSup_mono fun _ hr => h hr
  have hMle (S : Finset (Iic s)) : M S ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun r _ => (hξ.measurable r).comap_le
  have hsup : (⨆ S, M S) =
      SelfSimilarMarkovChains.pathFiltration (fun u ω => ξ ω u) hξ.measurable s := by
    change (⨆ S, M S) = ⨆ r ≤ s, m r
    apply le_antisymm
    · exact iSup_le fun S => iSup₂_le fun r _ => le_iSup_of_le r.1
        (le_iSup (fun _ : r.1 ≤ s => m r.1) r.2)
    · refine iSup₂_le fun r hr => ?_
      let p : Iic s := ⟨r, hr⟩
      have hsingle : m r ≤ M {p} :=
        le_iSup_of_le p (le_iSup (fun _ : p ∈ ({p} : Finset (Iic s)) => m r)
          (Finset.mem_singleton_self p))
      exact hsingle.trans (le_iSup M ({p} : Finset (Iic s)))
  change Indep (mΔ ())
    (SelfSimilarMarkovChains.pathFiltration (fun u ω => ξ ω u) hξ.measurable s) ν
  rw [← hsup]
  apply Indep.symm
  apply indep_iSup_of_monotone _ hMle hmΔ hM
  intro S
  let N := S.card
  let e (i : Fin N) : ℝ≥0 := (S.orderEmbOfFin rfl i).1
  have he : Monotone e := fun _ _ hij => (S.orderEmbOfFin rfl).monotone hij
  have hes (i : Fin N) : e i ≤ s := (S.orderEmbOfFin rfl i).2
  let τ : ℕ → ℝ≥0
    | 0 => 0
    | k + 1 => if h : k < N then e ⟨k, h⟩ else if k = N then s else t
  have hτ : Monotone τ := by
    apply monotone_nat_of_le_succ
    intro k
    cases k with
    | zero => exact bot_le
    | succ k =>
      change (if h : k < N then e ⟨k, h⟩ else if k = N then s else t) ≤
        (if h : k + 1 < N then e ⟨k + 1, h⟩ else if k + 1 = N then s else t)
      split_ifs <;> first | exact he (Nat.le_succ _) | exact hes _ |
        exact (hes _).trans hst | exact hst | exact le_rfl | omega
  let d (k : ℕ) (ω : Ω) := ξ ω (τ (k + 1)) - ξ ω (τ k)
  let md (k : ℕ) : MeasurableSpace Ω := MeasurableSpace.comap (d k) inferInstance
  let m₁ (_ : Unit) : MeasurableSpace Ω := ⨆ k ∈ Iio (N + 1), md k
  have hmd (k : ℕ) : md k ≤ ‹MeasurableSpace Ω› :=
    ((hξ.measurable _).sub (hξ.measurable _)).comap_le
  have hind := indep_iSup_of_disjoint hmd (hξ.indep.nat hτ).iIndep
    (S := Iio (N + 1)) (T := {N + 1}) (by simp [Set.disjoint_singleton_right])
  have hlast : md (N + 1) = mΔ () := by
    have hs : τ (N + 1) = s := by simp [τ]
    have ht : τ (N + 1 + 1) = t := by simp [τ]
    simp only [md, d, hs, ht, mΔ]
  have hright : mΔ () ≤ ⨆ k ∈ ({N + 1} : Set ℕ), md k :=
    hlast ▸ le_iSup_of_le (N + 1)
      (le_iSup (fun _ : N + 1 ∈ ({N + 1} : Set ℕ) => md (N + 1)) (mem_singleton _))
  have htel (k : ℕ) (hk : k ≤ N + 1) : @Measurable Ω ℝ (m₁ ()) _ (fun ω => ξ ω (τ k)) := by
    induction k with
    | zero =>
      have hz : (fun ω => ξ ω (τ 0)) = fun _ => 0 := funext hξ.zero
      rw [hz]
      exact measurable_const
    | succ k ih =>
      have hdk : @Measurable Ω ℝ (m₁ ()) _ (d k) :=
        measurable_iff_comap_le.mpr (le_iSup_of_le k (le_iSup_of_le
          (show k ∈ Iio (N + 1) from Nat.lt_of_succ_le hk) le_rfl))
      have hsum : (fun ω => ξ ω (τ (k + 1))) = fun ω => d k ω + ξ ω (τ k) := by
        funext ω
        exact (sub_add_cancel _ _).symm
      rw [hsum]
      exact hdk.add (ih (Nat.le_of_succ_le hk))
  have hleft : M S ≤ m₁ () := by
    refine iSup₂_le fun r hr => ?_
    have hr' : r ∈ range (S.orderEmbOfFin (show S.card = N from rfl)) := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i, hi⟩ := hr'
    have htime : τ ((i : ℕ) + 1) = r := by
      simp only [τ, dite_eq_left i.isLt, e]
      exact congrArg Subtype.val hi
    have hh := htel ((i : ℕ) + 1) (by omega)
    rw [htime] at hh
    exact hh.comap_le
  exact indep_of_indep_of_le hind hleft hright

/-! ## Negative value of `Ψ(ω₋)` -/

theorem IsStanding.Psi_omega_neg (h : IsStanding c ωm ωp) :
    c.Psi ωm < 0 ∧ c.Psi ωm ≠ ⊤ := by
  have hq : 0 < ωm := h.pos
  let J : ℝ≥0∞ := ∫⁻ y in Iio 0, ENNReal.ofReal ((1 - Real.exp y) ^ ωm) ∂c.levy
  have hJpos : 0 < J := by
    unfold J
    rw [pos_iff_ne_zero]
    intro hJ0
    have hzero := (lintegral_eq_zero_iff' (by fun_prop)).mp hJ0
    have hsub : Iio (0 : ℝ) ⊆ {y : ℝ | ENNReal.ofReal ((1 - Real.exp y) ^ ωm) ≠ 0} := by
      intro y hy
      have hy0 : y < 0 := hy
      have hy1 : Real.exp y < 1 := Real.exp_lt_one_iff.mpr hy0
      have hpos : 0 < (1 - Real.exp y) ^ ωm :=
        Real.rpow_pos_of_pos (by linarith) ωm
      exact ne_of_gt (ENNReal.ofReal_pos.mpr hpos)
    have hnull : c.levy (Iio (0 : ℝ)) = 0 := by
      have hme := measure_mono_null hsub hzero
      simpa using hme
    rw [h.levy_Iio] at hnull
    exact ENNReal.top_ne_zero hnull
  have hk := h.kappa_lower
  have hPsi_le : c.Psi ωm + (J : EReal) = 0 := by
    simpa [Characteristics.kappa, J] using hk
  have hJne_bot : (J : EReal) ≠ ⊥ := by
    by_cases hJtop : J = ⊤
    · simp [hJtop]
    · rw [← ENNReal.coe_toNNReal hJtop]
      simp
  have hPsi_ne_top : c.Psi ωm ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_of_ne_bot hJne_bot] at hPsi_le
    exact EReal.top_ne_zero hPsi_le
  have hPsi_lt_zero : c.Psi ωm < 0 := by
    by_contra hge
    push Not at hge
    have hJpos' : (0 : EReal) < (J : EReal) := by exact_mod_cast hJpos
    have hle' : (J : EReal) ≤ (J : EReal) + c.Psi ωm := by
      simpa only [add_zero] using add_le_add_right hge (J : EReal)
    have hle : (J : EReal) ≤ c.Psi ωm + (J : EReal) := by rwa [add_comm] at hle'
    have hpos : (0 : EReal) < c.Psi ωm + (J : EReal) := lt_of_lt_of_le hJpos' hle
    rw [hPsi_le] at hpos
    exact lt_irrefl _ hpos
  exact ⟨hPsi_lt_zero, hPsi_ne_top⟩

/-! ## Integrability and conditional expectation of exponential increments -/

theorem integrable_exp_driver {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    {q : ℝ} (hq : 0 ≤ q) (hfin : c.Psi q ≠ ⊤) (t : ℝ≥0) :
    Integrable (fun ω => Real.exp (q * ξ ω t)) μ := by
  by_contra hn
  have hm : mgf (fun ω => ξ ω t) μ q =
      Real.exp ((t : ℝ) * ((c.Psi q).toReal + c.killing)) := by
    have h := hξ.laplace 0 t zero_le q hq hfin
    have h' : (fun ω => ξ ω t - ξ ω 0) = fun ω => ξ ω t := by
      funext ω
      rw [hξ.zero, sub_zero]
    simpa [h'] using h
  have h0 : mgf (fun ω => ξ ω t) μ q = 0 := by
    unfold mgf
    exact integral_undef hn
  rw [h0] at hm
  exact (Real.exp_pos _).ne' hm.symm

theorem integrable_exp_increment_driver {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    {q : ℝ} (hq : 0 ≤ q) (hfin : c.Psi q ≠ ⊤) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun ω => Real.exp (q * (ξ ω t - ξ ω s))) μ := by
  by_contra hn
  have hm : mgf (fun ω => ξ ω t - ξ ω s) μ q =
      Real.exp (((t : ℝ) - s) * ((c.Psi q).toReal + c.killing)) :=
    hξ.laplace s t hst q hq hfin
  have h0 : mgf (fun ω => ξ ω t - ξ ω s) μ q = 0 := by
    unfold mgf
    exact integral_undef hn
  rw [h0] at hm
  exact (Real.exp_pos _).ne' hm.symm

private theorem current_measurable_driver {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ) (s : ℝ≥0) :
    @Measurable Ω ℝ (SelfSimilarMarkovChains.pathFiltration (fun t ω => ξ ω t) hξ.measurable s) _ (fun ω => ξ ω s) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le s (le_iSup_of_le
    (le_rfl : s ≤ s) le_rfl))

private theorem condExp_exp_driver {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ)
    {q : ℝ} (hq : 0 ≤ q) (hfin : c.Psi q ≠ ⊤) {s t : ℝ≥0} (hst : s ≤ t) :
    μ[fun ω => Real.exp (q * ξ ω t) | SelfSimilarMarkovChains.pathFiltration (fun t ω => ξ ω t) hξ.measurable s] =ᵐ[μ]
      fun ω => Real.exp (q * ξ ω s) *
        Real.exp (((t : ℝ) - s) * ((c.Psi q).toReal + c.killing)) := by
  let _ : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let F := SelfSimilarMarkovChains.pathFiltration (fun t ω => ξ ω t) hξ.measurable
  let f (ω : Ω) := Real.exp (q * ξ ω s)
  let g (ω : Ω) := Real.exp (q * (ξ ω t - ξ ω s))
  let mΔ (_ : Unit) : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω => ξ ω t - ξ ω s) (inferInstance : MeasurableSpace ℝ)
  have hf : StronglyMeasurable[F s] f :=
    ((current_measurable_driver hξ s).const_mul q).exp.stronglyMeasurable
  have hg : StronglyMeasurable[mΔ ()] g :=
    ((comap_measurable (fun ω => ξ ω t - ξ ω s)).const_mul q).exp.stronglyMeasurable
  have hprod : f * g = fun ω => Real.exp (q * ξ ω t) := by
    funext ω
    change Real.exp (q * ξ ω s) * Real.exp (q * (ξ ω t - ξ ω s)) = _
    rw [← Real.exp_add]
    congr 1
    ring
  have hI := integrable_exp_increment_driver hξ hq hfin hst
  have hfg : Integrable (f * g) μ := by
    rw [hprod]
    exact integrable_exp_driver hξ hq hfin t
  have hcond := condExp_indep_eq ((hξ.measurable t).sub (hξ.measurable s)).comap_le
    (F.le s) hg (indep_increment_past_driver hξ hst)
  rw [← hprod]
  refine (condExp_mul_of_stronglyMeasurable_left hf hfg hI).trans ?_
  filter_upwards [hcond] with ω hω
  change f ω * μ[g | F s] ω = _
  rw [hω]
  congr 1
  have hmgf : μ[g] = Real.exp (((t : ℝ) - s) * ((c.Psi q).toReal + c.killing)) := by
    have := hξ.laplace s t hst q hq hfin
    simpa [mgf, g] using this
  exact hmgf

/-! ## Drift of the driver to `-∞` -/

theorem IsStanding.ae_tendsto_atBot_driver (h : IsStanding c ωm ωp) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ) :
    ∀ᵐ ω ∂μ, Tendsto (ξ ω) atTop atBot := by
  let _ : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  obtain ⟨hPsi_neg, hPsi_ne_top⟩ := h.Psi_omega_neg
  have hPsi_not_bot : c.Psi ωm ≠ ⊥ := by
    unfold Characteristics.Psi
    rw [EReal.add_ne_bot_iff]
    refine ⟨EReal.coe_ne_bot _, ?_⟩
    by_cases hB : (∫⁻ y in Ioi 1, ENNReal.ofReal (Real.exp (ωm * y) - 1) ∂c.levy) = ⊤
    · simp [hB]
    · rw [← ENNReal.coe_toNNReal hB]
      simp
  have hPsi_lt : (c.Psi ωm).toReal < 0 := by
    generalize hx : c.Psi ωm = x at hPsi_neg hPsi_ne_top hPsi_not_bot ⊢
    lift x to ℝ using ⟨hPsi_ne_top, hPsi_not_bot⟩
    simpa using hPsi_neg
  let q : ℝ := ωm
  have hq : 0 < q := h.pos
  let c₀ : ℝ := -((c.Psi q).toReal + c.killing) / q
  have hc₀ : 0 < c₀ := by
    have hk0 : (c.killing : ℝ) = 0 := by rw [h.killing_eq]; simp
    have hneg : (c.Psi q).toReal + (c.killing : ℝ) < 0 := by
      simpa [hk0] using hPsi_lt
    exact div_pos (neg_pos.mpr hneg) hq
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => ξ ω t + c₀ * (t : ℝ)
  have hY0 : ∀ ω, Y 0 ω = 0 := by
    intro ω
    simp [Y, hξ.zero]
  have hYright : ∀ᵐ ω ∂μ, IsRightContinuous fun t : ℝ≥0 => Y t ω := by
    filter_upwards [ae_of_all _ hξ.cadlag] with ω hω
    exact hω.isRightContinuous.add (continuous_const.mul NNReal.continuous_coe).isRightContinuous
  let F := SelfSimilarMarkovChains.pathFiltration (fun t ω => ξ ω t) hξ.measurable
  have hW : Supermartingale (fun t ω => Real.exp (q * Y t ω)) F μ := by
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have hmeas : Measurable[F t] (fun ω => ξ ω t) := current_measurable_driver hξ t
      change StronglyMeasurable[F t] (fun ω => Real.exp (q * Y t ω))
      have hYexp : (fun ω => Real.exp (q * Y t ω)) =
          fun ω => Real.exp (q * ξ ω t + q * (c₀ * (t : ℝ))) := by
        funext ω
        congr 1
        simp [Y]
        ring
      rw [hYexp]
      exact (((hmeas.const_mul q).add_const (q * (c₀ * (t : ℝ)))).exp).stronglyMeasurable
    · intro s t hst
      have h1 := condExp_exp_driver hξ hq.le hPsi_ne_top hst
      have hfun : (fun ω => Real.exp (q * Y t ω)) =
          fun ω => Real.exp (q * c₀ * (t : ℝ)) * Real.exp (q * ξ ω t) := by
        funext ω
        rw [← Real.exp_add]
        congr 1
        simp [Y]
        ring
      have hfun_s : (fun ω => Real.exp (q * Y s ω)) =
          fun ω => Real.exp (q * c₀ * (s : ℝ)) * Real.exp (q * ξ ω s) := by
        funext ω
        rw [← Real.exp_add]
        congr 1
        simp [Y]
        ring
      simp only [hfun, hfun_s]
      have hce : μ[fun ω => Real.exp (q * c₀ * (t : ℝ)) * Real.exp (q * ξ ω t) | F s] =ᵐ[μ]
          fun ω => Real.exp (q * c₀ * (t : ℝ)) *
            μ[fun ω => Real.exp (q * ξ ω t) | F s] ω := by
        have h := condExp_smul (μ := μ) (Real.exp (q * c₀ * (t : ℝ)))
          (fun ω => Real.exp (q * ξ ω t)) (F s)
        have hsmul : (Real.exp (q * c₀ * (t : ℝ)) • fun ω => Real.exp (q * ξ ω t)) =
            fun ω => Real.exp (q * c₀ * (t : ℝ)) * Real.exp (q * ξ ω t) := by
          funext ω
          simp [smul_eq_mul]
        have hsmul' : (Real.exp (q * c₀ * (t : ℝ)) •
              μ[fun ω => Real.exp (q * ξ ω t) | F s]) =
            fun ω => Real.exp (q * c₀ * (t : ℝ)) *
              μ[fun ω => Real.exp (q * ξ ω t) | F s] ω := by
          funext ω
          simp [smul_eq_mul]
        rw [hsmul, hsmul'] at h
        exact h
      filter_upwards [hce, h1] with ω hω1 hω2
      rw [hω1, hω2]
      have hc₀q : q * c₀ = -((c.Psi q).toReal + c.killing) := by
        dsimp [c₀]
        field_simp [hq.ne']
      have hexp_eq : Real.exp (q * c₀ * (t : ℝ)) * (Real.exp (q * ξ ω s) *
            Real.exp (((t : ℝ) - s) * ((c.Psi q).toReal + c.killing))) =
          Real.exp (q * c₀ * (s : ℝ)) * Real.exp (q * ξ ω s) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hc₀q]
        have hts : ((t : ℝ) - s) = (t : ℝ) - (s : ℝ) := rfl
        rw [hts]
        ring
      exact le_of_eq hexp_eq
    · intro t
      have hfun : (fun ω => Real.exp (q * Y t ω)) =
          fun ω => Real.exp (q * c₀ * (t : ℝ)) * Real.exp (q * ξ ω t) := by
        funext ω
        rw [← Real.exp_add]
        congr 1
        simp [Y]
        ring
      simpa only [hfun] using (integrable_exp_driver hξ hq.le hPsi_ne_top t).const_mul _
  have hbound (n : ℕ) : μ.real {ω | ∃ t : ℝ≥0, (n : ℝ) < Y t ω} ≤ Real.exp (-(q * (n : ℝ))) := by
    have := BGW.Probability.TimeChange.measureReal_exists_lt_le_exp hq.le hW
      (ae_of_all _ hY0) hYright (n : ℝ)
    simpa using this
  have hbad0 : μ.real {ω | ∀ n : ℕ, ∃ t : ℝ≥0, (n : ℝ) < Y t ω} = 0 := by
    apply le_antisymm _ measureReal_nonneg
    have hlim : Tendsto (fun n : ℕ => Real.exp (-(q * (n : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => -(q * (n : ℝ))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop hq
            (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
      exact Real.tendsto_exp_atBot.comp h1
    apply ge_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    refine (measureReal_mono (show {ω | ∀ n : ℕ, ∃ t : ℝ≥0, (n : ℝ) < Y t ω} ⊆
      {ω | ∃ t : ℝ≥0, (n : ℝ) < Y t ω} from fun ω hω => hω n)).trans ?_
    exact hbound n
  have hgood : ∀ᵐ ω ∂μ, ¬ (∀ n : ℕ, ∃ t : ℝ≥0, (n : ℝ) < Y t ω) := by
    rw [ae_iff]
    have h0 : μ {ω | ¬ ¬ (∀ n : ℕ, ∃ t : ℝ≥0, (n : ℝ) < Y t ω)} = 0 := by
      simpa using (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hbad0
    exact h0
  filter_upwards [hgood] with ω hω
  push Not at hω
  obtain ⟨N, hN⟩ := hω
  refine tendsto_atBot_mono (fun t => ?_)
    (show Tendsto (fun t : ℝ≥0 => (N : ℝ) - c₀ * (t : ℝ)) atTop atBot by
      have hc : 0 < c₀ := hc₀
      apply tendsto_atBot.mpr
      intro r
      have hlim := (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hc
      filter_upwards [tendsto_atTop.mp hlim ((N : ℝ) - r)] with t ht
      change (N : ℝ) - r ≤ c₀ * (t : ℝ) at ht
      linarith)
  have hh := hN t
  dsimp only [Y] at hh
  linarith

/-! ## Càdlàg regularity of cells -/

theorem cellProcess_unit_top_eq_lamperti {α : ℝ} {y : Path} (hy : IsCadlag y) (t : ℝ≥0) :
    cellProcess α 1 y ⊤ t = PlanarMapsGrowthFragmentations.lamperti (-α) y t := by
  rw [N5.cellProcess_eq_inverse hy one_pos t]
  have hcs : N5.clockScale α 1 = 1 := by simp [N5.clockScale]
  rw [hcs, one_mul]
  unfold PlanarMapsGrowthFragmentations.lamperti
  rw [N5.lampertiTotal_top]
  split_ifs with h
  · simp only [one_mul]
    rfl
  · rfl

theorem isCadlag_cellProcess_top_of_tendsto_atBot {α x : ℝ} {y : Path} (hy : IsCadlag y)
    (hx : 0 ≤ x) (hbot : Tendsto y atTop atBot) :
    IsCadlag (cellProcess α x y ⊤) := by
  have hunit : IsCadlag (cellProcess α 1 y ⊤) := by
    have heq : cellProcess α 1 y ⊤ = PlanarMapsGrowthFragmentations.lamperti (-α) y := by
      funext t
      exact cellProcess_unit_top_eq_lamperti hy t
    rw [heq]
    exact PlanarMapsGrowthFragmentations.LampertiPath.isCadlag_lamperti hy hbot
  rcases hx.eq_or_lt with rfl | hxpos
  · have heq : cellProcess α 0 y ⊤ = fun _ => 0 := by
      funext t
      simp [cellProcess]
    rw [heq]
    exact IsCadlag.const
  · have heq : cellProcess α x y ⊤ =
        fun t : ℝ≥0 => x * cellProcess α 1 y ⊤ ((x ^ α).toNNReal * t) := by
      funext t
      simpa only [mul_one] using N28.cellProcess_scale (α := α) (m := x) hxpos 1 y ⊤ t
    rw [heq]
    exact isCadlag_mul_comp hunit (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hxpos α))

theorem IsStanding.ae_cell_cadlag (h : IsStanding c ωm ωp) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving c ξ ζ μ)
    (α : ℝ) :
    ∀ᵐ ω ∂μ, ∀ u : Ulam, IsCadlag (cell α 1 (ξ ω) (ζ ω) u) := by
  have hbot : ∀ᵐ ω ∂μ, ∀ u : Ulam, Tendsto (ξ ω u) atTop atBot :=
    ae_all_iff.mpr fun u => h.ae_tendsto_atBot_driver (hξ.isDriver u)
  have hlife : ∀ᵐ ω ∂μ, ∀ u : Ulam, ζ ω u = ⊤ := by
    rw [ae_all_iff]
    intro u
    exact DriverLLN.ae_lifetime_eq_top c (fun ω => ξ ω u) (fun ω => ζ ω u) μ (hξ.isDriver u) h.killing_eq
  filter_upwards [hbot, hlife] with ω hbotω hlifeω u
  have hcell : cell α 1 (ξ ω) (ζ ω) u =
      cellProcess α (N6.initialSize α 1 (ξ ω) (ζ ω) u) (ξ ω u) (ζ ω u) := by
    cases u <;> rfl
  rw [hcell, hlifeω u]
  exact isCadlag_cellProcess_top_of_tendsto_atBot ((hξ.isDriver u).cadlag ω)
    (N26.initialSize_nonneg zero_le_one (ξ ω) (ζ ω) u) (hbotω u)

theorem aemeasurable_cellSys_of_ae_cadlag {c : Characteristics} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving c ξ ζ μ)
    {α : ℝ} (hcad : ∀ᵐ ω ∂μ, ∀ u : Ulam, IsCadlag (cell α 1 (ξ ω) (ζ ω) u)) :
    AEMeasurable (fun ω => cellSys α 1 (ξ ω) (ζ ω)) μ := by
  classical
  obtain ⟨N, hN, hNmeas, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hcad)
  let g : Ω → CellSys := fun ω =>
    if hω : ω ∈ N then (fun _ : Ulam => (⟨0, IsCadlag.const⟩ : CPath))
    else fun u => (⟨cell α 1 (ξ ω) (ζ ω) u,
      (not_not.mp fun hbad => hω (hN (fun hall => hbad (hall u))))⟩ : CPath)
  have hg : Measurable g := by
    have hNconst : Measurable (fun _ : N => (fun _ : Ulam => (⟨0, IsCadlag.const⟩ : CPath))) :=
      measurable_const
    have hNc : Measurable (fun x : {x : Ω // x ∉ N} =>
        (fun u : Ulam => (⟨cell α 1 (ξ x.1) (ζ x.1) u,
          (not_not.mp fun hbad => x.2 (hN (fun hall => hbad (hall u))))⟩ : CPath))) := by
      rw [measurable_pi_iff]
      intro u
      apply Measurable.subtype_mk
      rw [measurable_pi_iff]
      intro s
      exact (N20.measurable_cell_eval hξ α 1 u s).comp measurable_subtype_coe
    exact Measurable.dite hNconst hNc hNmeas
  refine ⟨g, hg, ?_⟩
  have hae : ∀ᵐ ω ∂μ, ω ∉ N := by
    apply ae_iff.mpr
    simpa using hN0
  filter_upwards [hae] with ω hω
  have hcadω : ∀ u : Ulam, IsCadlag (cell α 1 (ξ ω) (ζ ω) u) :=
    fun u => not_not.mp fun hbad => hω (hN (fun hall => hbad (hall u)))
  have hgω : g ω = fun u : Ulam => (⟨cell α 1 (ξ ω) (ζ ω) u, hcadω u⟩ : CPath) := by
    simp [g, hω]
    rfl
  rw [hgω]
  funext u
  change toCPath (cell α 1 (ξ ω) (ζ ω) u) = ⟨cell α 1 (ξ ω) (ζ ω) u, hcadω u⟩
  exact toCPath_eq_of_cadlag (hcadω u)

theorem IsStanding.aemeasurable_cellSys (h : IsStanding c ωm ωp) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞} (hξ : IsCellDriving c ξ ζ μ)
    (α : ℝ) :
    AEMeasurable (fun ω => cellSys α 1 (ξ ω) (ζ ω)) μ :=
  aemeasurable_cellSys_of_ae_cadlag hξ (h.ae_cell_cadlag hξ α)

end GrowthFragmentationArea
