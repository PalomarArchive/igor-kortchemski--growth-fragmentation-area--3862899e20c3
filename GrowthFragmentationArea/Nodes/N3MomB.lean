/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N1Bridges
public import GrowthFragmentationArea.Nodes.N3.FirstMark
public import GrowthFragmentationMartingales.Proofs.Entrance.CycleLaw
public import GrowthFragmentationMartingales.Proofs.DriverLLN.Basic

/-!
# Node N3: negative moments of the largest jump (`E:mom-b`)

Under `IsStanding c ωm ωp` and a cell driving of `c`: the Eve cell `X = 𝒳_∅` (started from `1`)
makes infinitely many negative jumps almost surely, and the largest one,
`γ₁^{1/ω₋} = sup_t |ΔX(t)|` (rank `0` in the dependency's ranking), has negative moments of every
order: `𝓔₁(γ₁^{-b}) < ∞` for every `b > 0` (`E:mom-b`, proof of Theorem 1.1).

Route (source, proof of Theorem 1.1): the Lamperti time change does not alter the jump sizes, so
`sup_t |ΔX(t)| = sup_t |Δ e^{ξ}(t)|` for the driver `ξ` (no killing). For `y < 0`, the first time
`T(y)` of a jump `Δξ < y` is exponential with parameter `Λ̄(y) = Λ((-∞, y))`, independent of the
process `ξ_y` with those jumps removed; `sup |Δe^ξ| ≥ (1 - e^y) exp(ξ_y(T(y)))`, and
`E(exp(-b ω₋ ξ_y(T(y)))) = 1/(Λ̄(y) - Ψ_y(-b ω₋)) < ∞` once `Λ̄(y) > Ψ_y(-bω₋)`, which holds for
`y` close to `0` since `Λ̄(y) → ∞` and `y ↦ Ψ_y(q)` is non-increasing (with the numerator `Λ̄`
of the source's display restored).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales
open N4 N5 N6 N13 N17 BGW.Skorokhod
open PlanarMapsGrowthFragmentations.Xi (signedJump)

variable {c : Characteristics} {ωm ωp α : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}

/-- The Eve cell makes infinitely many negative jumps: every rank is attained, almost surely. -/
theorem IsStanding.ae_negJumpSize_pos (h : IsStanding c ωm ωp) (hξ : IsCellDriving c ξ ζ μ) :
    ∀ᵐ ω ∂μ, ∀ j : ℕ, 0 < negJumpSize (cell α 1 (ξ ω) (ζ ω) []) j := by
  let hξ0 : IsDriver c (fun ω => ξ ω []) (fun ω => ζ ω []) μ := hξ.isDriver []
  obtain ⟨y, hy, hnz⟩ := N3.exists_neg_cutoff h.levy_Iio
  have hcy_kill : (truncatedCharacteristics c y).killing = 0 := h.killing_eq
  have hcy_pos : (truncatedCharacteristics c y).levy (Ioi 0) = 0 :=
    truncatedCharacteristics_levy_Ioi hy h.levy_Ioi
  have hr : 0 < (c.levy (Iio y)).toReal :=
    ENNReal.toReal_pos hnz (levy_Iio_lt_top c hy).ne
  obtain ⟨E, mE, ν, η, ζ', hη⟩ := exists_driver (truncatedCharacteristics c y)
  let _ : IsProbabilityMeasure ν := hη.isProbabilityMeasure
  let M : ProbabilityMeasure ℝ := levyBelowProb c y hy hnz
  have hMneg : ∀ᵐ z ∂(M : Measure ℝ), z < 0 := N3.levyBelowProb_ae_lt_zero hy hnz
  let r : ℝ := (c.levy (Iio y)).toReal
  have hΨ : ∀ q ≥ (0 : ℝ), c.Psi q =
      (truncatedCharacteristics c y).Psi q +
        ((r * ∫ z, (Real.exp (q * z) - 1) ∂(M : Measure ℝ) : ℝ) : EReal) := by
    intro q hq
    exact psi_eq_truncated_add_prob hy hnz hq
  let ν' : Measure (E × ((ℕ → ℝ) × (ℕ → ℝ))) := ν.prod (markedSwitchLaw M)
  let ξ' : E × ((ℕ → ℝ) × (ℕ → ℝ)) → Path := fun p => markedSpinePath η r p
  have hξ' : IsDriver c ξ' (fun _ => ⊤) ν' :=
    C67.isDriver_add_marked_negative hη hcy_kill h.killing_eq hr M hMneg hΨ
  -- infinite negative jumps of the constructed driver
  have hinf_driver : ∀ᵐ p ∂ν', {s : ℝ≥0 | 0 < s ∧ signedJump (ξ' p) s < 0}.Infinite :=
    N3.ae_infinite_neg_jumps_markedSpine hη hcy_pos hr M hMneg
  have hinf_cell : ∀ᵐ p ∂ν',
      {s : ℝ≥0 | 0 < negJump (cellProcess α 1 (ξ' p) ⊤) s}.Infinite := by
    filter_upwards [hinf_driver] with p hp
    have hcad : IsCadlag (ξ' p) := hξ'.cadlag p
    have hinj : Function.Injective (eventTime α 1 (ξ' p)) :=
      (eventTime_strictMono hcad one_pos).injective
    have hsub : (eventTime α 1 (ξ' p)) '' {s : ℝ≥0 | 0 < s ∧ signedJump (ξ' p) s < 0} ⊆
        {s : ℝ≥0 | 0 < negJump (cellProcess α 1 (ξ' p) ⊤) s} := by
      rintro t ⟨s, ⟨hs0, hsj⟩, rfl⟩
      have hpos : 0 < negJump (cellProcess α 1 (ξ' p) ⊤) (eventTime α 1 (ξ' p) s) :=
        (N5.negJump_eventTime_pos_iff hcad one_pos hs0 (by simp)).mpr hsj
      exact hpos
    exact (hp.image hinj.injOn).mono hsub
  -- finite jump power sum at the lower root
  have hroot : c.IsRoot ωm := ⟨h.pos.le, h.kappa_lower⟩
  have hnegLev : c.levy (Iio 0) ≠ 0 := by
    rw [h.levy_Iio]
    exact ENNReal.top_ne_zero
  have hfin_driver : ∀ᵐ p ∂ν', driverJumpPowerSum ωm (ξ' p) ⊤ ⊤ ≠ ⊤ := by
    have hmeas : Measurable (fun p => driverJumpPowerSum ωm (ξ' p) ⊤ ⊤) :=
      (N5.measurable_driverJumpPowerSum ωm ⊤).comp
        (measurable_const.prodMk (N4.measurable_driverPath hξ'))
    have hint := N5.lintegral_driverJumpPowerSum_top hξ' hroot hnegLev
    filter_upwards [ae_lt_top hmeas (by rw [hint]; exact ENNReal.one_ne_top)] with p hp
    exact hp.ne
  have hfin_cell : ∀ᵐ p ∂ν',
      jumpPowerSum (cellProcess α 1 (ξ' p) ⊤) ωm ⊤ ≠ ⊤ := by
    filter_upwards [hfin_driver] with p hp
    have heq := N5.jumpPowerSum_top_eq_driver (α := α) (x := 1) (ζ := ⊤) (y := ξ' p)
      (hξ'.cadlag p) one_pos ωm
    rw [heq]
    simpa using hp
  -- every rank is attained
  have hranked : ∀ᵐ p ∂ν', ∀ j : ℕ,
      ∃ s : ℝ≥0, IsRankedNegJump (cellProcess α 1 (ξ' p) ⊤) j s := by
    filter_upwards [hinf_cell, hfin_cell] with p hpi hpf
    exact N3.forall_exists_isRankedNegJump_of_infinite h.pos hpf hpi
  have hprop' : ∀ᵐ p ∂ν', ∀ j : ℕ,
      0 < negJumpSize (cellProcess α 1 (ξ' p) ⊤) j := by
    filter_upwards [hranked] with p hp j
    obtain ⟨s, hs⟩ := hp j
    rw [N6.negJumpSize_of_rank hs]
    exact hs.1
  -- transfer from the constructed driver to the original one
  have hlaw : μ.map (N4.driverPath hξ0) = ν'.map (N4.driverPath hξ') :=
    N17.map_driverPath_eq hξ0 hξ'
  let P : DLoc → Prop := fun d => ∀ j : ℕ, 0 < negJumpSize (cellProcess α 1 d.1 ⊤) j
  have hPmeas : MeasurableSet {d : DLoc | P d} := by
    have hmeas_j (j : ℕ) : MeasurableSet {d : DLoc |
        0 < negJumpSize (cellProcess α 1 d.1 ⊤) j} := by
      exact measurableSet_lt measurable_const
        (measurable_ranked_cellProcess (x := fun _ : DLoc => 1) measurable_const
          measurable_id measurable_const α j).2
    have hset : {d : DLoc | P d} = ⋂ j : ℕ, {d : DLoc | 0 < negJumpSize (cellProcess α 1 d.1 ⊤) j} := by
      ext d
      simp [P]
    rw [hset]
    exact MeasurableSet.iInter hmeas_j
  have hae' : ∀ᵐ d ∂(ν'.map (N4.driverPath hξ')), P d :=
    (ae_map_iff (N4.measurable_driverPath hξ').aemeasurable hPmeas).2 hprop'
  have hae0_map : ∀ᵐ d ∂(μ.map (N4.driverPath hξ0)), P d := by
    rw [hlaw]
    exact hae'
  have hae0 : ∀ᵐ ω ∂μ, P (N4.driverPath hξ0 ω) :=
    (ae_map_iff (N4.measurable_driverPath hξ0).aemeasurable hPmeas).1 hae0_map
  filter_upwards [hae0, DriverLLN.ae_lifetime_eq_top c (fun ω => ξ ω []) (fun ω => ζ ω []) μ
    hξ0 h.killing_eq] with ω hω hζ
  intro j
  have hωj := hω j
  change 0 < negJumpSize (cellProcess α 1 (ξ ω []) (ζ ω [])) j
  rw [hζ]
  exact hωj

/-- `E:mom-b`: negative moments of every order of the largest jump of the Eve cell. -/
theorem IsStanding.lintegral_largestJump_rpow_neg_lt_top (h : IsStanding c ωm ωp)
    (hξ : IsCellDriving c ξ ζ μ) {b : ℝ} (hb : 0 < b) :
    ∫⁻ ω, ENNReal.ofReal (negJumpSize (cell α 1 (ξ ω) (ζ ω) []) 0) ^ (-b) ∂μ < ⊤ := by
  have hξ0 : IsDriver c (fun ω => ξ ω []) (fun ω => ζ ω []) μ := hξ.isDriver []
  obtain ⟨y, hy, hnz, hrate⟩ :=
    N3.exists_cutoff_exponent_lt_rate h.levy_Iio h.levy_Ioi h.killing_eq (neg_nonpos.mpr hb.le)
  let r := (c.levy (Iio y)).toReal
  have hr : 0 < r := ENNReal.toReal_pos hnz (levy_Iio_lt_top c hy).ne
  let M := levyBelowProb c y hy hnz
  have hM : ∀ᵐ z ∂(M : Measure ℝ), z < y := by
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Iio) _
  obtain ⟨E, mE, ν, η, ζ', hη⟩ := exists_driver (truncatedCharacteristics c y)
  let ν' := ν.prod (markedSwitchLaw M)
  let ξ' := markedSpinePath η r
  have hξ' : IsDriver c ξ' (fun _ => ⊤) ν' :=
    C67.isDriver_add_marked_negative hη h.killing_eq h.killing_eq hr M
      (N3.levyBelowProb_ae_lt_zero hy hnz) (fun _ hq => psi_eq_truncated_add_prob hy hnz hq)
  have hlaw : μ.map (N4.driverPath hξ0) = ν'.map (N4.driverPath hξ') :=
    N17.map_driverPath_eq hξ0 hξ'
  let J (d : DLoc) := negJumpSize (cellProcess α 1 d.1 ⊤) 0
  have hJ : Measurable J :=
    (measurable_ranked_cellProcess (x := fun _ : DLoc => 1) measurable_const
      measurable_id measurable_const α 0).2
  have hζ := DriverLLN.ae_lifetime_eq_top c (fun ω => ξ ω []) (fun ω => ζ ω []) μ hξ0 h.killing_eq
  have horig : ∀ᵐ ω ∂μ, 0 < J (N4.driverPath hξ0 ω) := by
    filter_upwards [h.ae_negJumpSize_pos (α := α) hξ, hζ] with ω hω hζω
    have hj := hω 0
    change 0 < negJumpSize (cellProcess α 1 (ξ ω []) (ζ ω [])) 0 at hj
    change 0 < negJumpSize (cellProcess α 1 (ξ ω []) ⊤) 0
    simpa only [hζω] using hj
  have hmap : ∀ᵐ d ∂(ν'.map (N4.driverPath hξ')), 0 < J d := by
    rw [← hlaw]
    exact (ae_map_iff (N4.measurable_driverPath hξ0).aemeasurable
      (measurableSet_lt measurable_const hJ)).2 horig
  have hJpos : ∀ᵐ p ∂ν', 0 < J (N4.driverPath hξ' p) :=
    (ae_map_iff (N4.measurable_driverPath hξ').aemeasurable
      (measurableSet_lt measurable_const hJ)).1 hmap
  let F (d : DLoc) := ENNReal.ofReal (J d) ^ (-b)
  have hF : Measurable F := ENNReal.continuous_rpow_const.measurable.comp hJ.ennreal_ofReal
  calc
    _ = ∫⁻ ω, F (N4.driverPath hξ0 ω) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hζ] with ω hζω
      change ENNReal.ofReal (negJumpSize (cellProcess α 1 (ξ ω []) (ζ ω [])) 0) ^ (-b) =
        ENNReal.ofReal (negJumpSize (cellProcess α 1 (ξ ω []) ⊤) 0) ^ (-b)
      rw [hζω]
    _ = ∫⁻ p, F (N4.driverPath hξ' p) ∂ν' := by
      rw [← lintegral_map hF (N4.measurable_driverPath hξ0), hlaw,
        lintegral_map hF (N4.measurable_driverPath hξ')]
    _ < ⊤ := by
      let K := ENNReal.ofReal ((1 - Real.exp y) ^ (-b))
      let G (p : E × ((ℕ → ℝ) × (ℕ → ℝ))) :=
        ENNReal.ofReal (Real.exp ((-b) * η p.1 (firstSwitch r p.2.1)))
      have hG : Measurable G :=
        ((DLoc.measurable_eval₂.comp (((N4.measurable_driverPath hη).comp measurable_fst).prodMk
          ((measurable_firstSwitch r).comp measurable_snd.fst))).const_mul (-b)).exp.ennreal_ofReal
      have hbound : ∀ᵐ p ∂ν', F (N4.driverPath hξ' p) ≤ K * G p := by
        filter_upwards [hJpos, N3.ae_firstSwitch_jump_lower hη
          (truncatedCharacteristics_levy_Ioi hy h.levy_Ioi) hr hy M hM α] with p hp hdrop
        let f := cellProcess α 1 (ξ' p) ⊤
        let t := firstSwitch r p.2.1
        have hrank : ∃ s, IsRankedNegJump f 0 s := by
          by_contra hn
          exact hp.ne' (N20.negJumpSize_eq_zero_of_unranked hn)
        obtain ⟨s, hs⟩ := hrank
        have hmax : ∀ u, negJump f u ≤ negJumpSize f 0 := by
          intro u
          rw [N6.negJumpSize_of_rank hs]
          by_contra! hlt
          have he : {v | negJump f s < negJump f v ∨ (negJump f v = negJump f s ∧ s < v)} = ∅ :=
            Set.encard_eq_zero.mp (by simpa using hs.2)
          have hu : u ∈ {v | negJump f s < negJump f v ∨ (negJump f v = negJump f s ∧ s < v)} :=
            Or.inl hlt
          rw [he] at hu
          exact hu
        have hC : 0 < 1 - Real.exp y := sub_pos.mpr (Real.exp_lt_one_iff.mpr hy)
        have hL : 0 < (1 - Real.exp y) * Real.exp (η p.1 t) := mul_pos hC (Real.exp_pos _)
        have hle : (1 - Real.exp y) * Real.exp (η p.1 t) ≤ negJumpSize f 0 :=
          hdrop.trans (hmax _)
        change ENNReal.ofReal (negJumpSize f 0) ^ (-b) ≤ K * G p
        rw [ENNReal.ofReal_rpow_of_pos (hL.trans_le hle)]
        refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hL hle (neg_nonpos.mpr hb.le))).trans ?_
        dsimp only [K, G]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC.le _),
          Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm (-b)]
      refine (lintegral_mono_ae hbound).trans_lt ?_
      rw [lintegral_const_mul _ hG]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (N3.lintegral_exp_at_firstSwitch_lt_top hy h.levy_Ioi h.killing_eq hη hr hrate M)

end GrowthFragmentationArea
