/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N2Area
public import GrowthFragmentationArea.Nodes.N5bDecay
public import GrowthFragmentationArea.Nodes.N6SizeBias
public import GrowthFragmentationArea.Nodes.N10.Helpers
public import GrowthFragmentationArea.Nodes.N10.DensityPositive
public import GrowthFragmentationArea.Statements.Sections13

/-!
# Node N10: Theorem 1.2 (asymptotics of the density)

`theorem1_2_of` assumes the frozen `Lemma3_3` and `Lemma3_4`. It uses `lemma3_1_law_of theorem1_1_proof` (node N6, clauses 1–2 of Lemma 3.1) and not `Lemma3_1` or `lemma3_1_of`, whose tail clause is derived from Theorem 1.2. Route: the source's proof (via `a⁻(r) = r a(r)`, Lemma 3.4 (ii), (iii) and Lemma 3.3 (ii)); the tail constant from N2 (`exists_isTailConstant`, positivity of `C`) and BBCK `lemma2_3`. Positivity follows by applying the smoothing transform to the eventual
positivity supplied by the asymptotic formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

theorem theorem1_2_of (h33 : Lemma3_3) (h34 : Lemma3_4) : Theorem1_2 := by
  intro c ωm ωp α h Ω _ μ ξ ζ hξ
  have h11 : Theorem1_1 := theorem1_1_proof
  have : IsProbabilityMeasure μ := (hξ.isDriver []).isProbabilityMeasure
  -- Clause (i): existence and positivity of the tail constant.
  have hex : ∃ C : ℝ, 0 < C ∧ IsTailConstant α ωm ωp μ ξ ζ C :=
    h.exists_isTailConstant (α := α) hξ
  have hasym : ∀ C : ℝ, IsTailConstant α ωm ωp μ ξ ζ C →
      Tendsto (fun r : ℝ => areaDensity α ωm μ ξ ζ r / r ^ (-1 - ωp / ωm)) atTop
        (𝓝 (C * (ωp / ωm))) := by
    intro C hC
    obtain ⟨cm, hcm⟩ := h.exists_shift_lower (c := c) (ωm := ωm) (ωp := ωp)
    obtain ⟨cp, hcp⟩ := h.exists_shift_upper (c := c) (ωm := ωm) (ωp := ωp)
    obtain ⟨Ωm, mΩm, νm, ηm, ζm, Zm, hZm⟩ :=
      N10.exists_isAreaMarked (μ := μ) (c' := cm) (A := fun ω => area α 1 ωm (ξ ω) (ζ ω))
        (measurable_area hξ)
    obtain ⟨Ωp, mΩp, νp, ηp, ζp, Zp, hZp⟩ :=
      N10.exists_isAreaMarked (μ := μ) (c' := cp) (A := fun ω => area α 1 ωm (ξ ω) (ζ ω))
        (measurable_area hξ)
    let Am : Ωm → ℝ := fun w => (markedSum (expPath (ηm w)) ωm (Zm w) univ).toReal
    let ApE : ℝ → Ωp → ℝ≥0∞ := fun x w =>
      markedSum (expPath (ηp w)) ωm (Zp w) (Iio (passageAbove (ηp w) x))
    let ApR : ℝ → Ωp → ℝ := fun x w => (ApE x w).toReal
    let Avec : Ωm → ℝ := fun w =>
      (ENNReal.ofReal (Real.exp (-(ωm * pathSup (ηm w)))) *
        markedSum (expPath (ηm w)) ωm (Zm w) (Ici (supTime (ηm w)))).toReal
    let Pm : ℝ → ℝ := fun r => (νm {w | r < Am w}).toReal
    let Pvec : ℝ → ℝ := fun r => (νm {w | r < Avec w}).toReal
    let a := areaDensity α ωm μ ξ ζ
    let pstar : ℝ := ωp / ωm
    let q : ℝ := (ωp - ωm) / ωm
    -- Apply Lemma 3.4 to the two marked drivers.
    have h34' := h34 c cm cp ωm ωp α h hcm hcp Ω μ ξ ζ hξ
      Ωm νm ηm ζm Zm hZm Ωp νp ηp ζp Zp hZp
    have : IsProbabilityMeasure νm := hZm.isDriver.isProbabilityMeasure
    have : IsProbabilityMeasure νp := hZp.isDriver.isProbabilityMeasure
    -- The size-biased law of the marked sum.
    have hbiased : νm.map Am =
        volume.withDensity fun x => ENNReal.ofReal (x * a x) :=
      N10.map_markedSum_eq_biased h11 h hcm hξ hZm
    -- Tail constant in terms of `areaLaw`.
    have hC_areaLaw : Tendsto (fun r : ℝ => (areaLaw α ωm μ ξ ζ (Ioi r)).toReal /
        r ^ (-(ωp / ωm))) atTop (𝓝 C) := by
      refine hC.congr' ?_
      filter_upwards with r
      rw [areaLaw, Measure.map_apply (measurable_area hξ) measurableSet_Ioi]
      rfl
    -- Size-biased tail asymptotic from `E:tailA` by integration.
    have hPm_asym := N10.tendsto_biased_tail_of_tail h hξ h11 hZm hbiased hC_areaLaw
    -- The small-o control from Lemma 3.3 (ii).
    have hq_eq : q = pstar - 1 := by
      dsimp [q, pstar]
      field_simp [h.pos.ne']
    have hpstar1 : 1 < pstar := (lt_div_iff₀ h.pos).mpr (by simpa using h.lt)
    have hqpos : 0 < q := by rw [hq_eq]; linarith
    let σ : ℝ := if pstar < 3 / 2 then 1 else pstar - 1 / 2
    have hσ1 : 1 ≤ σ := by
      dsimp [σ]
      split_ifs with hc
      · exact le_rfl
      · linarith
    have hσp : σ < pstar := by
      dsimp [σ]
      split_ifs with hc
      · exact hpstar1
      · linarith
    have hqσ : q < σ := by
      rw [hq_eq]
      dsimp [σ]
      split_ifs with hc
      · linarith
      · linarith
    have h33' := h33 c cm cp ωm ωp α h hcm hcp Ω μ ξ ζ hξ
      Ωm νm ηm ζm Zm hZm Ωp νp ηp ζp Zp hZp σ hσ1 hσp
    have hL_exist : ∀ r : ℝ, 0 < r → ∃ L : ℝ, Tendsto (fun x : ℝ => (1 / x) *
        ((νp.prod νm) {q | r - Real.exp (x * ωm) * Am q.2 < (ApE x q.1).toReal ∧
          0 ≤ r - Real.exp (x * ωm) * Am q.2}).toReal) (𝓝[>] 0) (𝓝 L) := by
      intro r hr
      exact (h34'.2.1 r hr).imp fun L hL => hL.1
    obtain ⟨Lfun, hLtendsto, hLzero⟩ :=
      N10.tendsto_rpow_mul_limit_zero (Ap := ApE) (Am := Am) (ωm := ωm) (σ := σ) h33'.2 hL_exist
    -- Identity of Lemma 3.4 (ii).
    have h34_id : ∀ r : ℝ, 0 < r → r * ωm * (r * a r) =
        (ωp - ωm) * (Pm r - Pvec r) - Lfun r := by
      intro r hr
      obtain ⟨L, hLt, hId⟩ := h34'.2.1 r hr
      have hLeq : L = Lfun r := tendsto_nhds_unique hLt (hLtendsto r hr)
      rw [hId, hLeq]
    -- Limits of the three terms in the rescaled identity.
    have hPm_scaled : Tendsto (fun r : ℝ => r ^ q * Pm r) atTop (𝓝 (C * pstar / q)) := by
      have h'' : Tendsto (fun r : ℝ => Pm r / r ^ (1 - pstar)) atTop
          (𝓝 (C * pstar / (pstar - 1))) := by
        simpa [pstar, Pm, Am] using hPm_asym
      have h' : Tendsto (fun r : ℝ => Pm r / r ^ (1 - pstar)) atTop (𝓝 (C * pstar / q)) := by
        rw [hq_eq]
        exact h''

      refine h'.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have h1 : 1 - pstar = -q := by rw [hq_eq]; ring
      rw [h1, div_eq_mul_inv, Real.rpow_neg hr.le, inv_inv, mul_comm]
    have hPvec_scaled : Tendsto (fun r : ℝ => r ^ q * Pvec r) atTop (𝓝 0) := by
      have h' : Tendsto (fun r : ℝ => r ^ ((ωp - ωm) / ωm) * Pvec r) atTop (𝓝 0) := h34'.2.2
      simpa [q, Pvec, Avec] using h'
    have hL_scaled : Tendsto (fun r : ℝ => r ^ q * Lfun r) atTop (𝓝 0) := by
      have hrpow : Tendsto (fun r : ℝ => r ^ (-(σ - q))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have hprod := hrpow.mul hLzero
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      calc
        r ^ (-(σ - q)) * (r ^ σ * Lfun r) = (r ^ (-(σ - q)) * r ^ σ) * Lfun r := by
          rw [mul_assoc]
        _ = r ^ (-(σ - q) + σ) * Lfun r := by rw [← Real.rpow_add hr]
        _ = r ^ q * Lfun r := by rw [show -(σ - q) + σ = q by ring]
    have hlimit_rhs : Tendsto (fun r : ℝ =>
        ((ωp - ωm) / ωm) * (r ^ q * Pm r - r ^ q * Pvec r) -
          (1 / ωm) * (r ^ q * Lfun r)) atTop (𝓝 (C * pstar)) := by
      have h1 := (hPm_scaled.sub hPvec_scaled).const_mul ((ωp - ωm) / ωm)
      have h2 := hL_scaled.const_mul (1 / ωm)
      have h3 := h1.sub h2
      have hqval : ((ωp - ωm) / ωm) * (C * pstar / q) = C * pstar := by
        dsimp [q, pstar]
        have hωm : ωm ≠ 0 := h.pos.ne'
        have hωpωm : ωp - ωm ≠ 0 := ne_of_gt (sub_pos.mpr h.lt)
        field_simp [hωm, hωpωm]
      simpa [hqval] using h3
    -- Rescaled identity for `a`.
    have hF_eq : ∀ r : ℝ, 0 < r → a r * r ^ (1 + pstar) =
        ((ωp - ωm) / ωm) * (r ^ q * Pm r - r ^ q * Pvec r) -
          (1 / ωm) * (r ^ q * Lfun r) := by
      intro r hr
      have hmul := congrArg (fun z : ℝ => z * r ^ q / ωm) (h34_id r hr)
      have hLHS : (r * ωm * (r * a r)) * r ^ q / ωm = a r * r ^ (1 + pstar) := by
        rw [show 1 + pstar = q + 2 by rw [hq_eq]; ring,
          show q + 2 = q + (2 : ℝ) by norm_num, Real.rpow_add hr, Real.rpow_two]
        field_simp [h.pos.ne']
      have hRHS : ((ωp - ωm) * (Pm r - Pvec r) - Lfun r) * r ^ q / ωm =
          ((ωp - ωm) / ωm) * (r ^ q * Pm r - r ^ q * Pvec r) -
            (1 / ωm) * (r ^ q * Lfun r) := by
        field_simp [h.pos.ne']
      rw [hLHS, hRHS] at hmul
      exact hmul
    have hF : Tendsto (fun r : ℝ => a r * r ^ (1 + pstar)) atTop (𝓝 (C * pstar)) := by
      refine hlimit_rhs.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (hF_eq r hr).symm
    -- Convert to the stated form.
    have hF' : Tendsto (fun r : ℝ => a r * r ^ (1 + ωp / ωm)) atTop (𝓝 (C * (ωp / ωm))) := by
      simpa [pstar] using hF
    refine hF'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h1 : -1 - ωp / ωm = -(1 + ωp / ωm) := by ring
    rw [h1, Real.rpow_neg hr.le, div_inv_eq_mul]
  refine ⟨hex, hasym, ?_⟩
  obtain ⟨C, hC, htail⟩ := hex
  have hp : 0 < C * (ωp / ωm) := mul_pos hC (div_pos (h.pos.trans h.lt) h.pos)
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((hasym C htail).eventually (Ioi_mem_nhds hp))
  apply N10.areaDensity_pos_of_tail h hξ (R := max R 1) (zero_lt_one.trans_le (le_max_right _ _))
  intro x hx
  have hratio := hR x ((le_max_left _ _).trans hx)
  have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_right _ _).trans hx)
  exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hx0 _)).mp hratio

end GrowthFragmentationArea
