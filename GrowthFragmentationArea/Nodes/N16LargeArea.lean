/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N12Tails
public import GrowthFragmentationArea.Nodes.N13Martingale
public import GrowthFragmentationArea.Nodes.N15Scaling
public import GrowthFragmentationArea.Statements.Section4
public import GrowthFragmentationArea.Nodes.N16.Assembly

/-!
# Node N16: Corollary 4.5 (conditioning on a large area), corrected

`corollary4_5_of` assumes the frozen `Theorem1_2`, `Theorem4_1`, `Corollary4_2` and `Corollary3_7`. Route: (i) `a(ℬ(n), r)/a(r) → 𝓜⁺(n)` in `L¹`: pointwise `liminf` from Corollary 3.7 and Theorem 1.2-type asymptotics, expectations equal (`𝓔 a(ℬ(n), r) = a(r)`, `𝓔 𝓜⁺(n) = 1`), then Scheffé's lemma (`tendsto_integral_abs_sub_of_liminf`-type: nonnegative functions with converging integrals and pointwise liminf ≥ limit converge in `L¹`); (ii)–(iv) from (i) and the Doob formula of `IsAreaConditioning`; (iv) by Fatou.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

theorem corollary4_5_of (h12 : Theorem1_2) (h41 : Theorem4_1) (h42 : Corollary4_2)
    (h37 : Corollary3_7) : Corollary4_5 := by
  intro c ωm ωp α h Ω _ μ ξ ζ hξ K hK n
  have _ := h42
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simpa [N16.lik, N16.upperMart] using
      N16.integrable_lik_sub (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ) (n := n) h41 h hξ hr
  · simpa [N16.lik, N16.upperMart] using
      N16.tendsto_integral_abs_sub_lik (α := α) (ωm := ωm) h12 h41 h37 h hξ n
  · simpa [N16.lik, N16.upperMart] using
      N16.tendsto_sup_tv_of_l1 (α := α) (ωm := ωm) (ωp := ωp) (ξ := ξ) (ζ := ζ) (n := n)
        h41 h hξ K hK
        (N16.tendsto_integral_abs_sub_lik (α := α) (ωm := ωm) h12 h41 h37 h hξ n)
  · intro G hG hGb
    have hconv := N16.tendsto_integral_lik_mul (α := α) (ωm := ωm) h12 h41 h37 h hξ n hG hGb
    have h := hconv.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (N16.integral_G_KR_eq (α := α) (ωm := ωm) (ξ := ξ) (ζ := ζ) (n := n)
        h41 h hξ K hK hr hG hGb).symm)
    simpa [N16.upperMart] using h
  · intro G hG
    simpa [N16.upperMart] using
      N16.lintegral_le_liminf_K (α := α) (ωm := ωm) h12 h41 h37 h hξ K hK n G hG

end GrowthFragmentationArea
