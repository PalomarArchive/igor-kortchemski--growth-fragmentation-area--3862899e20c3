/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Defs
public import GrowthFragmentationArea.Nodes.N1.Analysis
public import GrowthFragmentationMartingales.Statements.Section4

/-!
# Node N1: bridges from the standing assumptions to the hypotheses of the dependency

Under `IsStanding c ωm ωp` (Section 2 of arXiv:1908.07830): `ω₊` is an upper root in the sense of
`omega+` (`κ` finite near `ω₊`, differentiable there with `κ'(ω₊) > 0`), `c` is admissible, `ω₋`
is a lower root (Cramér's hypothesis `omega-`), the spine at `ω₊` and the cell drivers are not
lattice, the shifted characteristics at `ω₋` and `ω₊` exist, and `κ < 0` strictly between the roots.

Mathematical route: `κ` is convex on `[0, ∞)` and finite on `[ω₋, ω₊ + ε]` (convexity between
the finite values `κ(ω₋) = 0` and `κ(ω₊ + ε) < ∞`); it is differentiable on the interior of its
domain of finiteness (differentiation under the integral sign); it is strictly convex there since
`Λ((-∞, 0)) = ∞ > 0`; two distinct zeros of a strictly convex function force `κ < 0` between them
and `κ'(ω₊) > 0`. A lattice driver would have a.s. values in `hℤ`, which `Λ((-∞,0)) = ∞` forbids
(infinitely many jumps of size `< h` a.s.). The shifts come from `existsShift`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea

open GrowthFragmentationMartingales

variable {c : Characteristics} {ωm ωp : ℝ}

theorem IsStanding.kappa_ne_top_Icc (h : IsStanding c ωm ωp) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Icc ωm (ωp + ε), c.kappa q ≠ ⊤ := by
  exact N1.finite_interval h

theorem IsStanding.kappa_neg (h : IsStanding c ωm ωp) :
    ∀ q ∈ Ioo ωm ωp, c.kappa q < 0 := by
  intro q hq
  have hr := N1.kappaReal_neg h hq
  exact lt_of_not_ge fun hn => (not_lt_of_ge (EReal.toReal_nonneg hn)) hr

theorem IsStanding.isUpperRoot (h : IsStanding c ωm ωp) : c.IsUpperRoot ωp := by
  refine ⟨h.pos.trans h.lt, ?_, h.kappa_upper, N1.upper_hasDerivAt_pos h⟩
  obtain ⟨ε, hε, hfin⟩ := N1.finite_interval h
  have hn : Icc ωm (ωp + ε) ∈ 𝓝 ωp := Icc_mem_nhds h.lt (by linarith)
  filter_upwards [hn] with q hq
  exact hfin q hq

theorem IsStanding.isAdmissible (h : IsStanding c ωm ωp) : c.IsAdmissible ωp := by
  exact ⟨by rw [h.levy_Iio]; exact ENNReal.top_ne_zero, h.isUpperRoot⟩

theorem IsStanding.isLowerRoot (h : IsStanding c ωm ωp) : c.IsLowerRoot ωm ωp := by
  exact ⟨h.pos, h.lt, h.kappa_lower, fun _ hq => N1.kappa_ne_top_of_le h hq.1, h.rightDeriv⟩

theorem IsStanding.spineNonLattice (h : IsStanding c ωm ωp) : c.SpineNonLattice ωp := by
  exact GrowthFragmentationMartingales.N28.spineNonLattice_of_levy_Ioi_eq_zero
    h.isAdmissible h.levy_Ioi

theorem IsStanding.not_isLatticeProcess (h : IsStanding c ωm ωp) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ξ : Ω → Path} {ζ : Ω → ℝ≥0∞} (hξ : IsDriver c ξ ζ μ) :
    ¬ IsLatticeProcess ξ μ := by
  exact N1.not_lattice_of_standing h hξ

theorem IsStanding.exists_shift_lower (h : IsStanding c ωm ωp) :
    ∃ cm : Characteristics, cm.IsShiftOf c ωm := by
  apply GrowthFragmentationMartingales.existsShift_proof c ωm h.pos h.kappa_lower
  exact ⟨1, zero_lt_one, fun _ hq => N1.kappa_ne_top_of_le h hq.1⟩

theorem IsStanding.exists_shift_upper (h : IsStanding c ωm ωp) :
    ∃ cp : Characteristics, cp.IsShiftOf c ωp := by
  apply GrowthFragmentationMartingales.existsShift_proof c ωp (h.pos.trans h.lt) h.kappa_upper
  exact ⟨1, zero_lt_one, fun _ hq => N1.kappa_ne_top_of_le h (h.lt.le.trans hq.1)⟩

end GrowthFragmentationArea
