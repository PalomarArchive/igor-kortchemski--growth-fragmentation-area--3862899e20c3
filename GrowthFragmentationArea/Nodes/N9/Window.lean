/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N7.MarkLaw
public import GrowthFragmentationMartingales.Proofs.L32.JumpTransport

/-!
# Shrinking-window limits for ranked marked sums

For a nonnegative function `f : ℝ≥0 → ℝ` with finite total `m`-power of values and windows
`Ioi (t n)` decreasing to `Ici v`, the ranked sums converge. The proof uses the finite
`m`-power sum to show that the largest value in `(t n, v)` tends to `0`, whence the ranks of
the values in the limit window stabilise eventually.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N9

open GrowthFragmentationMartingales
open GrowthFragmentationArea.N7

/-- The value of rank `j` of a function `f : ℝ≥0 → ℝ`, or `0` if there is no such rank. -/
noncomputable def rankedVal (f : ℝ≥0 → ℝ) (j : ℕ) : ℝ :=
  open Classical in if h : ∃ t, IsRankedIn f j t then f h.choose else 0

theorem rankedVal_pos_iff {f : ℝ≥0 → ℝ} (j : ℕ) :
    0 < rankedVal f j ↔ ∃ t, IsRankedIn f j t := by
  classical
  unfold rankedVal
  split_ifs with h
  · constructor
    · intro _
      exact h
    · intro _
      exact h.choose_spec.1
  · constructor
    · intro hlt
      exact (lt_irrefl 0 hlt).elim
    · intro hh
      exact (h hh).elim

theorem isRankedIn_unique {f : ℝ≥0 → ℝ} {j : ℕ} {s t : ℝ≥0}
    (hs : IsRankedIn f j s) (ht : IsRankedIn f j t) : s = t := by
  have hssub {a b : ℝ≥0} (hab : b ∈ {u | f a < f u ∨ (f u = f a ∧ a < u)}) :
      ({u | f b < f u ∨ (f u = f b ∧ b < u)} : Set ℝ≥0) ⊂
        {u | f a < f u ∨ (f u = f a ∧ a < u)} := by
    have hnot : b ∉ ({u | f b < f u ∨ (f u = f b ∧ b < u)} : Set ℝ≥0) := by simp
    refine Set.ssubset_iff_exists.mpr ⟨fun r hr => ?_, ⟨b, hab, hnot⟩⟩
    rcases hab with hab | ⟨hab, hab'⟩ <;> rcases hr with hr | ⟨hr, hr'⟩
    · exact Or.inl (hab.trans hr)
    · exact Or.inl (hr ▸ hab)
    · exact Or.inl (hab ▸ hr)
    · exact Or.inr ⟨hr.trans hab, hab'.trans hr'⟩
  have hd {a b : ℝ≥0}
      (ha : (({u | f a < f u ∨ (f u = f a ∧ a < u)} : Set ℝ≥0).encard) = j)
      (hb : (({u | f b < f u ∨ (f u = f b ∧ b < u)} : Set ℝ≥0).encard) = j)
      (hab : b ∈ {u | f a < f u ∨ (f u = f a ∧ a < u)}) : False :=
    ((finite_of_encard_eq_coe hb).encard_lt_encard (hssub hab)).ne (hb.trans ha.symm)
  rcases lt_trichotomy (f s) (f t) with h | h | h
  · exact (hd hs.2 ht.2 (Or.inl h)).elim
  · rcases lt_trichotomy s t with hst | hst | hst
    · exact (hd hs.2 ht.2 (Or.inr ⟨h.symm, hst⟩)).elim
    · exact hst
    · exact (hd ht.2 hs.2 (Or.inr ⟨h, hst⟩)).elim
  · exact (hd ht.2 hs.2 (Or.inl h)).elim

theorem rankedVal_eq_of_rankedIn {f : ℝ≥0 → ℝ} {j : ℕ} {t : ℝ≥0}
    (ht : IsRankedIn f j t) : rankedVal f j = f t := by
  classical
  unfold rankedVal
  rw [dite_eq_left ⟨t, ht⟩]
  exact congrArg f (isRankedIn_unique (Exists.choose_spec ⟨t, ht⟩) ht)

theorem rankedVal_nonneg {f : ℝ≥0 → ℝ} (hf0 : ∀ s, 0 ≤ f s) (j : ℕ) : 0 ≤ rankedVal f j := by
  classical
  unfold rankedVal
  split_ifs with h
  · exact hf0 _
  · exact le_rfl

/-- If the total `m`-power of values is finite, every positive value has a finite rank. -/
theorem exists_isRankedIn_of_tsum_ne_top {f : ℝ≥0 → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hf : (∑' s : ℝ≥0, ENNReal.ofReal (f s ^ m)) ≠ ⊤) {s : ℝ≥0} (hs : 0 < f s) :
    ∃ j : ℕ, IsRankedIn f j s := by
  let c := ENNReal.ofReal (f s ^ m)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs m)).ne'
  have hfinite : ({r : ℝ≥0 | f s < f r ∨ (f r = f s ∧ s < r)} : Set ℝ≥0).Finite := by
    have hw : ∀ r ∈ ({r : ℝ≥0 | f s < f r ∨ (f r = f s ∧ s < r)} : Set ℝ≥0),
        c ≤ ENNReal.ofReal (f r ^ m) := by
      intro r hr
      have hle : f s ≤ f r := hr.elim le_of_lt (fun h => h.1.ge)
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hs.le hle hm)
    exact (ENNReal.finite_const_le_of_tsum_ne_top (a := fun r => ENNReal.ofReal (f r ^ m)) hf hc).subset
      (fun r hr => hw r hr)
  obtain ⟨j, hj⟩ := hfinite.exists_encard_eq_coe
  exact ⟨j, hs, hj⟩

/-- The ranked values are the positive values of `f`, each once. -/
theorem tsum_rankedVal_eq_tsum {f : ℝ≥0 → ℝ} (hf0 : ∀ s, 0 ≤ f s) {m : ℝ} (hm : 0 < m)
    (hf : (∑' s : ℝ≥0, ENNReal.ofReal (f s ^ m)) ≠ ⊤) :
    (∑' j : ℕ, ENNReal.ofReal (rankedVal f j ^ m)) =
      ∑' s : ℝ≥0, ENNReal.ofReal (f s ^ m) := by
  classical
  let g : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (rankedVal f j ^ m)
  let h : ℝ≥0 → ℝ≥0∞ := fun s => ENNReal.ofReal (f s ^ m)
  have hz_rank (j : ℕ) (hj : rankedVal f j = 0) : g j = 0 := by
    simp [g, hj, Real.zero_rpow hm.ne']
  have hz_f (s : ℝ≥0) (hs : f s = 0) : h s = 0 := by
    simp [h, hs, Real.zero_rpow hm.ne']
  have hsupp_g : Function.support g ⊆ {j : ℕ | 0 < rankedVal f j} := by
    intro j hj
    by_contra hpos
    have hz : rankedVal f j = 0 := le_antisymm (le_of_not_gt hpos) (rankedVal_nonneg hf0 j)
    exact hj (hz_rank j hz)
  have hsum_g : (∑' j, g j) = ∑' j : {j : ℕ // 0 < rankedVal f j}, g j :=
    (tsum_subtype_eq_of_support_subset hsupp_g).symm
  have hsupp_h : Function.support h ⊆ {s : ℝ≥0 | 0 < f s} := by
    intro s hs
    by_contra hpos
    have hz : f s = 0 := le_antisymm (le_of_not_gt hpos) (hf0 s)
    exact hs (hz_f s hz)
  have hsum_h : (∑' s : ℝ≥0, h s) = ∑' s : {s : ℝ≥0 // 0 < f s}, h s :=
    (tsum_subtype_eq_of_support_subset hsupp_h).symm
  let e : {j : ℕ // 0 < rankedVal f j} → {s : ℝ≥0 // 0 < f s} := fun j =>
    ⟨(rankedVal_pos_iff j.1).mp j.2 |>.choose, ((rankedVal_pos_iff j.1).mp j.2).choose_spec.1⟩
  have he_inj : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    have hi : IsRankedIn f i.1 ((rankedVal_pos_iff i.1).mp i.2).choose :=
      ((rankedVal_pos_iff i.1).mp i.2).choose_spec
    have hj : IsRankedIn f j.1 ((rankedVal_pos_iff j.1).mp j.2).choose :=
      ((rankedVal_pos_iff j.1).mp j.2).choose_spec
    have hst : ((rankedVal_pos_iff i.1).mp i.2).choose =
        ((rankedVal_pos_iff j.1).mp j.2).choose := congrArg Subtype.val hij
    have hcount : (({u | f ((rankedVal_pos_iff i.1).mp i.2).choose < f u ∨
        (f u = f ((rankedVal_pos_iff i.1).mp i.2).choose ∧
          ((rankedVal_pos_iff i.1).mp i.2).choose < u)} : Set ℝ≥0).encard) =
        (({u | f ((rankedVal_pos_iff j.1).mp j.2).choose < f u ∨
          (f u = f ((rankedVal_pos_iff j.1).mp j.2).choose ∧
            ((rankedVal_pos_iff j.1).mp j.2).choose < u)} : Set ℝ≥0).encard) := by
      rw [hst]
    exact Nat.cast_inj.mp (hi.2.symm.trans (hcount.trans hj.2))
  have he_surj : Function.Surjective e := by
    intro s
    obtain ⟨j, hj⟩ := exists_isRankedIn_of_tsum_ne_top hm.le hf s.2
    have hpos : 0 < rankedVal f j := (rankedVal_pos_iff j).mpr ⟨s.1, hj⟩
    refine ⟨⟨j, hpos⟩, Subtype.ext ?_⟩
    have hspec : IsRankedIn f j ((rankedVal_pos_iff j).mp hpos).choose :=
      ((rankedVal_pos_iff j).mp hpos).choose_spec
    exact isRankedIn_unique hspec hj
  let equiv := Equiv.ofBijective e ⟨he_inj, he_surj⟩
  have hg_eq : ∀ j : {j : ℕ // 0 < rankedVal f j}, g j.1 = h (equiv j).1 := by
    intro j
    have hspec : IsRankedIn f j.1 ((rankedVal_pos_iff j.1).mp j.2).choose :=
      ((rankedVal_pos_iff j.1).mp j.2).choose_spec
    have hr := rankedVal_eq_of_rankedIn hspec
    have hev : (equiv j).1 = ((rankedVal_pos_iff j.1).mp j.2).choose := rfl
    simp only [g, h, hr, hev]
  calc
    (∑' j : ℕ, g j) = ∑' j : {j : ℕ // 0 < rankedVal f j}, g j.1 := hsum_g
    _ = ∑' j : {j : ℕ // 0 < rankedVal f j}, h (equiv j).1 := tsum_congr hg_eq
    _ = ∑' s : {s : ℝ≥0 // 0 < f s}, h s.1 := equiv.tsum_eq (fun s => h s.1)
    _ = ∑' s : ℝ≥0, h s := hsum_h.symm

/-- The negative-jump power sum is the sum over all times of the jump powers. -/
theorem tsum_negJump_eq_jumpPowerSum (g : Path) {m : ℝ} (hm : 0 < m) :
    (∑' s : ℝ≥0, ENNReal.ofReal (negJump g s ^ m)) = jumpPowerSum g m ⊤ := by
  classical
  unfold jumpPowerSum
  apply tsum_congr
  intro s
  have hnn : 0 ≤ negJump g s := by
    unfold negJump
    split_ifs <;> linarith
  by_cases hs0 : s = 0
  · subst hs0
    simp [N6.negJump_zero, Real.zero_rpow hm.ne']
  · have hspos : 0 < s := pos_iff_ne_zero.mpr hs0
    by_cases hneg : 0 < negJump g s
    · simp [hspos, hneg]
    · have hz : negJump g s = 0 := le_antisymm (le_of_not_gt hneg) hnn
      simp [hspos, hz, Real.zero_rpow hm.ne']

end GrowthFragmentationArea.N9

namespace GrowthFragmentationArea.N9

open GrowthFragmentationMartingales
open GrowthFragmentationArea.N7

theorem negJump_nonneg (f : Path) (s : ℝ≥0) : 0 ≤ negJump f s := by
  unfold negJump
  split_ifs <;> linarith

/-- For a finite jump-power sum, the largest jump in the shrinking interval `(t n, v)` tends
to zero when `t n → v` from below. -/
theorem eventually_negJump_lt_of_tendsto
    {f : Path} {m : ℝ} (hm : 0 < m) (hfin : jumpPowerSum f m ⊤ ≠ ⊤)
    {t : ℕ → ℝ≥0} {v : ℝ≥0} (ht : Tendsto t atTop (𝓝 v))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ s : ℝ≥0, t n < s → s < v → negJump f s < δ := by
  classical
  let hfun : ℝ≥0 → ℝ≥0∞ := fun s => ENNReal.ofReal (negJump f s ^ m)
  have htsum : (∑' s : ℝ≥0, hfun s) ≠ ⊤ := by
    rw [tsum_negJump_eq_jumpPowerSum f hm]; exact hfin
  let c : ℝ≥0∞ := ENNReal.ofReal (δ ^ m)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ m)).ne'
  have hAfin : ({s : ℝ≥0 | δ ≤ negJump f s}).Finite := by
    have hle : ∀ s ∈ ({s : ℝ≥0 | δ ≤ negJump f s}), c ≤ hfun s := by
      intro s hs
      have h1 : 0 ≤ negJump f s := negJump_nonneg f s
      have h2 : δ ≤ negJump f s := hs
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hδ.le h2 hm.le)
    exact (ENNReal.finite_const_le_of_tsum_ne_top (a := hfun) htsum hc).subset hle
  -- eventually every `s ∈ A` with `s < v` is below `t n`
  have hEv : ∀ s ∈ ({s : ℝ≥0 | δ ≤ negJump f s} ∩ Iio v),
      ∀ᶠ n in atTop, s < t n := by
    intro s hs
    have hsv : s < v := hs.2
    exact (ht.eventually (Ioi_mem_nhds hsv))
  have hfinEv := (hAfin.inter_of_left (Iio v)).eventually_all.mpr hEv
  filter_upwards [hfinEv] with n hn s htn hsv
  by_contra hge
  have hsA : s ∈ ({s : ℝ≥0 | δ ≤ negJump f s} ∩ Iio v) := ⟨le_of_not_gt hge, hsv⟩
  exact (lt_asymm (hn s hsA) htn)


theorem windowJump_eq_of_mem
    (f : Path) {W : Set ℝ≥0∞} {s : ℝ≥0} (hs : (s : ℝ≥0∞) ∈ W) :
    windowJump f W s = negJump f s := by
  simp [windowJump, hs]

theorem windowJump_eq_zero_of_not_mem
    (f : Path) {W : Set ℝ≥0∞} {s : ℝ≥0} (hs : (s : ℝ≥0∞) ∉ W) :
    windowJump f W s = 0 := by
  simp [windowJump, hs]

theorem rankedVal_windowJump_tendsto
    {f : Path} {m : ℝ} (hm : 0 < m) (hfin : jumpPowerSum f m ⊤ ≠ ⊤)
    {t : ℕ → ℝ≥0} {v : ℝ≥0} (ht : Tendsto t atTop (𝓝 v))
    (htlt : ∀ n, t n < v) (j : ℕ) :
    Tendsto (fun n => rankedVal (windowJump f (Ioi (t n : ℝ≥0∞))) j) atTop
      (𝓝 (rankedVal (windowJump f (Ici (v : ℝ≥0∞))) j)) := by
  classical
  let wlim : ℝ≥0 → ℝ := windowJump f (Ici (v : ℝ≥0∞))
  let wn : ℕ → ℝ≥0 → ℝ := fun n => windowJump f (Ioi (t n : ℝ≥0∞))
  have hwn_eq (n : ℕ) {s : ℝ≥0} (hvs : v ≤ s) : wn n s = negJump f s := by
    apply windowJump_eq_of_mem
    simp only [Set.mem_Ioi]
    exact_mod_cast lt_of_lt_of_le (htlt n) hvs
  have hwlim_eq {s : ℝ≥0} (hvs : v ≤ s) : wlim s = negJump f s := by
    apply windowJump_eq_of_mem
    simp only [Set.mem_Ici]
    exact_mod_cast hvs
  have hpred_eq (n : ℕ) {s : ℝ≥0} (hvs : v ≤ s) (hs : 0 < negJump f s)
      (hsmall : ∀ u : ℝ≥0, t n < u → u < v → negJump f u < negJump f s) :
      ({u : ℝ≥0 | wn n s < wn n u ∨ (wn n u = wn n s ∧ s < u)} : Set ℝ≥0) =
        {u : ℝ≥0 | wlim s < wlim u ∨ (wlim u = wlim s ∧ s < u)} := by
    ext u
    show (wn n s < wn n u ∨ (wn n u = wn n s ∧ s < u)) ↔
      (wlim s < wlim u ∨ (wlim u = wlim s ∧ s < u))
    by_cases huv : v ≤ u
    · rw [hwn_eq n hvs, hwn_eq n huv, hwlim_eq hvs, hwlim_eq huv]
    · have hult : u < v := lt_of_not_ge huv
      have hwlimu : wlim u = 0 := by
        apply windowJump_eq_zero_of_not_mem
        simp only [Set.mem_Ici, not_le]
        exact_mod_cast hult
      have hwlims : wlim s = negJump f s := hwlim_eq hvs
      have hwns : wn n s = negJump f s := hwn_eq n hvs
      have hwnu0 : wn n u = 0 ∨ wn n u < negJump f s := by
        by_cases htu : t n < u
        · right
          have hun : wn n u = negJump f u := by
            apply windowJump_eq_of_mem
            simp only [Set.mem_Ioi]
            exact_mod_cast htu
          rw [hun]
          exact hsmall u htu hult
        · left
          apply windowJump_eq_zero_of_not_mem
          simp only [Set.mem_Ioi, not_lt]
          exact_mod_cast le_of_not_gt htu
      have hnot1 : ¬ (wn n s < wn n u ∨ (wn n u = wn n s ∧ s < u)) := by
        intro h
        rcases hwnu0 with h0 | hlt
        · rw [hwns, h0] at h
          rcases h with hlt | ⟨heq, _⟩
          · exact (not_lt_of_ge hs.le) hlt
          · exact hs.ne' heq.symm
        · rw [hwns] at h
          rcases h with hlt' | ⟨heq, _⟩
          · exact (lt_asymm hlt hlt')
          · exact (ne_of_lt hlt) heq
      have hnot2 : ¬ (wlim s < wlim u ∨ (wlim u = wlim s ∧ s < u)) := by
        intro h
        rw [hwlims, hwlimu] at h
        rcases h with hlt | ⟨heq, _⟩
        · exact (not_lt_of_ge hs.le) hlt
        · exact hs.ne' heq.symm
      exact iff_of_false hnot1 hnot2
  by_cases hrank : ∃ s, IsRankedIn wlim j s
  · obtain ⟨s, hs⟩ := hrank
    have hsv : v ≤ s := by
      by_contra hnot
      have hs0 : wlim s = 0 := by
        apply windowJump_eq_zero_of_not_mem
        simp only [Set.mem_Ici, not_le]
        exact_mod_cast lt_of_not_ge hnot
      exact hs.1.ne' hs0
    have hs_pos : 0 < negJump f s := by
      have h1 : 0 < wlim s := hs.1
      rwa [hwlim_eq hsv] at h1
    have hlim : rankedVal wlim j = negJump f s := by
      rw [rankedVal_eq_of_rankedIn hs, hwlim_eq hsv]
    rw [hlim]
    have hsmall_ev := eventually_negJump_lt_of_tendsto (f := f) (m := m) hm hfin ht hs_pos
    have heq : ∀ᶠ n in atTop, rankedVal (wn n) j = negJump f s := by
      filter_upwards [hsmall_ev] with n hsmall
      have htn : t n < s := lt_of_lt_of_le (htlt n) hsv
      have hn_rank : IsRankedIn (wn n) j s := by
        refine ⟨?_, ?_⟩
        · rw [hwn_eq n hsv]; exact hs_pos
        · rw [hpred_eq n hsv hs_pos hsmall]; exact hs.2
      rw [rankedVal_eq_of_rankedIn hn_rank, hwn_eq n hsv]
    exact Filter.Tendsto.congr' (heq.mono fun n hn => by simpa [wn] using hn.symm)
      (tendsto_const_nhds (x := negJump f s))
  · have hwlim_zero : rankedVal wlim j = 0 := by
      by_contra hne
      have hpos : 0 < rankedVal wlim j := lt_of_le_of_ne
        (rankedVal_nonneg (fun s => by
          simp only [wlim, windowJump]; split_ifs <;> [exact negJump_nonneg f s; exact le_rfl]) j)
        (Ne.symm hne)
      exact hrank ((rankedVal_pos_iff j).mp hpos)
    rw [hwlim_zero]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsmall_ev := eventually_negJump_lt_of_tendsto (f := f) (m := m) hm hfin ht hε
    have hev : ∀ᶠ n in atTop, dist (rankedVal (wn n) j) 0 < ε := by
      filter_upwards [hsmall_ev] with n hsmall
      have hlt : rankedVal (wn n) j < ε := by
        by_contra hge
        have hge' : ε ≤ rankedVal (wn n) j := le_of_not_gt hge
        have hpos : 0 < rankedVal (wn n) j := lt_of_lt_of_le hε hge'
        obtain ⟨s, hs⟩ := (rankedVal_pos_iff j).mp hpos
        have hs_eq : wn n s = rankedVal (wn n) j := (rankedVal_eq_of_rankedIn hs).symm
        have hs_ge : ε ≤ wn n s := by rw [hs_eq]; exact hge'
        have hs_wn : 0 < wn n s := hs.1
        have hts : t n < s := by
          by_contra hnot
          have hs0 : wn n s = 0 := by
            apply windowJump_eq_zero_of_not_mem
            simp only [Set.mem_Ioi, not_lt]
            exact_mod_cast le_of_not_gt hnot
          exact hs_wn.ne' hs0
        have hsv : v ≤ s := by
          by_contra hnot
          have hsv' : s < v := lt_of_not_ge hnot
          have hval : wn n s = negJump f s := by
            apply windowJump_eq_of_mem
            simp only [Set.mem_Ioi]
            exact_mod_cast hts
          have hltε : negJump f s < ε := hsmall s hts hsv'
          rw [hval] at hs_ge
          exact not_lt_of_ge hs_ge hltε
        have hs_pos' : 0 < negJump f s := by
          rw [← hwn_eq n hsv]
          exact hs_wn
        have hsmall' : ∀ u : ℝ≥0, t n < u → u < v → negJump f u < negJump f s := by
          intro u htu huv
          have h1 : negJump f u < ε := hsmall u htu huv
          have h2 : ε ≤ negJump f s := by
            rw [← hwn_eq n hsv]
            exact hs_ge
          exact lt_of_lt_of_le h1 h2
        have hpred := hpred_eq n hsv hs_pos' hsmall'
        have hwlim_rank : IsRankedIn wlim j s := by
          refine ⟨?_, ?_⟩
          · rw [hwlim_eq hsv]; exact hs_pos'
          · rw [← hpred]; exact hs.2
        exact hrank ⟨s, hwlim_rank⟩
      rw [Real.dist_eq, sub_zero]
      rw [abs_of_nonneg (rankedVal_nonneg (fun s => by
        simp only [wn, windowJump]; split_ifs <;> [exact negJump_nonneg f s; exact le_rfl]) j)]
      exact hlt
    exact Filter.eventually_atTop.mp hev

end GrowthFragmentationArea.N9
