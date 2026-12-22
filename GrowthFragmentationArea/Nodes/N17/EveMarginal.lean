/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N17.PositiveStart
public import GrowthFragmentationMartingales.Proofs.Entrance.CycleConcatenation
public import GrowthFragmentationMartingales.Proofs.S42.EntranceReferencePassage
public import GrowthFragmentationMartingales.Proofs.S42.EntranceTransfer

/-!
# Eve marginal of the canonical measure

Helper lemmas for deriving `CanonicalEveMarginal` from the splice characterization
`IsCanonicalMeasure`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationArea.N17

open GrowthFragmentationMartingales

variable {c cm cp : Characteristics} {ωm ωp α : ℝ}

/-- Concatenating a càdlàg prefix and a shifted càdlàg future is càdlàg. -/
theorem isCadlag_concatAt {f g : Path} (hf : IsCadlag f) (hg : IsCadlag g) (t : ℝ≥0) :
    IsCadlag (concatAt f t g) := by
  have hq : IsCadlag (fun s : ℝ≥0 => g (s - t)) :=
    PlanarMapsGrowthFragmentations.isCadlag_comp_monotone hg
      (continuous_id.sub continuous_const) (fun _ _ h => tsub_le_tsub_right h t)
  have heq : concatAt f t g = GrowthFragmentationMartingales.N17.prependCycle t f
      (fun s => g (s - t)) := by
    funext s
    rfl
  rw [heq]
  exact GrowthFragmentationMartingales.N17.isCadlag_prependCycle hf hq t

/-- A cell process started from a positive mass and an unkilled driver with `y 0 = 0` starts
at its initial mass. -/
theorem cellProcess_zero_top {α x : ℝ} {y : Path} (hy : IsCadlag y) (hy0 : y 0 = 0)
    (hx : 0 < x) : cellProcess α x y ⊤ 0 = x := by
  rw [N5.cellProcess_eq_inverse hy hx 0]
  have hpos : ((N5.clockScale α x * 0 : ℝ≥0) : ℝ≥0∞) < lampertiTotal α y ⊤ := by
    rw [mul_zero, ENNReal.coe_zero, N5.lampertiTotal_top]
    exact PlanarMapsGrowthFragmentations.LampertiPath.lifetime_pos hy
  rw [ite_eq_left hpos]
  have hzero : PlanarMapsGrowthFragmentations.LampertiPath.inverseClock (-α) y 0 = 0 := by
    apply PlanarMapsGrowthFragmentations.LampertiPath.inverseClock_eq_of_clock_eq hy
      (PlanarMapsGrowthFragmentations.LampertiPath.lifetime_pos hy)
    exact PlanarMapsGrowthFragmentations.LampertiPath.clock_zero
  simp only [mul_zero]
  rw [hzero, hy0, Real.exp_zero, mul_one]

/-- Under an entrance law with `α < 0`, the path is positive at every positive time. -/
theorem ae_pos_of_isEntranceLaw (h : IsStanding c ωm ωp) (hcp : cp.IsShiftOf c ωp)
    (hα : α < 0) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → Path}
    (hZ : IsEntranceLaw cp α Z μ) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂μ, 0 < Z ω t := by
  obtain ⟨Ω₀, m₀, μ₀, y, ζ, hy⟩ := exists_driver cp
  let _ := m₀
  have hn : ¬ IsLatticeProcess y μ₀ :=
    h.spineNonLattice cp hcp (Ω' := Ω₀) (ν := μ₀) (η := y) (ζ' := ζ) hy
  have hJ : ∀ᵐ w ∂μ₀, ∀ s, 0 < s → PlanarMapsGrowthFragmentations.Xi.signedJump (y w) s ≤ 0 :=
    N28.ae_signedJump_nonpos_of_shift h.isAdmissible h.levy_Ioi hcp hy
  obtain ⟨A, mA, ρ, F, hF, hFpos, _, _⟩ :=
    N28.exists_entrance_reference_restart h.isAdmissible hcp hα hy hn hJ
  let _ := mA
  let _ : IsProbabilityMeasure ρ := hF.1
  let _ : IsProbabilityMeasure μ := hZ.1
  have hlaw : ρ.map F = μ.map Z :=
    N28.map_path_eq_of_fdd (measurable_pi_iff.mpr hF.2.1) (measurable_pi_iff.mpr hZ.2.1)
      (N28.fdd_eq_of_isEntranceLaw hF hZ)
  have hset : MeasurableSet {f : Path | 0 < f t} :=
    measurableSet_lt measurable_const (measurable_pi_apply t)
  have hpos : ∀ᵐ a ∂ρ, 0 < F a t := hFpos.mono fun a ha => ha t ht
  have h0 : ρ {a | F a ∉ {f : Path | 0 < f t}} = 0 := by
    rw [ae_iff] at hpos
    simpa only [mem_compl_iff, mem_ofPred_eq] using hpos
  have h0comp : ρ ((F ⁻¹' {f : Path | 0 < f t})ᶜ) = 0 := by
    convert h0 using 2
    ext a
    simp only [mem_compl_iff, mem_preimage, mem_ofPred_eq]
  have h0' : μ {ω | Z ω ∉ {f : Path | 0 < f t}} = 0 := by
    change μ ((Z ⁻¹' {f : Path | 0 < f t})ᶜ) = 0
    rw [← preimage_compl (f := Z), ← Measure.map_apply (measurable_pi_iff.mpr hZ.2.1) hset.compl,
      ← hlaw, Measure.map_apply (measurable_pi_iff.mpr hF.2.1) hset.compl]
    exact h0comp
  have hae : ∀ᵐ ω ∂μ, Z ω ∈ {f : Path | 0 < f t} := ae_iff.mp h0'
  exact hae.mono fun ω hω => by simpa only [mem_ofPred_eq] using hω

/-- The path filtration at time `t` is the pullback of the product σ-field by the restriction
to `[0, t]`. -/
theorem pathFiltration_eq_comap_restrict (t : ℝ≥0) :
    pathFiltration (fun f : Path => f) t =
      MeasurableSpace.comap (fun f : Path => (fun r : Iic t => f r.1))
        (inferInstance : MeasurableSpace (Iic t → ℝ)) := by
  unfold pathFiltration
  apply le_antisymm
  · refine iSup_le fun s => iSup_le fun hs => ?_
    have hmeas : Measurable[MeasurableSpace.comap (fun f : Path => (fun r : Iic t => f r.1))
        (inferInstance : MeasurableSpace (Iic t → ℝ))] (fun f : Path => f s) := by
      have hres : Measurable[MeasurableSpace.comap (fun f : Path => (fun r : Iic t => f r.1))
          (inferInstance : MeasurableSpace (Iic t → ℝ))]
          (fun f : Path => (fun r : Iic t => f r.1)) :=
        Measurable.of_comap_le le_rfl
      have hcomp := (measurable_pi_apply (⟨s, hs⟩ : Iic t)).comp hres
      simpa only [Function.comp_def] using hcomp
    exact hmeas.comap_le
  · let m : MeasurableSpace Path := ⨆ (s : ℝ≥0) (_ : s ≤ t),
        MeasurableSpace.comap (fun f : Path => f s) inferInstance
    change (MeasurableSpace.comap (fun f : Path => (fun r : Iic t => f r.1))
        (inferInstance : MeasurableSpace (Iic t → ℝ)) ≤ m)
    rw [← @measurable_iff_comap_le Path (Iic t → ℝ) m inferInstance]
    apply measurable_pi_iff.mpr
    intro r
    rw [@measurable_iff_comap_le Path ℝ m inferInstance (fun f : Path => f r.1)]
    refine le_trans ?_ (le_iSup (fun s : ℝ≥0 => ⨆ (_ : s ≤ t),
      MeasurableSpace.comap (fun f : Path => f s) inferInstance) (r : ℝ≥0))
    exact le_iSup (fun (_ : (r : ℝ≥0) ≤ t) =>
      MeasurableSpace.comap (fun f : Path => f (r : ℝ≥0)) inferInstance) r.2

/-- Two paths agreeing on `[0, t]` have the same membership in every set measurable for the
time-`t` path filtration. -/
theorem mem_iff_of_eq_on_Iic {t : ℝ≥0} {f g : Path} (hfg : ∀ r : Iic t, f r.1 = g r.1)
    {B : Set Path} (hB : MeasurableSet[pathFiltration (fun f : Path => f) t] B) :
    f ∈ B ↔ g ∈ B := by
  rw [pathFiltration_eq_comap_restrict t] at hB
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have hres : (fun r : Iic t => f r.1) = fun r : Iic t => g r.1 := funext hfg
  simp only [mem_preimage, hres]

end GrowthFragmentationArea.N17

namespace GrowthFragmentationArea.N17

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

open GrowthFragmentationMartingales

variable {c cm cp : Characteristics} {ωm ωp α : ℝ}

/-- Lift an entrance law to a product with an arbitrary probability space. -/
theorem entranceLaw_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {μ : Measure B} [IsProbabilityMeasure μ] {c' : Characteristics} {α : ℝ}
    {Z : A → Path} (hZ : IsEntranceLaw c' α Z ν) :
    IsEntranceLaw c' α (fun p : A × B => Z p.1) (ν.prod μ) := by
  let _ := hZ.1
  refine ⟨inferInstance, fun t => (hZ.2.1 t).comp measurable_fst,
    Measure.quasiMeasurePreserving_fst.ae hZ.2.2.1, ?_⟩
  intro Ω _ γ η l hη k s g hg hgb
  have he : (∫ p : A × B, g (fun i => Z p.1 (s i)) ∂ν.prod μ) =
      ∫ a : A, g (fun i => Z a (s i)) ∂ν := by
    let V (a : A) := g (fun i => Z a (s i))
    have hm : Measurable V := hg.measurable.comp (Measurable.of_eval fun i => hZ.2.1 (s i))
    change (∫ p : A × B, V p.1 ∂ν.prod μ) = _
    rw [← integral_map measurable_fst.aemeasurable hm.aestronglyMeasurable,
      (measurePreserving_fst (μ := ν) (ν := μ)).map_eq]
  rw [he]
  exact hZ.2.2.2 Ω γ η l hη k s g hg hgb

/-- Lift a driver to a product with an arbitrary probability space on the left. -/
theorem driver_prod_left {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure B} {c' : Characteristics}
    {η : B → Path} {ζ : B → ℝ≥0∞} (hη : IsDriver c' η ζ μ) :
    IsDriver c' (fun p : A × B => η p.2) (fun p : A × B => ζ p.2) (ν.prod μ) := by
  let _ : IsProbabilityMeasure μ := hη.isProbabilityMeasure
  exact N1.driver_comp (measurePreserving_snd (μ := ν) (ν := μ)) hη

/-- Lift a cell driving to a product with an arbitrary probability space on the left. -/
theorem cellDriving_prod_left {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure B} {c' : Characteristics}
    {ξ : B → Ulam → Path} {ζ : B → Ulam → ℝ≥0∞} (h : IsCellDriving c' ξ ζ μ) :
    IsCellDriving c' (fun p : A × B => ξ p.2) (fun p : A × B => ζ p.2) (ν.prod μ) := by
  let _ := (h.isDriver []).isProbabilityMeasure
  let S (p : A × B) := p.2
  have hS : MeasurePreserving S (ν.prod μ) μ := measurePreserving_snd
  refine ⟨fun u => N1.driver_comp hS (h.isDriver u), ?_⟩
  let X (u : Ulam) (b : B) := (ξ b u, ζ b u)
  have hX (u : Ulam) : Measurable (X u) :=
    (Measurable.of_eval (h.isDriver u).measurable).prodMk (h.isDriver u).measurable_lifetime
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun u => (hX u).comp hS.measurable)).mpr
  change (ν.prod μ).map ((fun b u => X u b) ∘ S) =
    Measure.infinitePi (fun u => (ν.prod μ).map (X u ∘ S))
  simp_rw [← Measure.map_map (hX _) hS.measurable, hS.map_eq]
  rw [← Measure.map_map (Measurable.of_eval hX) hS.measurable, hS.map_eq]
  exact h.indep.map_fun_eq_infinitePi_map hX

/-- Independence of functions of the second coordinate from independence under the second
measure. -/
theorem indepFun_snd_prod {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure B} [IsProbabilityMeasure μ]
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : B → X} {g : B → Y} (hfg : IndepFun f g μ) :
    IndepFun (fun p : A × B => f p.2) (fun p : A × B => g p.2) (ν.prod μ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hfg ⊢
  intro s t hs ht
  have hpre : (fun p : A × B => f p.2) ⁻¹' s ∩ (fun p : A × B => g p.2) ⁻¹' t =
      (univ : Set A) ×ˢ (f ⁻¹' s ∩ g ⁻¹' t) := by
    ext p
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and]
  have hpref : (fun p : A × B => f p.2) ⁻¹' s = (univ : Set A) ×ˢ (f ⁻¹' s) := by
    ext p
    simp only [mem_preimage, mem_prod, mem_univ, true_and]
  have hpreg : (fun p : A × B => g p.2) ⁻¹' t = (univ : Set A) ×ˢ (g ⁻¹' t) := by
    ext p
    simp only [mem_preimage, mem_prod, mem_univ, true_and]
  rw [hpre, hpref, hpreg, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, one_mul, hfg s t hs ht]
  ring

end GrowthFragmentationArea.N17

namespace GrowthFragmentationArea.N17

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales

variable {c cm cp : Characteristics} {ωm ωp α : ℝ}

/-- Under the standing assumptions, a lower driver is unkilled and its cell process is càdlàg
for every positive starting mass. -/
theorem ae_isCadlag_cellProcess_cm_all (h : IsStanding c ωm ωp) (hcm : cm.IsShiftOf c ωm)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {η : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hη : IsDriver cm η ζ μ) :
    ∀ᵐ ω ∂μ, ζ ω = ⊤ ∧ ∀ x : ℝ, 0 < x → IsCadlag (cellProcess α x (η ω) ⊤) := by
  have hk := N13.killing_eq_zero_of_shift h.kappa_lower hcm
  have hzero : cm.Psi 0 = 0 := by simpa [h.kappa_lower] using hcm 0 le_rfl
  obtain ⟨d, hd, hder⟩ := GrowthFragmentationArea.lower_shift_derivative h.isUpperRoot h.isLowerRoot hcm hη
  filter_upwards [DriverLLN.ae_lifetime_eq_top cm η ζ μ hη hk,
    GrowthFragmentationArea.ae_tendsto_atBot_of_neg_deriv hη hk hzero hd hder] with ω htop hbot
  refine ⟨htop, fun x hx => ?_⟩
  exact isCadlag_cellProcess_of_tendsto_atBot (hη.cadlag ω) hbot hx

/-- A set measurable for the time-`t` path filtration is measurable in the product σ-field of
`Path`. -/
theorem measurableSet_of_pathFiltration {t : ℝ≥0} {B : Set Path}
    (hB : MeasurableSet[pathFiltration (fun f : Path => f) t] B) : MeasurableSet B := by
  rw [pathFiltration_eq_comap_restrict t] at hB
  obtain ⟨S, hS, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  exact (measurable_pi_iff.mpr fun r : Iic t => measurable_pi_apply (r : ℝ≥0)) hS

end GrowthFragmentationArea.N17

namespace GrowthFragmentationArea.N17

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales

/-- A property holding almost surely for the first coordinate holds almost surely on a product
measure, for arbitrary predicates. -/
theorem ae_prod_fst {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν] {P : A → Prop} (h : ∀ᵐ a ∂μ, P a) :
    ∀ᵐ p ∂(μ.prod ν), P p.1 := by
  rw [ae_iff] at h ⊢
  let U := toMeasurable μ {a | ¬ P a}
  have hA : {a | ¬ P a} ⊆ U := subset_toMeasurable μ _
  have hU : MeasurableSet U := measurableSet_toMeasurable μ _
  have hμU : μ U = 0 := by
    rwa [measure_toMeasurable]
  have hsub : {p : A × B | ¬ P p.1} ⊆ Prod.fst ⁻¹' U := fun p hp => hA hp
  exact measure_mono_null hsub (by
    rw [show Prod.fst ⁻¹' U = U ×ˢ (univ : Set B) from by ext p; simp, Measure.prod_prod]
    simp [hμU])

/-- A property holding almost surely for the second coordinate holds almost surely on a product
measure, for arbitrary predicates. -/
theorem ae_prod_snd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν] {Q : B → Prop} (h : ∀ᵐ b ∂ν, Q b) :
    ∀ᵐ p ∂(μ.prod ν), Q p.2 := by
  rw [ae_iff] at h ⊢
  let V := toMeasurable ν {b | ¬ Q b}
  have hB : {b | ¬ Q b} ⊆ V := subset_toMeasurable ν _
  have hV : MeasurableSet V := measurableSet_toMeasurable ν _
  have hνV : ν V = 0 := by
    rwa [measure_toMeasurable]
  have hsub : {p : A × B | ¬ Q p.2} ⊆ Prod.snd ⁻¹' V := fun p hp => hB hp
  exact measure_mono_null hsub (by
    rw [show Prod.snd ⁻¹' V = (univ : Set A) ×ˢ V from by ext p; simp, Measure.prod_prod]
    simp [hνV])

end GrowthFragmentationArea.N17

namespace GrowthFragmentationArea.N17

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal
open GrowthFragmentationMartingales

variable {c cm cp : Characteristics} {ωm ωp α : ℝ}

/-- Precompose a cell driving with a measure-preserving map. -/
theorem cellDriving_comp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} [IsProbabilityMeasure ν] {μ : Measure B} {f : A → B}
    (hf : MeasurePreserving f ν μ)
    {c' : Characteristics} {ξ : B → Ulam → Path} {ζ : B → Ulam → ℝ≥0∞}
    (h : IsCellDriving c' ξ ζ μ) :
    IsCellDriving c' (fun a u => ξ (f a) u) (fun a u => ζ (f a) u) ν := by
  let _ := (h.isDriver []).isProbabilityMeasure
  refine ⟨fun u => N1.driver_comp hf (h.isDriver u), ?_⟩
  let X (u : Ulam) (b : B) := (ξ b u, ζ b u)
  have hX (u : Ulam) : Measurable (X u) :=
    (Measurable.of_eval (h.isDriver u).measurable).prodMk (h.isDriver u).measurable_lifetime
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun u => (hX u).comp hf.measurable)).mpr
  change ν.map ((fun b u => X u b) ∘ f) =
    Measure.infinitePi (fun u => ν.map (X u ∘ f))
  simp_rw [← Measure.map_map (hX _) hf.measurable, hf.map_eq]
  rw [← Measure.map_map (Measurable.of_eval hX) hf.measurable, hf.map_eq]
  exact h.indep.map_fun_eq_infinitePi_map hX

/-- The Eve marginal of any canonical measure, derived from the splice identity. -/
theorem canonicalEveMarginal_of_isCanonicalMeasure
    (h : IsStanding c ωm ωp) (hcm : cm.IsShiftOf c ωm) (hcp : cp.IsShiftOf c ωp)
    (hα : α < 0) {N : Measure CellSys}
    (hN : IsCanonicalMeasure c cm cp α ωm ωp N)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → Path}
    (hZ : IsEntranceLaw cp α Z μ) {t : ℝ≥0} (ht : 0 < t) {B : Set Path}
    (hB : MeasurableSet[pathFiltration (fun f : Path => f) t] B) :
    N {𝒳 | (𝒳 []).1 ∈ B ∧ (t : ℝ≥0∞) < pathLifetime (𝒳 []).1} =
      ∫⁻ ω in Z ⁻¹' B, ENNReal.ofReal (Z ω t ^ (-(ωp - ωm))) ∂μ := by
  classical
  let Δ : ℝ := ωp - ωm
  have hΔ : 0 < Δ := sub_pos.mpr h.lt
  obtain ⟨Ωm, mm, μm, η, ζη, hη⟩ := exists_driver cm
  obtain ⟨Ωξ, mξ, μξ, ξ, ζ, hξ⟩ := existsCellDriving_proof c
  let _ := mm
  let _ := mξ
  let _ : IsProbabilityMeasure μ := hZ.1
  let _ : IsProbabilityMeasure μm := hη.isProbabilityMeasure
  let _ : IsProbabilityMeasure μξ := (hξ.isDriver []).isProbabilityMeasure
  let Pair := Ωm × Ωξ
  let ν : Measure Pair := μm.prod μξ
  let _ : IsProbabilityMeasure ν := inferInstance
  let Z' (p : Ω × Pair) : Path := Z p.1
  let η' (p : Ω × Pair) : Path := η p.2.1
  let ζη' (p : Ω × Pair) : ℝ≥0∞ := ζη p.2.1
  let ξ' (p : Ω × Pair) : Ulam → Path := ξ p.2.2
  let ζ' (p : Ω × Pair) : Ulam → ℝ≥0∞ := ζ p.2.2
  have hZmeas : Measurable Z := measurable_pi_iff.mpr hZ.2.1
  have hfη : MeasurePreserving (fun p : Ω × Pair => p.2.1) (μ.prod ν) μm :=
    (measurePreserving_fst (μ := μm) (ν := μξ)).comp
      (measurePreserving_snd (μ := μ) (ν := ν))
  have hfξ : MeasurePreserving (fun p : Ω × Pair => p.2.2) (μ.prod ν) μξ :=
    (measurePreserving_snd (μ := μm) (ν := μξ)).comp
      (measurePreserving_snd (μ := μ) (ν := ν))
  have hZ' : IsEntranceLaw cp α Z' (μ.prod ν) := entranceLaw_prod (μ := ν) hZ
  have hη' : IsDriver cm η' ζη' (μ.prod ν) := N1.driver_comp hfη hη
  have hξ' : IsCellDriving c ξ' ζ' (μ.prod ν) := cellDriving_comp hfξ hξ
  have hηmeas0 : Measurable fun a : Ωm => (η a, ζη a) :=
    (Measurable.of_eval hη.measurable).prodMk hη.measurable_lifetime
  have hξmeas0 : Measurable fun b : Ωξ => (ξ b, ζ b) :=
    (measurable_pi_iff.mpr fun u =>
      (measurable_pi_iff.mpr fun s => (hξ.isDriver u).measurable s)).prodMk
      (measurable_pi_iff.mpr fun u => (hξ.isDriver u).measurable_lifetime)
  have hYmeas : Measurable fun q : Pair => ((η q.1, ζη q.1), (ξ q.2, ζ q.2)) :=
    (hηmeas0.comp measurable_fst).prodMk (hξmeas0.comp measurable_snd)
  have hInd1 : IndepFun Z' (fun p : Ω × Pair => ((η' p, ζη' p), (ξ' p, ζ' p))) (μ.prod ν) :=
    indepFun_prod hZmeas hYmeas
  have hIndPair : IndepFun (fun q : Pair => (η q.1, ζη q.1))
      (fun q : Pair => (ξ q.2, ζ q.2)) ν :=
    indepFun_prod hηmeas0 hξmeas0
  have hInd2 : IndepFun (fun p : Ω × Pair => (η' p, ζη' p))
      (fun p : Ω × Pair => (ξ' p, ζ' p)) (μ.prod ν) :=
    indepFun_snd_prod hIndPair
  -- The test functional detecting the Eve path in `B`.
  have hBprod : MeasurableSet B := measurableSet_of_pathFiltration hB
  have hB1 : Measurable (B.indicator (fun _ : Path => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hBprod
  let SB : Set CellSys := {𝒳 | (𝒳 []).1 ∈ B}
  have heval : Measurable fun 𝒳 : CellSys => (𝒳 []).1 :=
    measurable_subtype_coe.comp (measurable_pi_apply [])
  have hSB : MeasurableSet SB := heval hBprod
  let G : CellSys → ℝ≥0∞ := SB.indicator (fun _ => 1)
  have hG : Measurable G := measurable_const.indicator hSB
  have hNid := hN.2.2 (Ω × Pair) (μ.prod ν) Z' η' ζη' ξ' ζ'
    hZ' hη' hξ' hInd1 hInd2 t ht G hG
  -- Left side: the integral against `G` is the desired survival event.
  have hLHS : (∫⁻ 𝒳 in {𝒳 | (t : ℝ≥0∞) < pathLifetime (𝒳 []).1}, G 𝒳 ∂N) =
      N {𝒳 | (𝒳 []).1 ∈ B ∧ (t : ℝ≥0∞) < pathLifetime (𝒳 []).1} := by
    calc
      (∫⁻ 𝒳 in {𝒳 | (t : ℝ≥0∞) < pathLifetime (𝒳 []).1}, G 𝒳 ∂N)
          = (N.restrict {𝒳 | (t : ℝ≥0∞) < pathLifetime (𝒳 []).1}) SB := by
            rw [show G = SB.indicator (fun _ => 1) from rfl]
            exact lintegral_indicator_one hSB
      _ = N (SB ∩ {𝒳 | (t : ℝ≥0∞) < pathLifetime (𝒳 []).1}) := by
            rw [Measure.restrict_apply hSB]
      _ = N {𝒳 | (𝒳 []).1 ∈ B ∧ (t : ℝ≥0∞) < pathLifetime (𝒳 []).1} := by
            congr 1
  -- The splice path and its measurability.
  let e (p : Ω × Pair) : Path :=
    concatAt (Z p.1) t (cellProcess α (Z p.1 t) (η p.2.1) (ζη p.2.1))
  have he : Measurable e := by
    have hf : Measurable fun p : Ω × Pair => Z p.1 := hZmeas.comp measurable_fst
    have hg : Measurable fun p : Ω × Pair =>
        cellProcess α (Z p.1 t) (η p.2.1) (ζη p.2.1) := by
      apply measurable_pi_iff.mpr
      intro s
      exact N6.measurable_cellProcess_eval (α := α)
        (x := fun p : Ω × Pair => Z p.1 t) ((hZ.2.1 t).comp measurable_fst)
        (y := fun p : Ω × Pair => N4.driverPath hη p.2.1)
        (l := fun p : Ω × Pair => ζη p.2.1)
        (s := fun _ : Ω × Pair => s)
        ((N4.measurable_driverPath hη).comp (measurable_fst.comp measurable_snd))
        (hη.measurable_lifetime.comp (measurable_fst.comp measurable_snd))
        measurable_const
    exact measurable_concatAt hf hg
  have hZcad : ∀ᵐ ω ∂μ, IsCadlag (Z ω) := hZ.2.2.1
  have hZpos : ∀ᵐ ω ∂μ, 0 < Z ω t := ae_pos_of_isEntranceLaw h hcp hα hZ ht
  have hqgood : ∀ᵐ q : Pair ∂ν, ζη q.1 = ⊤ ∧
      ∀ x : ℝ, 0 < x → IsCadlag (cellProcess α x (η q.1) ⊤) := by
    exact Measure.quasiMeasurePreserving_fst.ae (ae_isCadlag_cellProcess_cm_all h hcm hη)
  -- Pointwise identification of the integrand in the interior of `Ωm × Ωξ`.
  have hPoint (p : Ω × Pair) (hcadZ : IsCadlag (Z p.1)) (hpos : 0 < Z p.1 t)
      (hq : ζη p.2.1 = ⊤ ∧ ∀ x : ℝ, 0 < x → IsCadlag (cellProcess α x (η p.2.1) ⊤)) :
      G (sysWithEve α (e p) (ξ p.2.2) (ζ p.2.2)) =
          B.indicator (fun _ : Path => (1 : ℝ≥0∞)) (Z p.1) ∧
        B.indicator (fun _ : Path => (1 : ℝ≥0∞)) (e p) =
          B.indicator (fun _ : Path => (1 : ℝ≥0∞)) (Z p.1) := by
    have hcadg : IsCadlag (cellProcess α (Z p.1 t) (η p.2.1) (ζη p.2.1)) := by
      rw [hq.1]
      exact hq.2 (Z p.1 t) hpos
    have hcad_e : IsCadlag (e p) := isCadlag_concatAt hcadZ hcadg t
    have hto : (toCPath (e p)).1 = e p := by simp [toCPath, hcad_e]
    have hagree : ∀ r : Iic t, e p r.1 = Z p.1 r.1 := by
      intro r
      by_cases hlt : r.1 < t
      · simp only [e, concatAt, hlt, ↓reduceIte]
      · have hrt : r.1 = t := le_antisymm r.2 (le_of_not_gt hlt)
        rw [hrt]
        simp only [e, concatAt, not_lt.mpr le_rfl, ↓reduceIte, tsub_self]
        rw [hq.1]
        exact cellProcess_zero_top (hη.cadlag p.2.1) (hη.zero p.2.1) hpos
    have hmem : (toCPath (e p)).1 ∈ B ↔ Z p.1 ∈ B := by
      rw [hto]
      exact mem_iff_of_eq_on_Iic hagree hB
    have hmem_e : e p ∈ B ↔ Z p.1 ∈ B := by rwa [← hto]
    constructor
    · simp only [G, SB, Set.indicator_apply, mem_ofPred_eq]
      have h1 : (sysWithEve α (e p) (ξ p.2.2) (ζ p.2.2) []).1 ∈ B ↔ Z p.1 ∈ B := by
        rw [show (sysWithEve α (e p) (ξ p.2.2) (ζ p.2.2) []).1 = (toCPath (e p)).1 from rfl,
          hmem]
      by_cases hz : Z p.1 ∈ B
      · have hz' : (sysWithEve α (e p) (ξ p.2.2) (ζ p.2.2) []).1 ∈ B := h1.mpr hz
        simp [hz, hz']
      · have hz' : (sysWithEve α (e p) (ξ p.2.2) (ζ p.2.2) []).1 ∉ B := mt h1.mp hz
        simp [hz, hz']
    · by_cases hz : Z p.1 ∈ B
      · simp [Set.indicator, hz, hmem_e.mpr hz]
      · simp [Set.indicator, hz, mt hmem_e.mp hz]
  -- The integrand is a.e. equal to a measurable function independent of the driver factor.
  let Ψ (p : Ω × Pair) : ℝ≥0∞ :=
    ENNReal.ofReal (Z p.1 t ^ (-Δ)) * B.indicator (fun _ : Path => (1 : ℝ≥0∞)) (e p)
  have hΨmeas : Measurable Ψ := by
    have hpow : Measurable fun p : Ω × Pair => ENNReal.ofReal (Z p.1 t ^ (-Δ)) :=
      (((hZ.2.1 t).comp measurable_fst).pow_const (-Δ)).ennreal_ofReal
    exact hpow.mul (hB1.comp he)
  have hΦeq : (fun p : Ω × Pair =>
        ENNReal.ofReal (Z' p t ^ (-(ωp - ωm))) *
          G (sysWithEve α (concatAt (Z' p) t (cellProcess α (Z' p t) (η' p) (ζη' p)))
            (ξ' p) (ζ' p))) =ᵐ[μ.prod ν] Ψ := by
    filter_upwards [ae_prod_fst hZcad, ae_prod_fst hZpos, ae_prod_snd hqgood] with p hcad hpos hq
    have hp1 := (hPoint p hcad hpos hq).1
    have hp2 := (hPoint p hcad hpos hq).2
    simp only [Z', η', ζη', ξ', ζ', Ψ, e, Δ] at hp1 hp2 ⊢
    rw [hp1, hp2]
  -- Product integral reduction.
  have hProdEq : (∫⁻ p : Ω × Pair,
        ENNReal.ofReal (Z' p t ^ (-(ωp - ωm))) *
          G (sysWithEve α (concatAt (Z' p) t (cellProcess α (Z' p t) (η' p) (ζη' p)))
            (ξ' p) (ζ' p)) ∂(μ.prod ν)) =
      ∫⁻ ω, ENNReal.ofReal (Z ω t ^ (-(ωp - ωm))) *
        B.indicator (fun _ : Path => (1 : ℝ≥0∞)) (Z ω) ∂μ := by
    rw [lintegral_congr_ae hΦeq, lintegral_prod _ hΨmeas.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hZcad, hZpos] with ω hcad hpos
    -- Inner integral over the pair `q`.
    have hinner : (∫⁻ q : Pair, Ψ (ω, q) ∂ν) =
        ENNReal.ofReal (Z ω t ^ (-(ωp - ωm))) *
          B.indicator (fun _ : Path => (1 : ℝ≥0∞)) (Z ω) := by
      have hconst : (fun q : Pair => Ψ (ω, q)) =ᵐ[ν]
          fun _ => ENNReal.ofReal (Z ω t ^ (-(ωp - ωm))) *
            B.indicator (fun _ : Path => (1 : ℝ≥0∞)) (Z ω) := by
        filter_upwards [hqgood] with q hq
        have hp := (hPoint (ω, q) hcad hpos hq).2
        simp only [Ψ, e, Δ] at hp ⊢
        rw [hp]
      rw [lintegral_congr_ae hconst]
      simp [lintegral_const, measure_univ]
    simpa only [Ψ, e, Z', Δ] using hinner
  -- Convert to the restricted integral over `Z ⁻¹' B`.
  have hFinal : (∫⁻ ω, ENNReal.ofReal (Z ω t ^ (-(ωp - ωm))) *
        B.indicator (fun _ : Path => (1 : ℝ≥0∞)) (Z ω) ∂μ) =
      ∫⁻ ω in Z ⁻¹' B, ENNReal.ofReal (Z ω t ^ (-(ωp - ωm))) ∂μ := by
    have hZB : MeasurableSet (Z ⁻¹' B) := hZmeas hBprod
    rw [← lintegral_indicator hZB]
    apply lintegral_congr
    intro ω
    by_cases hz : Z ω ∈ B
    · have hω : ω ∈ Z ⁻¹' B := hz
      simp [Set.indicator, hz, hω]
    · have hω : ω ∉ Z ⁻¹' B := hz
      simp [Set.indicator, hz, hω]
  rw [hLHS] at hNid
  rw [hNid, hProdEq, hFinal]

end GrowthFragmentationArea.N17
