/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationArea.Nodes.N6.FiniteWeights
public import GrowthFragmentationArea.Nodes.N6.WeightedLimit
public import GrowthFragmentationMartingales.Proofs.L32.DriverArrays

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationArea.N6

open GrowthFragmentationMartingales

open GrowthFragmentationMartingales.N6 (DrivingArray KilledDriver drivingArray measurable_drivingArray)
open BGW.Skorokhod (DLoc)

private noncomputable def birthSum (α q : ℝ) (n : ℕ) (D : DrivingArray) : ℝ≥0∞ :=
  N19.genBirthSum (ξ := fun (w : DrivingArray) u => (w u).1.1) (ζ := fun w u => (w u).2) α 1 q n D

/-- Under the given Eve law, the daughter areas realize the i.i.d. marks in
the smoothing transform, with the original undiscounted ranks. -/
theorem exists_eve_marked_area {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {c cm : Characteristics} {q p α : ℝ} {ξ : Ω → Ulam → Path} {ζ : Ω → Ulam → ℝ≥0∞}
    {η : Ω → Path} {ζη : Ω → ℝ≥0∞}
    (h : IsStanding c q p) (hshift : cm.IsShiftOf c q) (hξ : IsCellDriving c ξ ζ μ)
    (hη : IsDriver cm η ζη μ)
    (hind : IndepFun (fun w => (η w, ζη w)) (fun w => (ξ w, ζ w)) μ) :
    ∃ Z : Ω → ℕ → ℝ, IsAreaMarked cm μ (fun w => area α 1 q (ξ w) (ζ w)) η ζη Z μ ∧
      (fun w => sysArea q (sysWithEve α (cellProcess α 1 (η w) (ζη w)) (ξ w) (ζ w))) =ᵐ[μ]
        fun w => (markedSum (expPath (η w)) q (Z w) univ).toReal := by
  let := hη.isProbabilityMeasure
  let D := drivingArray hξ
  let R (w : Ω) (j : ℕ) (u : Ulam) := D w (u ++ [j])
  let E₀ := N4.driverPath hη
  let D₀ (u : Ulam) := N4.driverPath (hξ.isDriver u)
  let E (w : Ω) : KilledDriver := (E₀ w, ζη w)
  let Y := N19.arrayBirthLimit α q
  let B (r : ℕ → DrivingArray) : ℕ → ℝ := fun j => (Y (r j)).toReal
  let Z := B ∘ R
  let τ := μ.map D
  let Q : Measure (ℕ → DrivingArray) := Measure.infinitePi fun _ => τ
  let ρ := μ.map E
  let W (d : KilledDriver) (j : ℕ) := N19.daughterWeight α q j d
  let J (w : Ω) := (E w, R w)
  have hD : Measurable D := measurable_drivingArray hξ
  have hR : Measurable R := measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun u =>
    (measurable_pi_apply (u ++ [j])).comp hD
  have hE : Measurable E := (N4.measurable_driverPath hη).prodMk hη.measurable_lifetime
  have hY : Measurable Y := N19.measurable_arrayBirthLimit α q
  have hB : Measurable B := measurable_pi_iff.mpr fun j =>
    (ENNReal.measurable_toReal.comp hY).comp (measurable_pi_apply j)
  have hZ : Measurable Z := hB.comp hR
  have hRlaw : μ.map R = Q := by
    have hu : IsProbabilityMeasure (μ.map fun w => D w []) :=
      (Measure.isProbabilityMeasure_map_iff ((measurable_pi_apply []).comp hD).aemeasurable).mpr inferInstance
    have hm : Measurable (fun w => (D w [], R w)) :=
      ((measurable_pi_apply []).comp hD).prodMk hR
    change μ.map (Prod.snd ∘ fun w => (D w [], R w)) = Q
    rw [← Measure.map_map measurable_snd hm]
    have he := GrowthFragmentationMartingales.N6.map_root_daughterArrays hξ
    change μ.map (fun w => (D w [], R w)) = (μ.map fun w => D w []).prod Q at he
    rw [he, Measure.map_snd_prod, measure_univ, one_smul]
  have hEgen : Measurable[(inferInstance : MeasurableSpace (Path × ℝ≥0∞)).comap
      (fun w => (η w, ζη w)), inferInstance] E := by
    let n6RawE := (inferInstance : MeasurableSpace (Path × ℝ≥0∞)).comap (fun w => (η w, ζη w))
    have hg : Measurable[n6RawE, inferInstance] (fun w => (η w, ζη w)) := comap_measurable _
    have hd : Measurable[n6RawE, inferInstance] E₀ :=
      @N21.measurable_dloc_of_eval Ω n6RawE _ fun t =>
        ((measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) t).comp measurable_fst).comp hg
    exact hd.prodMk (measurable_snd.comp hg)
  have hRgen : Measurable[(inferInstance : MeasurableSpace ((Ulam → Path) × (Ulam → ℝ≥0∞))).comap
      (fun w => (ξ w, ζ w)), inferInstance] R := by
    let n6RawArrays := (inferInstance : MeasurableSpace ((Ulam → Path) × (Ulam → ℝ≥0∞))).comap
      (fun w => (ξ w, ζ w))
    have hg : Measurable[n6RawArrays, inferInstance] (fun w => (ξ w, ζ w)) := comap_measurable _
    change Measurable[n6RawArrays, inferInstance] R
    apply Measurable.of_eval
    intro j
    apply Measurable.of_eval
    intro u
    have hpath : Measurable[n6RawArrays, inferInstance] (D₀ (u ++ [j])) :=
      @N21.measurable_dloc_of_eval Ω n6RawArrays _ fun t =>
        (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) t).comp
          ((measurable_pi_apply (X := fun _ : Ulam => Path) (u ++ [j])).comp
            (measurable_fst.comp hg))
    exact hpath.prodMk ((measurable_pi_apply (X := fun _ : Ulam => ℝ≥0∞) (u ++ [j])).comp
      (measurable_snd.comp hg))
  have hJlaw : μ.map J = ρ.prod Q := by
    have hER : IndepFun E R μ := by
      change Indep _ _ μ
      exact indep_of_indep_of_le hind hEgen.comap_le hRgen.comap_le
    rw [hER.map_prod_eq_prod_map_map hE.aemeasurable hR.aemeasurable, hRlaw]
  have hZlaw : μ.map Z = (Measure.infinitePi fun _ : ℕ => μ).map
      (fun w j => area α 1 q (ξ (w j)) (ζ (w j))) := by
    let : IsProbabilityMeasure τ := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
    change μ.map (B ∘ R) = _
    rw [← Measure.map_map hB hR, hRlaw]
    have hb : Q.map B = Measure.infinitePi (fun _ : ℕ => τ.map (fun d => (Y d).toReal)) :=
      Measure.infinitePi_map_pi _ (fun _ => ENNReal.measurable_toReal.comp hY)
    have ha := Measure.infinitePi_map_pi (fun _ : ℕ => μ) (fun _ => measurable_area_one (α := α) (ωm := q) hξ)
    rw [hb, ha]
    congr 1
    funext j
    have hm : Measurable (fun d => (Y d).toReal) := ENNReal.measurable_toReal.comp hY
    rw [Measure.map_map hm hD]
    exact Measure.map_congr ((N19.ae_arrayBirthLimit_eq_genLimit hξ α q).mono fun _ hw =>
      congrArg ENNReal.toReal hw)
  have hZind : IndepFun Z (fun w => (η w, ζη w)) μ := by
    apply IndepFun.symm
    change Indep _ _ μ
    have hZgen : Measurable[
        (inferInstance : MeasurableSpace ((Ulam → Path) × (Ulam → ℝ≥0∞))).comap
          (fun w => (ξ w, ζ w)), inferInstance] Z := hB.comp hRgen
    exact indep_of_indep_of_le_right hind hZgen.comap_le
  refine ⟨Z, ⟨hη, hZ, hZlaw, hZind⟩, ?_⟩
  let H (d : KilledDriver × (ℕ → DrivingArray)) :=
    liminf (fun n => ∑' j, W d.1 j * birthSum α q n (d.2 j)) atTop
  let S (d : KilledDriver × (ℕ → DrivingArray)) := ∑' j, W d.1 j * Y (d.2 j)
  have hF (n : ℕ) : Measurable (birthSum α q n) := N19.measurable_genBirthSum_array α 1 q n
  have hW (j : ℕ) : Measurable (fun d => W d j) := N19.measurable_daughterWeight α q j
  have hH : Measurable H := Measurable.liminf fun n => Measurable.tsum fun j =>
    ((hW j).comp measurable_fst).mul ((hF n).comp ((measurable_pi_apply j).comp measurable_snd))
  have hS : Measurable S := Measurable.tsum fun j =>
    ((hW j).comp measurable_fst).mul (hY.comp ((measurable_pi_apply j).comp measurable_snd))
  have hfin : ∀ᵐ d ∂ρ, (∑' j, W d j) ≠ ⊤ := by
    apply (ae_map_iff hE.aemeasurable (MeasurableSet.compl
      ((Measurable.tsum hW) (measurableSet_singleton ⊤)))).mpr
    filter_upwards [(ae_eve_jumpPowers_ne_top (α := α) h hshift hη).mono (fun _ hw => hw.2)] with w hw
    change (∑' j, W (E w) j) ≠ ⊤
    simpa only [W, daughterWeight_eq_ranked h.pos, E, E₀, N4.driverPath] using hw
  have hr : c.IsRoot q := ⟨h.pos.le, h.kappa_lower⟩
  have hj (j : ℕ) : Q.map (fun d => d j) = τ := by
    let : IsProbabilityMeasure τ := (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
    exact Measure.infinitePi_map_eval _ _
  have hYconv : ∀ᵐ d ∂τ, Tendsto (fun n => birthSum α q n d) atTop (𝓝 (Y d)) := by
    have hmeas : MeasurableSet {d | Tendsto (fun n => birthSum α q n d) atTop (𝓝 (Y d))} :=
      measurableSet_tendsto_fun hF hY
    apply (ae_map_iff hD.aemeasurable hmeas).mpr
    filter_upwards [N19.ae_tendsto_genSum_genLimit hξ hr h.isAdmissible.1 α one_pos,
      ae_all_iff.mpr (N19.ae_genSum_eq_genBirthSum hξ α 1 q),
      N19.ae_arrayBirthLimit_eq_genLimit hξ α q] with w hw he hye
    change Y (D w) = _ at hye
    rw [hye]
    exact hw.2.congr he
  have hQconv : ∀ᵐ d ∂Q, ∀ j, Tendsto (fun n => birthSum α q n (d j)) atTop (𝓝 (Y (d j))) := by
    refine ae_all_iff.mpr fun j => ?_
    have ht : ∀ᵐ d ∂Q.map (fun v => v j), Tendsto (fun n => birthSum α q n d) atTop (𝓝 (Y d)) := by
      rwa [hj]
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable ht
  have hs : H =ᵐ[ρ.prod Q] S := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hH hS)).mpr
    filter_upwards [hfin] with d hd
    exact ae_liminf_weighted_sum hd (fun j n => (hF n).comp (measurable_pi_apply j))
      (fun j => hY.comp (measurable_pi_apply j)) hQconv
      (fun j n => by
        rw [← lintegral_map (hF n) (measurable_pi_apply j), hj, lintegral_map (hF n) hD]
        change (∫⁻ w, N19.genBirthSum (ξ := ξ) (ζ := ζ) α 1 q n w ∂μ) ≤ 1
        rw [N19.lintegral_genBirthSum hξ hr h.isAdmissible.1 one_pos]
        simp)
      (fun j => by
        rw [← lintegral_map hY (measurable_pi_apply j), hj, lintegral_map hY hD,
          lintegral_congr_ae (N19.ae_arrayBirthLimit_eq_genLimit hξ α q), h.lintegral_genLimit hξ])
  have hJS : (fun w => H (J w)) =ᵐ[μ] fun w => S (J w) := by
    rw [← hJlaw] at hs
    exact ae_of_ae_map (hE.prodMk hR).aemeasurable hs
  have hz : ∀ᵐ w ∂μ, ∀ u, ζ w u = ⊤ := ae_all_iff.mpr fun u =>
    DriverLLN.ae_lifetime_eq_top c (fun w => ξ w u) (fun w => ζ w u) μ (hξ.isDriver u) h.killing_eq
  have hyfin : ∀ᵐ w ∂μ, ∀ j, Y (R w j) ≠ ⊤ := by
    refine ae_all_iff.mpr fun j => ?_
    let ht := GrowthFragmentationMartingales.N6.isCellDriving_subtree hξ [j]
    filter_upwards [N19.ae_arrayBirthLimit_eq_genLimit ht α q, h.ae_genLimit_lt_top ht] with w he hf
    change Y (R w j) = _ at he
    rw [he]
    exact hf.ne
  filter_upwards [hJS, hz, ae_cellWithEve_cadlag (α := α) h hξ, hyfin,
    DriverLLN.ae_lifetime_eq_top cm η ζη μ hη (N13.killing_eq_zero_of_shift h.kappa_lower hshift)]
    with w hw hz hc hfin hζη
  have he (n : ℕ) := sysGenSum_succ_eq_subtrees h.pos (cellProcess α 1 (η w) (ζη w)) (ξ w) (ζ w)
    (fun u => (hξ.isDriver u).cadlag w) (fun u => (hξ.isDriver u).zero w)
    (fun u => (hz u).symm ▸ ENNReal.zero_lt_top) (hc _) n
  unfold sysArea sysAreaE
  have he' (n : ℕ) : sysGenSum q (n + 1) (sysWithEve α (cellProcess α 1 (η w) (ζη w)) (ξ w) (ζ w)) =
      ∑' j, W (E w) j * birthSum α q n (R w j) := by
    rw [he]
    exact tsum_congr fun j => by
      dsimp only [W]
      rw [daughterWeight_eq_ranked h.pos]
      rfl
  simp_rw [he']
  change (H (J w)).toReal = _
  rw [hw, markedSum_eq_ranked_cell (hη.cadlag w) h.pos α]
  congr 1
  apply tsum_congr fun j => ?_
  change W (E w) j * Y (R w j) =
    N19.daughterWeight α q j (⟨η w, hη.cadlag w⟩, ⊤) * ENNReal.ofReal ((Y (R w j)).toReal)
  rw [ENNReal.ofReal_toReal (hfin j)]
  simp [W, E, E₀, N4.driverPath, hζη]

end GrowthFragmentationArea.N6
