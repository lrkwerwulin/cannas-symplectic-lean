import CannasHarness.NativeWeightedSingularChart

noncomputable section
open Set Filter Topology
open scoped Classical BigOperators

namespace CannasHarness.NativeWeightedChartBasis
open CannasHarness.NativeDelzant CannasHarness.NativeConicSparse
open CannasHarness.NativeWeightedRadialGerm CannasHarness.NativeWeightedSingularChart

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exists_valid_weightedChart_box (z : Fin n → ℂ) (U : Set (Fin n → ℂ))
    (hU : IsOpen U) (hz : z ∈ U) :
    ∃ (c a₀ θ : Angles z) (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧
      pushCoords z a₀ (θ,0,0) ∈ (singularActionAngleChart z c).source ∧
      weightedChart z c a₀ (θ,0,0) = z ∧
      MapsTo (pushCoords z a₀) (Metric.ball θ δ ×ˢ radialBox z ε)
        (singularActionAngleChart z c).source ∧
      weightedChart z c a₀ '' (Metric.ball θ δ ×ˢ radialBox z ε) ⊆ U := by
  obtain ⟨c,hc⟩ := singularActionAngleChart_covers_basepoint z
  let e := singularActionAngleChart z c
  let v := e.symm z
  let a₀ := v.1.1
  let θ := v.1.2
  have hzero : v.2 = 0 := by
    funext i
    change z i.val = 0
    exact i.property
  have hp : pushCoords z a₀ (θ,0,0) = v := by
    change ((a₀ + 0,θ),0) = v
    rw [add_zero, ← hzero]
  have hs : pushCoords z a₀ (θ,0,0) ∈ e.source := hp.symm ▸ e.map_target hc
  have he : weightedChart z c a₀ (θ,0,0) = z := by
    change e (pushCoords z a₀ (θ,0,0)) = z
    rw [hp]
    exact e.right_inv hc
  let S := pushCoords z a₀ ⁻¹' e.source
  have hP : Continuous (pushCoords z a₀) :=
    (((continuous_const.add (continuous_fst.comp continuous_snd)).prodMk continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))
  have hS : IsOpen S := e.open_source.preimage hP
  have hW : IsOpen (S ∩ weightedChart z c a₀ ⁻¹' U) :=
    ContinuousOn.isOpen_inter_preimage
      (weightedChart_continuousOn z c a₀ (show MapsTo (pushCoords z a₀) S e.source from fun _ h => h))
      hS hU
  have hm : (θ,0,0) ∈ S ∩ weightedChart z c a₀ ⁻¹' U :=
    ⟨hs, show weightedChart z c a₀ (θ,0,0) ∈ U from by rwa [he]⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hW _ hm
  let ε := min δ (δ ^ 2)
  have hε : 0 < ε := lt_min hδ (pow_pos hδ _)
  have hsmall : Metric.ball θ δ ×ˢ radialBox z ε ⊆ Metric.ball (θ,0,0) δ := by
    intro p hp'
    have hact : ‖p.2.1‖ < δ := (pi_norm_lt_iff hδ).2 fun i => by
      rw [Real.norm_eq_abs]
      exact (hp'.2.1 i).trans_le (min_le_left _ _)
    have hz' : ‖p.2.2‖ < δ := (pi_norm_lt_iff hδ).2 fun j => by
      have ht : Complex.normSq (p.2.2 j) < δ ^ 2 :=
        (hp'.2.2 j).trans_le (min_le_right _ _)
      rw [Complex.normSq_eq_norm_sq] at ht
      by_contra! hf
      exact (not_lt_of_ge (pow_le_pow_left₀ hδ.le hf 2)) ht
    have hθ : dist p.1 θ < δ := hp'.1
    change dist p (θ,0,0) < δ
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hθ,by rw [Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right]; exact ⟨hact,hz'⟩⟩
  refine ⟨c,a₀,θ,δ,ε,hδ,hε,hs,he,fun p h => (hball (hsmall h)).1,?_⟩
  rintro _ ⟨p,hp',rfl⟩
  exact (hball (hsmall hp')).2

/-- Around every point of the diagonal complex torus model and inside
every open neighborhood, a smaller open neighborhood has path-connected
nonempty fibers and the described genuine weighted moment image germ. -/
theorem weightedMoment_chart_neighborhoods [FiniteDimensional ℝ V]
    (z : Fin n → ℂ) (w : Fin n → V) (U : Set (Fin n → ℂ))
    (hU : IsOpen U) (hz : z ∈ U) :
    ∃ B : Set (Fin n → ℂ), IsOpen B ∧ z ∈ B ∧ B ⊆ U ∧
      (∀ v : V, {x ∈ B | weightedMoment w x = v}.Nonempty →
        IsPathConnected {x ∈ B | weightedMoment w x = v}) ∧
      ∀ᶠ y in 𝓝 (0 : V), weightedMoment w z + y ∈ weightedMoment w '' B
        ↔ y ∈ finiteWeightCone (signedWeights (visibleWeights z w) (vanishingWeights z w)) := by
  obtain ⟨c,a₀,θ,δ,ε,hδ,hε,hsource,hcenter,hb,hu⟩ :=
    exists_valid_weightedChart_box z U hU hz
  let A := Metric.ball θ δ
  let B := weightedChart z c a₀ '' (A ×ˢ radialBox z ε)
  have hmem : (θ,0,0) ∈ A ×ˢ radialBox z ε := by
    refine ⟨Metric.mem_ball_self hδ,?_⟩
    exact ⟨fun i => by simpa using hε, fun j => by simpa using hε⟩
  have hc := weightedMoment_chart_formula z w c a₀ (θ,0,0) hsource
  rw [hcenter] at hc
  have hbase : weightedMoment w z = centerValue z w a₀ := by
    simpa [radialMoment] using hc
  refine ⟨B,weightedChart_image_isOpen z c a₀ A Metric.isOpen_ball ε hb,
    ⟨(θ,0,0),hmem,hcenter⟩,hu,?_,?_⟩
  · intro v hn
    have hv : centerValue z w a₀ + (v - centerValue z w a₀) = v := by abel
    have hf := weightedChart_fiber_isPathConnected z w c a₀ A (convex_ball _ _) ε
      (v - centerValue z w a₀) hb
    rw [hv] at hf
    exact hf hn
  · rw [hbase]
    exact weightedChart_image_germ z w c a₀ A ⟨θ,hmem.1⟩ ε hε hb

end CannasHarness.NativeWeightedChartBasis
