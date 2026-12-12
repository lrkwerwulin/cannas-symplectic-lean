import CannasHarness.Chapter30ActualNativeLiouvilleRegularLower

/-! A continuous density of the literal pushforward is pointwise
strictly positive at each attained regular value. Mere topological
support is not sufficient for this: the uniform lower bound is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal Manifold
namespace CannasHarness.Smooth.Ch30RegularPositivity
open Ch30DirectRegularSource
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F] in
theorem actual_density_window_lintegral (m ν : Measure F) (U : Set F)
    (r : F → ℝ≥0∞) (h : m.restrict U=(ν.restrict U).withDensity r)
    (N : Set F) (hN : MeasurableSet N) (hNU : N⊆U) :
    m N=∫⁻ y in N, r y ∂ν := by
  calc
    m N=(m.restrict U) N := by rw [Measure.restrict_apply hN,inter_eq_left.mpr hNU]
    _ = ∫⁻ y in N, r y ∂(ν.restrict U) := by rw [h,withDensity_apply _ hN]
    _ = _ := by rw [Measure.restrict_restrict_of_subset hNU]

/-- A literal local measure floor yields a pointwise lower bound
on a continuous representative, not merely positivity almost everywhere. -/
theorem actual_continuous_density_pointwise_ge_of_local_floor
    (m ν : Measure F) [ν.IsAddHaarMeasure] (U A : Set F)
    (hU : IsOpen U) (hA : IsOpen A) (x : F) (hxU : x∈U) (hxA : x∈A)
    (r : F→ℝ≥0∞) (hr : ContinuousOn r U)
    (hLaw : m.restrict U=(ν.restrict U).withDensity r)
    (c : ℝ≥0∞)
    (hC : ∀ N : Set F, MeasurableSet N → N⊆A → c*ν N≤m N) :
    c≤r x := by
  by_contra! hbad
  obtain ⟨d,hdx,hdc⟩ := exists_between hbad
  have hNear : {y : F | r y<d}∈𝓝 x :=
    (hr.continuousAt (hU.mem_nhds hxU)) (Iio_mem_nhds hdx)
  obtain ⟨e,he,heU⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (hU.mem_nhds hxU) (hA.mem_nhds hxA)) hNear)
  let B := Metric.ball x e
  have hBU : B⊆U := fun _ hb => (heU hb).1.1
  have hBA : B⊆A := fun _ hb => (heU hb).1.2
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBpos : 0<ν B := Metric.isOpen_ball.measure_pos _ ⟨x,Metric.mem_ball_self he⟩
  have hBfin : ν B<⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall x e).measure_lt_top
  have hUpper : m B≤d*ν B := by
    rw [actual_density_window_lintegral m ν U r hLaw B hBm hBU]
    have hAe : ∀ᵐ y ∂ν.restrict B, r y≤d :=
      (ae_restrict_iff' hBm).2 (Eventually.of_forall fun y hy => (heU hy).2.le)
    have h := lintegral_mono_ae hAe
    rwa [lintegral_const,Measure.restrict_apply_univ] at h
  have hlt := ENNReal.mul_lt_mul_right hBpos.ne' hBfin.ne hdc
  exact hlt.not_ge (by simpa only [mul_comm (ν B)] using (hC B hBm hBA).trans hUpper)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
/-- If some whole open window is null, a continuous density of the
measure has literal value zero on it. -/
theorem actual_continuous_density_zero_on_open_null
    (m ν : Measure F) [ν.IsAddHaarMeasure] (U A : Set F)
    (hU : IsOpen U) (hA : IsOpen A) (x : F) (hxU : x∈U) (hxA : x∈A)
    (r : F→ℝ≥0∞) (hr : ContinuousOn r U)
    (hLaw : m.restrict U=(ν.restrict U).withDensity r) (hNull : m A=0) :
    r x=0 := by
  by_contra hn
  obtain ⟨d,hd,hdx⟩ := exists_between (pos_iff_ne_zero.mpr hn)
  have hNear : {y : F | d<r y}∈𝓝 x :=
    (hr.continuousAt (hU.mem_nhds hxU)) (Ioi_mem_nhds hdx)
  obtain ⟨B,hBH,hBo,hBx⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem (hU.mem_nhds hxU) (hA.mem_nhds hxA)) hNear)
  have hBA : B⊆A := fun _ h => (hBH h).1.2
  have hBU : B⊆U := fun _ h => (hBH h).1.1
  have hp : 0<ν B := hBo.measure_pos ν ⟨x,hBx⟩
  have hBm := hBo.measurableSet
  have hLow : d*ν B≤m B := by
    rw [actual_density_window_lintegral m ν U r hLaw B hBm hBU]
    have hAe : ∀ᵐ y ∂ν.restrict B, d≤r y :=
      (ae_restrict_iff' hBm).2 (Eventually.of_forall fun y hy => (hBH hy).2.le)
    have h := lintegral_mono_ae hAe
    rwa [lintegral_const,Measure.restrict_apply_univ] at h
  have hz : d*ν B≤0 := hNull ▸ hLow.trans (measure_mono hBA)
  exact (ENNReal.mul_pos hd.ne' hp.ne').not_ge hz

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "IF" => 𝓘(ℝ,F)

/-- No positivity premise on r is needed: the actual chart measure
and its uniform lower bound enforce it at a regular source point. -/
theorem actual_original_DH_continuous_density_pos_at_regular_source
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (f : M → F) (hf : ContMDiff IE IF ∞ f)
    (p : M) (hp : p∈actualNativeRegularSource (E := ES) f)
    (ν : Measure F) [ν.IsAddHaarMeasure]
    (U : Set F) (hU : IsOpen U) (hx : f p∈U)
    (r : F→ℝ) (hr : ContinuousOn r U)
    (hLaw : (duistermaatHeckmanMeasure η f).restrict U=
      (ν.restrict U).withDensity (fun y => ENNReal.ofReal (r y))) :
    0<r (f p) := by
  obtain ⟨A,hA,hxA,_,c,hc,_,hC⟩ :=
    actual_original_liouville_regular_source_uniform_lower w η f hf p hp ν
  have h := actual_continuous_density_pointwise_ge_of_local_floor
    (duistermaatHeckmanMeasure η f) ν U A hU hA (f p) hx hxA _
    (ENNReal.continuous_ofReal.comp_continuousOn hr) hLaw c hC
  exact ENNReal.ofReal_pos.mp (hc.trans_le h)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem actual_original_DH_continuous_density_zero_at_empty_value
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (f : M → F) (hf : IsProperMap f)
    (ν : Measure F) [ν.IsAddHaarMeasure]
    (U : Set F) (hU : IsOpen U) (x : F) (hx : x∈U) (hx0 : x∉range f)
    (r : F→ℝ) (hr : ContinuousOn r U) (hn : 0≤r x)
    (hLaw : (duistermaatHeckmanMeasure η f).restrict U=
      (ν.restrict U).withDensity (fun y => ENNReal.ofReal (r y))) :
    r x=0 := by
  let A := (range f)ᶜ
  have hA : IsOpen A := hf.isClosed_range.isOpen_compl
  have hNull : duistermaatHeckmanMeasure η f A=0 := by
    change Measure.map f η.measure A=0
    rw [Measure.map_apply hf.continuous.measurable hA.measurableSet]
    have he : f ⁻¹' A=∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => hp (mem_range_self p))
    rw [he,measure_empty]
  have h := actual_continuous_density_zero_on_open_null
    (duistermaatHeckmanMeasure η f) ν U A hU hA x hx hx0 _
    (ENNReal.continuous_ofReal.comp_continuousOn hr) hLaw hNull
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) hn

#print axioms actual_density_window_lintegral
#print axioms actual_continuous_density_pointwise_ge_of_local_floor
#print axioms actual_continuous_density_zero_on_open_null
#print axioms actual_original_DH_continuous_density_pos_at_regular_source
#print axioms actual_original_DH_continuous_density_zero_at_empty_value
end CannasHarness.Smooth.Ch30RegularPositivity
