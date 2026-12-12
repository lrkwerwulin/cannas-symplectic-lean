import CannasHarness.Chapter30ActualLiteralLiouvilleSupport

/-! Local finiteness of the already given native Liouville measure
comes directly from its own continuous coordinate density. This
does not use finite covering degree or a target Liouville measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30IndependentUpstairsDensity
open Ch30LiteralLiouville

variable {n : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (RealCoordinates (2*n)) P]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ P] [MeasurableSpace P]
local notation "ES" => RealCoordinates (2*n)

theorem actual_native_Liouville_locally_finite
    (w : SymplecticForm ES P) (η : LiouvilleMeasure w) : IsLocallyFiniteMeasure η.measure := by
  refine ⟨fun p=>?_⟩
  let c := chartAt ES p
  let z := c p
  let f := liouvilleDensity w p
  let C : ℝ := |f z|+1
  have hp : p∈c.source := mem_chart_source ES p
  have hz : z∈c.target := c.map_source hp
  have hC : f z<C := (le_abs_self _).trans_lt (lt_add_one _)
  have hAt : ContinuousAt f z :=
    (actual_original_liouvilleDensity_continuousOn w p).continuousAt (c.open_target.mem_nhds hz)
  have hNear : c.target ∩ f ⁻¹' Iio C ∈𝓝 z :=
    inter_mem (c.open_target.mem_nhds hz) (hAt (Iio_mem_nhds hC))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hNear
  let B := Metric.ball z r
  let U := c.symm '' B
  have hT : B⊆c.target := hsub.trans inter_subset_left
  have hOp : IsOpen U := c.isOpen_image_symm_of_subset_target Metric.isOpen_ball hT
  have hpU : p∈U := ⟨z,Metric.mem_ball_self hr,c.left_inv hp⟩
  refine ⟨U,hOp.mem_nhds hpU,?_⟩
  have hMeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  change η.measure (c.symm '' B)<(∞:ℝ≥0∞)
  rw [η.local_density p B hMeas hT]
  have hLe : ∀ᵐ y ∂(volume : Measure ES).restrict B,ENNReal.ofReal (f y)≤ENNReal.ofReal C :=
    (ae_restrict_iff' hMeas).2 (Eventually.of_forall (fun y hy=>
      ENNReal.ofReal_le_ofReal (show f y<C from (hsub hy).2).le))
  have hInt := lintegral_mono_ae hLe
  rw [lintegral_const,Measure.restrict_apply_univ] at hInt
  letI : ProperSpace ES := FiniteDimensional.proper ℝ ES
  exact hInt.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)

#print axioms actual_native_Liouville_locally_finite
end CannasHarness.Smooth.Ch30IndependentUpstairsDensity
