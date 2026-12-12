import CannasHarness.Chapter28OriginalCircleOrbitQuotient

/-! Actual local original regular height sections. The original full
moment supplies its scalar value, native calibrated covector inverse,
constructed regular product and section. No product/section/fiber is an
input to the final existence theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalRegularHeightSection
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap
open CannasHarness.Chapter28OriginalCircleSemifree
open CannasHarness.Chapter28OriginalMomentFiniteOrbits
open CannasHarness.Chapter28OriginalCircleOrbitQuotient
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
local notation "MI" => 𝓘(ℝ,ℂ)

def scalarCovectorMap : ℝ →L[ℝ] (CircleModel →L[ℝ] ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight unitLieCoordinate

@[simp] theorem scalarCovectorMap_generator (t : ℝ) : scalarCovectorMap t generatorModel = t := by
  change t*unitLieCoordinate generatorModel = t
  rw [unitLieCoordinate_generator,mul_one]

/-- This is the ACTUAL native covector reconstruction at period one. -/
theorem scalarCovectorMap_readout (ξ : CircleModel →L[ℝ] ℝ) :
    scalarCovectorMap (ξ generatorModel) = ξ := by
  ext X
  change ξ generatorModel*unitLieCoordinate X = ξ X
  have he := congrArg ξ (unitLieCoordinate_smul_generator X)
  rw [map_smul,smul_eq_mul] at he
  exact (mul_comm _ _).trans he

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- At an actual nonfixed original point the required original section
is constructed on a genuine ordinary open real height interval. -/
theorem exists_original_regular_heightSection
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (μ : M → CircleModel →L[ℝ] ℝ) (hm : IsMomentMap ψ η μ)
    (hη : ψ.IsSymplectic η) (hEff : ψ.IsEffective) (p : M)
    (hp : ¬ ∀ u : Circle, ψ.action u p = p) :
    Nonempty (OriginalHeightSectionAt ψ (fun q ↦ μ q generatorModel) p) := by
  obtain ⟨C⟩ := exists_equivariantMomentProduct ψ η μ (originalCircle_toric ψ η μ hm hη hEff) p
    (originalCircle_regular_of_nonfixed ψ η μ hm p hp)
  let H : M → ℝ := fun q ↦ μ q generatorModel
  have hH : Continuous H := (scalar_moment_contMDiff ψ η μ hm).continuous
  have hV : IsOpen (scalarCovectorMap ⁻¹' C.U) := C.base_open.preimage scalarCovectorMap.continuous
  have hpV : H p ∈ scalarCovectorMap ⁻¹' C.U := by
    change scalarCovectorMap (μ p generatorModel) ∈ C.U
    rw [scalarCovectorMap_readout]
    exact C.base_center
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hV (H p) hpV
  rw [Real.ball_eq_Ioo] at hBall
  let J := Ioo (H p-r) (H p+r)
  have hJC (t : ℝ) (ht : t ∈ J) : scalarCovectorMap t ∈ C.U := hBall ht
  let W := C.product.target ∩ H ⁻¹' J
  let σ : ℝ → M := fun t ↦ momentSection C (scalarCovectorMap t)
  have hRight (t : ℝ) (ht : t ∈ J) : H (σ t) = t := by
    change μ (momentSection C (scalarCovectorMap t)) generatorModel = t
    rw [section_moment C (hJC t ht),scalarCovectorMap_generator]
  have hσ : ContinuousOn σ J :=
    (momentSection_contMDiffOn C).continuousOn.comp scalarCovectorMap.continuous.continuousOn hJC
  refine ⟨⟨W,C.product.open_target.inter (isOpen_Ioo.preimage hH),
    ⟨region_contains_original_point C,by constructor <;> linarith⟩,
    J,inferInstance,σ,hσ,?_,fun _ hq ↦ hq.2,hRight,?_⟩⟩
  · intro t ht
    exact ⟨section_mem_region C (hJC t ht),by change H (σ t) ∈ J;rw [hRight t ht];exact ht⟩
  · intro q hq
    have hcov : μ q = scalarCovectorMap (H q) := (scalarCovectorMap_readout (μ q)).symm
    have hOrbit : q ∈ ψ.orbit (momentSection C (scalarCovectorMap (H q))) := by
      rw [← moment_fiber_in_region_eq_orbit C (hJC (H q) hq.2)]
      exact ⟨hcov,hq.1⟩
    exact hOrbit

end CannasHarness.Chapter28OriginalRegularHeightSection
