import CannasHarness.Chapter28ActualBalancedKernelTangent

/-! Genuine horizontality of the constructed primitive kappa-alpha
on the exact native tangent of the ACTUAL full-H balanced curve.
This is not yet the closed two-form's horizontality or an identification
with a quotient projection kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualCouplingPrimitiveHorizontal
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualBalancedKernelTangent
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} (F : ActualOrbitLocalFactorization ψ p)
  (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "X" => D×Fiber
local notation "IX" => 𝓘(ℝ,X)
local instance (priority := 100) productCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)

omit [FiniteDimensional ℝ D] in
/-- Exact signed contraction of the ACTUAL Liouville form: it equals
-nu on the genuine balanced tangent, not zero by itself. -/
theorem actualProductSliceLiouville_vertical (B : LinearMap.BilinForm ℝ E) (ha : B.IsAlt)
    (b : K) (z : G×Fiber) :
    actualProductSliceLiouville (ψ := ψ) (p := p) W B z ![actualBalancedKernelTangent F W hW b z] =
      -actualSliceQuadraticMomentum F B W z.2.2 b := by
  change (1/2 : ℝ)*B z.2.2.val (actualKernelIsotropyDerivative F b z.2.2.val) = _
  rw [actualSliceQuadraticMomentum_actual,← ha.neg_eq (actualKernelIsotropyDerivative F b z.2.2.val) z.2.2.val]
  ring

/-- Exact cancellation kappa(V)-alpha(V)=0 with the previously proved
positive Hamiltonian sign. No horizontality witness is assumed. -/
theorem actualProductCouplingPrimitive_vertical (B : LinearMap.BilinForm ℝ E) (ha : B.IsAlt)
    (b : K) (z : G×Fiber) :
    actualProductCouplingPrimitive W F B z ![actualBalancedKernelTangent F W hW b z] = 0 := by
  have hK := actualProductSliceLiouville_vertical F W hW B ha b z
  have hA := actualProductCouplingPotential_negative_kernel F W B z.1 z.2.1 z.2.2 b
    ((0 : AnnK),actualInfinitesimalSlice F W hW b z.2.2)
  change actualProductSliceLiouville (ψ := ψ) (p := p) W B z ![actualBalancedKernelTangent F W hW b z] -
    actualProductCouplingPotential F W B z ![actualBalancedKernelTangent F W hW b z] = 0
  exact sub_eq_zero.mpr (hK.trans hA.symm)

/-- Actual source point, ACTUAL balanced stabilizer curve and native
curve derivative all occur literally. This closes primitive
horizontality on genuine subgroup tangents without an H smooth atlas. -/
theorem actualProductCouplingPrimitive_actual_H_curve (B : LinearMap.BilinForm ℝ E) (ha : B.IsAlt)
    (b : K) (z : G×Fiber) :
    actualBalancedKernelCurve F W hW b z 0 = z ∧
    actualProductCouplingPrimitive W F B z
      ![mfderiv 𝓘(ℝ,ℝ) IX (actualBalancedKernelCurve F W hW b z) 0 (1 : ℝ)] = 0 := by
  refine ⟨actualBalancedKernelCurve_zero F W hW b z,?_⟩
  have hJet := actualBalancedKernelCurve_native_jet F W hW b z
  have hEval := congrArg (fun v : X ↦ actualProductCouplingPrimitive W F B z ![v]) hJet
  exact hEval.trans (actualProductCouplingPrimitive_vertical F W hW B ha b z)

end CannasHarness.Chapter28ActualCouplingPrimitiveHorizontal
