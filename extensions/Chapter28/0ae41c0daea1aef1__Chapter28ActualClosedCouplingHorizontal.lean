import CannasHarness.Chapter28ActualCouplingCylinderBasic

/-! Actual Omega horizontality on the GENUINE native full-H balanced
orbit tangents. The proof is exterior naturality on the constructed
open cylinder plus its proved time-constant/vertical-zero split. No
horizontality equation, H atlas or quotient-kernel witness is assumed. -/
attribute [local instance] ContinuousAlternatingMap.instNormedAddCommGroup
attribute [local instance] ContinuousAlternatingMap.instSeminormedAddCommGroup
attribute [local instance] ContinuousAlternatingMap.instNormedSpace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualClosedCouplingHorizontal
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Smooth.Ch06PullbackCalculus
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28ActualProductCouplingTwoForm
open CannasHarness.Chapter28ActualKernelSliceCurve
open CannasHarness.Chapter28ActualBalancedKernelTangent
open CannasHarness.Chapter28ActualBalancedChartCylinder
open CannasHarness.Chapter28ActualCouplingCylinderBasic
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} (F : ActualOrbitLocalFactorization ψ p)
  (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
  (omega : M → LinearMap.BilinForm ℝ E) (ha : (omega p).IsAlt)
  (homega : ∀ (g : G) (u v : E), omega (ψ.action g p)
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) = omega p u v)
local notation "ID" => 𝓘(ℝ,D)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "IS" => 𝓘(ℝ,Fiber)
local notation "X" => D×Fiber
local notation "IX" => 𝓘(ℝ,X)
local notation "J" => 𝓘(ℝ,ℝ×X)
local notation "β" => actualProductCouplingPrimitive W F (omega p)
local notation "Ω" => actualProductCouplingTwoForm W F (omega p)
local instance (priority := 100) productCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)
local instance productManifold : IsManifold IX ∞ (G×Fiber) := by
  have h : IsManifold ((ID).prod IS) ∞ (G×Fiber) := inferInstance
  convert! h using 1
  exact modelWithCornersSelf_prod

-- Exact standard Mathlib tensor norms, re-exposed for these concrete
-- original model types; no alternative norm or extra premise.
local instance cylinderTensorNorm (k : ℕ) : NormedAddCommGroup ((ℝ×X) [⋀^Fin k]→L[ℝ] ℝ) := by
  have i := ContinuousAlternatingMap.instNormedAddCommGroup (𝕜 := ℝ) (E := ℝ×X) (F := ℝ) (ι := Fin k)
  exact i
local instance cylinderTensorSpace (k : ℕ) : NormedSpace ℝ ((ℝ×X) [⋀^Fin k]→L[ℝ] ℝ) := by
  have i := ContinuousAlternatingMap.instNormedSpace (𝕜 := ℝ) (𝕜' := ℝ) (E := ℝ×X) (F := ℝ) (ι := Fin k)
  exact i
local instance spatialTensorNorm (k : ℕ) : NormedAddCommGroup (X [⋀^Fin k]→L[ℝ] ℝ) := by
  have i := ContinuousAlternatingMap.instNormedAddCommGroup (𝕜 := ℝ) (E := X) (F := ℝ) (ι := Fin k)
  exact i
local instance spatialTensorSpace (k : ℕ) : NormedSpace ℝ (X [⋀^Fin k]→L[ℝ] ℝ) := by
  have i := ContinuousAlternatingMap.instNormedSpace (𝕜 := ℝ) (𝕜' := ℝ) (E := X) (F := ℝ) (ι := Fin k)
  exact i

include ha homega in
/-- Full literal native horizontality of the actually constructed
closed coupling form, for every original source point and tangent.
The vector is the proved derivative of an actual full-H orbit curve. -/
theorem actualProductCouplingTwoForm_vertical (b : K) (z : G×Fiber) (v : X) :
    Ω z ![actualBalancedKernelTangent F W hW b z,v] = 0 := by
  let c := chartAt X z
  let y := c z
  let flow : ℝ×X → G×Fiber := actualBalancedChartCylinder F W hW b z
  let S : Set (ℝ×X) := actualBalancedChartCylinderDomain F W b z
  let B : ℝ×X → (ℝ×X) [⋀^Fin 1]→L[ℝ] ℝ := actualBalancedPrimitiveCylinder F W hW omega b z
  let dF : (ℝ×X) →L[ℝ] X := mfderiv J IX flow ((0 : ℝ),y)
  let dC : X →L[ℝ] X := mfderiv IX IX c.symm y
  have hy : y ∈ c.target := c.map_source (mem_chart_source X z)
  have hz : ((0 : ℝ),y) ∈ S := ⟨actualKernelCurveTimeWindow_zero F b,hy⟩
  have hCP : c.symm y = z := c.left_inv (mem_chart_source X z)
  have hPoint : flow ((0 : ℝ),y) = z := (actualBalancedKernelCurve_zero F W hW b (c.symm y)).trans hCP
  have hTime : dF (1,0) = actualBalancedKernelTangent F W hW b z :=
    (actualBalancedChartCylinder_time F W hW b z y hy).trans
      (congrArg (actualBalancedKernelTangent F W hW b) hCP)
  have hFixed : actualBalancedSourceMap W hW (actualKernelStabilizerCurve F b 0) = id :=
    funext fun q ↦ actualBalancedKernelCurve_zero F W hW b q
  have hFixedJet : (mfderiv IX IX (actualBalancedSourceMap W hW (actualKernelStabilizerCurve F b 0))
      (c.symm y) : X →L[ℝ] X) = ContinuousLinearMap.id ℝ X := by
    rw [hFixed,mfderiv_id]
    rfl
  have hCJ : dC = ContinuousLinearMap.id ℝ X := chart_inverse_base (E := X) (M := G×Fiber) z
  have hSpace := actualBalancedChartCylinder_spatial F W hW b z 0
    (actualKernelCurveTimeWindow_zero F b) y hy v
  have hFixedValue := congrArg (fun L : X →L[ℝ] X ↦ L (dC v)) hFixedJet
  have hCV := congrArg (fun L : X →L[ℝ] X ↦ L v) hCJ
  have hSpatial : dF (0,v) = v := hSpace.trans (hFixedValue.trans hCV)
  have hB := actualProductCouplingPrimitive_smooth W F (omega p) hW
  have hNat := exteriorDerivative_pullback_onOpen (E := ℝ×X) (F := X) (M := ℝ×X) (N := G×Fiber)
    flow (actualBalancedChartCylinderDomain_open F W b z)
    (actualBalancedChartCylinder_smoothOn F W hW b z) β hB ((0 : ℝ),y) hz
  rw [exteriorDerivative_model] at hNat
  have hNorm : extDeriv (𝕜 := ℝ) B ((0 : ℝ),y) =
      (show X [⋀^Fin 2]→L[ℝ] ℝ from Ω (flow ((0 : ℝ),y))).compContinuousLinearMap dF := hNat
  have hNatValue := congrArg (fun A : (ℝ×X) [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![((1,0) : ℝ×X),(0,v)]) hNorm
  have hExpand : ((show X [⋀^Fin 2]→L[ℝ] ℝ from Ω (flow ((0 : ℝ),y))).compContinuousLinearMap dF)
      ![((1,0) : ℝ×X),(0,v)] = Ω (flow ((0 : ℝ),y))
        (fun j : Fin 2 ↦ dF ((![(1,0),(0,v)] : Fin 2 → ℝ×X) j)) := rfl
  have hVec : (fun j : Fin 2 ↦ dF ((![(1,0),(0,v)] : Fin 2 → ℝ×X) j)) =
      (![actualBalancedKernelTangent F W hW b z,v] : Fin 2 → X) := by
    funext j
    fin_cases j
    · exact hTime
    · exact hSpatial
  have hVecEval := congrArg (fun args : Fin 2 → X ↦ Ω (flow ((0 : ℝ),y)) args) hVec
  have hPointEval := congrArg (fun q : G×Fiber ↦ Ω q ![actualBalancedKernelTangent F W hW b z,v]) hPoint
  have hNative := hNatValue.trans (hExpand.trans (hVecEval.trans hPointEval))
  exact hNative.symm.trans (actualBalancedPrimitiveCylinder_exterior_zero F W hW omega ha homega b z v)

include ha homega in
/-- Actual full-H orbit curve and its native derivative occur in the
statement itself. Zero time is the literal source point, not a supplied
identification of an abstract stabilizer Lie algebra. -/
theorem actualProductCouplingTwoForm_actual_H_curve (b : K) (z : G×Fiber) (v : X) :
    actualBalancedKernelCurve F W hW b z 0 = z ∧
      Ω z ![mfderiv 𝓘(ℝ,ℝ) IX (actualBalancedKernelCurve F W hW b z) 0 (1 : ℝ),v] = 0 := by
  refine ⟨actualBalancedKernelCurve_zero F W hW b z,?_⟩
  have hJet := actualBalancedKernelCurve_native_jet F W hW b z
  have hEval := congrArg (fun u : X ↦ Ω z ![u,v]) hJet
  exact hEval.trans (actualProductCouplingTwoForm_vertical F W hW omega ha homega b z v)

end CannasHarness.Chapter28ActualClosedCouplingHorizontal
