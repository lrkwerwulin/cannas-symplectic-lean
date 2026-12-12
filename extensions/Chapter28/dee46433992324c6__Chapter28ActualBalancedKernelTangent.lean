import CannasHarness.Chapter28NativeUnitInverseCurve
import CannasHarness.Chapter28ActualKernelSliceCurve
import CannasHarness.Chapter28RawActualClosedCoupling

/-! The ACTUAL balanced stabilizer curve on original
G × (ann K × W), with its genuine native tangent tuple. No vertical
space identity, H Lie atlas, matching jet or normal form is supplied.
Only local smoothness on the constructed real window is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBalancedKernelTangent
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualInfinitesimalSymplecticSlice
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualProductCouplingPotential
open CannasHarness.Chapter28ActualCouplingPotentialBasicSymmetry
open CannasHarness.Chapter28NativeUnitInverseCurve
open CannasHarness.Chapter28ActualKernelSliceCurve
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M} (F : ActualOrbitLocalFactorization ψ p)
  (W : Submodule ℝ E)
  (hW : ∀ (h : ↥(ψ.stabilizer p)) (w : W), stabilizerRepresentation ψ p h w.val ∈ W)
local notation "ID" => 𝓘(ℝ,D)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "AnnK" => nativeKernelAnnihilator (ψ := ψ) (p := p)
local notation "Fiber" => AnnK×W
local notation "IS" => 𝓘(ℝ,Fiber)
local notation "X" => D×Fiber
local notation "IX" => 𝓘(ℝ,X)
local instance (priority := 100) productCharts : ChartedSpace X (G×Fiber) :=
  nativeProductChartedSpace (D := D) (G := G) (S := Fiber)

/-- The literal actual full-H balanced curve, not a formal vector field. -/
def actualBalancedKernelCurve (b : K) (z : G×Fiber) (t : ℝ) : G×Fiber :=
  actualBalancedSourceMap W hW (actualKernelStabilizerCurve F b t) z

/-- The native tangent tuple to be verified below. -/
def actualBalancedKernelTangent (b : K) (z : G×Fiber) : X :=
  (-nativeLeftTangent (D := D) z.1 b.val,(0,actualInfinitesimalSlice F W hW b z.2.2))

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- The actual balanced curve starts at the original source point. -/
theorem actualBalancedKernelCurve_zero (b : K) (z : G×Fiber) :
    actualBalancedKernelCurve F W hW b z 0 = z := by
  apply Prod.ext
  · change z.1*(actualKernelStabilizerCurve F b 0).val⁻¹ = z.1
    rw [actualKernelStabilizerCurve_zero]
    simp
  · apply Prod.ext
    · rfl
    · apply Subtype.ext
      change stabilizerRepresentation ψ p (actualKernelStabilizerCurve F b 0) z.2.2.val = z.2.2.val
      rw [actualKernelStabilizerCurve_zero,map_one]
      rfl

/-- Actual native source smoothness at the base time, derived from the
ambient group curve and actual W-valued restricted operator. -/
theorem actualBalancedKernelCurve_smoothAt (b : K) (z : G×Fiber) :
    ContMDiffAt 𝓘(ℝ,ℝ) IX ∞ (actualBalancedKernelCurve F W hW b z) 0 := by
  have hGamma := actualKernelStabilizerCurve_smoothAt F b
  have hInv := (contMDiff_inv ID ∞).contMDiffAt.comp (0 : ℝ) hGamma
  have hG : ContMDiffAt 𝓘(ℝ,ℝ) ID ∞
      (fun t ↦ z.1*(actualKernelStabilizerCurve F b t).val⁻¹) 0 := contMDiffAt_const.mul hInv
  have hSlice := ((actualKernelSliceCurve_smoothOn F W hW b z.2.2) 0
    (actualKernelCurveTimeWindow_zero F b)).contDiffAt
      ((actualKernelCurveTimeWindow_open F b).mem_nhds (actualKernelCurveTimeWindow_zero F b))
  have hParam : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (z.2.1,actualKernelSliceCurve F W hW b z.2.2 t)) 0 :=
    contDiffAt_const.prodMk hSlice
  have hP : ContMDiffAt 𝓘(ℝ,ℝ) IS ∞ (fun t : ℝ ↦ (z.2.1,actualKernelSliceCurve F W hW b z.2.2 t)) 0 :=
    hParam.contMDiffAt
  have hBoth := hG.prodMk hP
  convert! hBoth using 1
  exact modelWithCornersSelf_prod

/-- Exact native derivative of the ACTUAL balanced full-H source curve:
(-dL_g b,0,A_b w). This closes the previously explicit tangent-tuple
gap without assigning an assumed smooth structure to H. -/
theorem actualBalancedKernelCurve_native_jet (b : K) (z : G×Fiber) :
    mfderiv 𝓘(ℝ,ℝ) IX (actualBalancedKernelCurve F W hW b z) 0 (1 : ℝ) =
      actualBalancedKernelTangent F W hW b z := by
  let c : ℝ → G := fun t ↦ (actualKernelStabilizerCurve F b t).val
  let gCurve : ℝ → G := fun t ↦ z.1*(c t)⁻¹
  let pCurve : ℝ → Fiber := fun t ↦ (z.2.1,actualKernelSliceCurve F W hW b z.2.2 t)
  have hc0 : c 0 = 1 := congrArg Subtype.val (actualKernelStabilizerCurve_zero F b)
  have hc := (actualKernelStabilizerCurve_smoothAt F b).mdifferentiableAt (by simp)
  have hG : MDifferentiableAt 𝓘(ℝ,ℝ) ID gCurve 0 :=
    (contMDiffAt_const.mul ((contMDiff_inv ID ∞).contMDiffAt.comp (0 : ℝ)
      (actualKernelStabilizerCurve_smoothAt F b))).mdifferentiableAt (by simp)
  have hSlice := ((actualKernelSliceCurve_smoothOn F W hW b z.2.2) 0
    (actualKernelCurveTimeWindow_zero F b)).contDiffAt
      ((actualKernelCurveTimeWindow_open F b).mem_nhds (actualKernelCurveTimeWindow_zero F b))
  have hSL : HasFDerivAt (actualKernelSliceCurve F W hW b z.2.2)
      (fderiv ℝ (actualKernelSliceCurve F W hW b z.2.2) 0) (0 : ℝ) :=
    (hSlice.differentiableAt (by simp)).hasFDerivAt
  have hConst : HasFDerivAt (fun _ : ℝ ↦ z.2.1) (0 : ℝ →L[ℝ] AnnK) (0 : ℝ) :=
    hasFDerivAt_const z.2.1 (0 : ℝ)
  have hPDer := HasFDerivAt.prodMk (𝕜 := ℝ) (E := ℝ) (F := AnnK) (G := W) hConst hSL
  have hP : MDifferentiableAt 𝓘(ℝ,ℝ) IS pCurve 0 := hPDer.differentiableAt.mdifferentiableAt
  have hProd := mfderiv_prodMk hG hP
  have hSource : (mfderiv 𝓘(ℝ,ℝ) IX (actualBalancedKernelCurve F W hW b z) 0 : ℝ →L[ℝ] X) =
      (mfderiv 𝓘(ℝ,ℝ) ID gCurve 0).prod (mfderiv 𝓘(ℝ,ℝ) IS pCurve 0) := by
    convert! hProd using 1
  have hGroup0 := native_translated_inverse_curve_jet c hc0 hc z.1
  have hCJet : mfderiv 𝓘(ℝ,ℝ) ID c 0 (1 : ℝ) = b.val := actualKernelStabilizerCurve_native_jet F b
  have hGroup : mfderiv 𝓘(ℝ,ℝ) ID gCurve 0 (1 : ℝ) = -nativeLeftTangent (D := D) z.1 b.val :=
    hGroup0.trans (congrArg (fun a : D ↦ -nativeLeftTangent (D := D) z.1 a) hCJet)
  have hSJet := actualKernelSliceCurve_native_jet F W hW b z.2.2
  rw [mfderiv_eq_fderiv] at hSJet
  have hParam : mfderiv 𝓘(ℝ,ℝ) IS pCurve 0 (1 : ℝ) = (0,actualInfinitesimalSlice F W hW b z.2.2) := by
    rw [mfderiv_eq_fderiv,hPDer.fderiv]
    change ((0 : AnnK),fderiv ℝ (actualKernelSliceCurve F W hW b z.2.2) 0 (1 : ℝ)) = _
    exact congrArg (fun w : W ↦ ((0 : AnnK),w)) hSJet
  have hValue := congrArg (fun L : ℝ →L[ℝ] X ↦ L (1 : ℝ)) hSource
  exact hValue.trans (Prod.ext hGroup hParam)

end CannasHarness.Chapter28ActualBalancedKernelTangent
