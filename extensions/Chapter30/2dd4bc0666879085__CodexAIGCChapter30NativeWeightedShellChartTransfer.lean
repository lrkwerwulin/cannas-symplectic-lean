import CannasHarness.CodexAIGCChapter30NativeWeightedShellLimit
import CannasHarness.CodexAIGCChapter30NativeRadialModelBridge

/-! Exact transport from literal weighted-model shell coefficients
to genuine compact-form charts, preserving ordered orientation and
the volume normalization. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4700000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped Manifold ContDiff Topology
open Metric Set Filter MeasureTheory Module
open ContinuousAlternatingMap ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanBoundary
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision

def blockCoordinatesEquiv (m : ℕ) : Model (m+1) ≃L[ℝ] ConePi m :=
  (sphereAmbientBasis m).equivFun.toContinuousLinearEquiv

theorem blockCoordinatesEquiv_apply (m : ℕ) (z : Model (m+1)) :
    blockCoordinatesEquiv m z = sphereAmbientCoordinates m z := by
  funext i
  exact (sphereAmbientCoordinates_apply m z i).symm

theorem blockCoordinatesEquiv_measurePreserving (m : ℕ) : MeasurePreserving (blockCoordinatesEquiv m) := by
  rw [show (blockCoordinatesEquiv m : Model (m+1) → ConePi m) = sphereAmbientCoordinates m
    from funext (blockCoordinatesEquiv_apply m)]
  exact sphereAmbientCoordinates_measurePreserving m

theorem blockCoordinatesEquiv_basis (m : ℕ) (i : Fin ((m*2+1)+1)) :
    blockCoordinatesEquiv m (sphereAmbientBasis m i) = Pi.basisFun ℝ (Fin ((m*2+1)+1)) i := by
  funext j
  rw [Pi.basisFun_apply]
  change (sphereAmbientBasis m).repr (sphereAmbientBasis m i) j = (Pi.single i (1:ℝ) : ConePi m) j
  rw [Basis.repr_self]
  by_cases h : i = j <;> simp [h,eq_comm]

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ConePi m) M]
  [IsManifold 𝓘(ℝ,ConePi m) ∞ M]

def actualWeightedChartTensor {k : ℕ} (A : Form (Model (m+1)) (Model (m+1)) k)
    (y : ConePi m) : NativeAlt (ConePi m) k :=
  let L := (blockCoordinatesEquiv m).symm
  (show NativeAlt (Model (m+1)) k from A (L y)).compContinuousLinearMap L.toContinuousLinearMap

/-- Matching the original scalar cutoff as a germ, and matching the
actual primitive tensor at the chart point, force the actual signed
dχ-wedge correction coefficient. -/
theorem weightedShell_chartCoeff_matches
    (U : TopologicalSpace.Opens M) (β : Form (ConePi m) U (m*2+1))
    (χ : M → ℝ) (hχ : ContMDiff 𝓘(ℝ,ConePi m) 𝓘(ℝ,ℝ) ∞ χ)
    (p : M) {y : ConePi m} (hy : y ∈ (chartAt (ConePi m) p).target)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (A : Form (Model (m+1)) (Model (m+1)) (m*2+1))
    (hlocal : χ ∘ (chartAt (ConePi m) p).symm =ᶠ[𝓝 y]
      squaredRadialCutoff ψ ∘ (blockCoordinatesEquiv m).symm)
    (hform : Form.inChart (nativeOpenFormExtend U β) p y = actualWeightedChartTensor A y) :
    topFormCoefficient (Pi.basisFun ℝ (Fin ((m*2+1)+1))) (nativeCutoffCorrection U χ β) p y =
      squaredRadialCorrectionCoeff ψ A ((blockCoordinatesEquiv m).symm y) := by
  let L := (blockCoordinatesEquiv m).symm
  let b := Pi.basisFun ℝ (Fin ((m*2+1)+1))
  let c := sphereAmbientBasis m
  let f := squaredRadialCutoff (m := m) ψ
  have hF : DifferentiableAt ℝ f (L y) :=
    ((hψ.comp (contDiff_norm_sq ℝ)).differentiable (by simp)) _
  have hL : fderiv ℝ (L : ConePi m → Model (m+1)) y = L.toContinuousLinearMap :=
    L.toContinuousLinearMap.fderiv
  have hD : fderiv ℝ (f ∘ L) y = (fderiv ℝ f (L y)).comp L.toContinuousLinearMap :=
    (fderiv_comp y hF L.differentiableAt).trans (congrArg ((fderiv ℝ f (L y)).comp) hL)
  unfold topFormCoefficient
  rw [nativeCutoffCorrection_inChart_wedge U χ hχ β p hy,hlocal.fderiv_eq,hform,hD]
  let B : NativeAlt (Model (m+1)) (m*2+1) := A (L y)
  change (wedgeCovector ((fderiv ℝ f (L y)).comp L.toContinuousLinearMap)
    (B.compContinuousLinearMap L.toContinuousLinearMap)) b = _
  rw [← wedgeCovector_comp]
  change (wedgeCovector (fderiv ℝ f (L y)) B) (fun i => L (b i)) =
    (wedgeCovector (fderiv ℝ f (L y)) B) c
  apply congrArg (fun v : Fin ((m*2+1)+1) → Model (m+1) => wedgeCovector (fderiv ℝ f (L y)) B v)
  funext i
  exact (blockCoordinatesEquiv m).symm_apply_eq.mpr (blockCoordinatesEquiv_basis m i).symm

omit [IsManifold 𝓘(ℝ,ConePi m) ∞ M] in
/-- Integrate the actual compact chart correction. The equality on the
actual chart and zero exterior coefficient use the literal coordinate
model; no positive determinant or Haar scaling constant is assumed. -/
theorem weightedShell_chartIntegral_transfer
    (C : Form (ConePi m) M ((m*2+1)+1)) (p : M)
    (ψ : ℝ → ℝ) (A : Form (Model (m+1)) (Model (m+1)) (m*2+1))
    (hchart : ∀ y ∈ (chartAt (ConePi m) p).target,
      topFormCoefficient (Pi.basisFun ℝ (Fin ((m*2+1)+1))) C p y =
        squaredRadialCorrectionCoeff ψ A ((blockCoordinatesEquiv m).symm y))
    (hoff : ∀ y ∉ (chartAt (ConePi m) p).target,
      squaredRadialCorrectionCoeff ψ A ((blockCoordinatesEquiv m).symm y) = 0) :
    topFormChartIntegral volume (Pi.basisFun ℝ (Fin ((m*2+1)+1))) C p
      (chartAt (ConePi m) p).target =
      ∫ z : Model (m+1), squaredRadialCorrectionCoeff ψ A z := by
  let e := chartAt (ConePi m) p
  let L := blockCoordinatesEquiv m
  let f := squaredRadialCorrectionCoeff ψ A
  let g : ConePi m → ℝ := f ∘ L.symm
  unfold topFormChartIntegral
  rw [setIntegral_congr_fun e.open_target.measurableSet hchart,
    setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  have h := (blockCoordinatesEquiv_measurePreserving m).integral_comp L.toHomeomorph.measurableEmbedding g
  exact h.symm.trans (integral_congr_ae <| Eventually.of_forall fun z => by
    change f (L.symm (L z)) = f z
    rw [L.symm_apply_apply])

end CannasHarness.Smooth.NativeCartanExcision
