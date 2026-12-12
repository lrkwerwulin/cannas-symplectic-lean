import CannasHarness.Chapter28ActualFlowTwoFormVariation

/-! Actual coordinate Cartan cancellation for the native smooth
alternating two-form coefficient and actual Moser contraction germ.
No invariance of a pullback or variational equation is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeMoserCancellation
open NativeRelativeFormHomotopy
open CannasHarness.Chapter28AlternatingPrimitiveBridge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Alt2" => E [⋀^Fin 2]→L[ℝ] ℝ

/-- Exact bounded conversion commutes with the joint derivative,
including time and space directions. -/
theorem joint_twoToBilin_fderiv (A : ℝ × E → Alt2) {p : ℝ × E}
    (hA : DifferentiableAt ℝ A p) (v : ℝ × E) :
    fderiv ℝ (fun z ↦ twoToBilin (A z)) p v = twoToBilin (fderiv ℝ A p v) := by
  letI : NormedAddCommGroup (BilinearForm E) := ContinuousLinearMap.toNormedAddCommGroup
  have hT : HasFDerivAt (twoToBilin (F := E)) (twoToBilin (F := E)) (A p) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Alt2) (F := BilinearForm E) (twoToBilin (F := E))
  have H := (HasFDerivAt.comp (𝕜 := ℝ) (E := ℝ × E) (F := Alt2) (G := BilinearForm E)
    p hT hA.hasFDerivAt).fderiv
  exact congrArg (fun L : (ℝ × E) →L[ℝ] BilinearForm E ↦ L v) H

/-- Genuine Moser derivative cancellation from native spatial closedness,
the native exterior equation for alpha and the ACTUAL contraction germ.
The two-form is alternating, so no separate derivative-skew premise is
silently included. -/
theorem actual_moser_cancellation
    (A : ℝ × E → Alt2) (α : E → Dual E) (X : ℝ × E → E) (t : ℝ) (y : E)
    (hA : DifferentiableAt ℝ A (t,y)) (hα : DifferentiableAt ℝ α y)
    (hX : DifferentiableAt ℝ X (t,y))
    (hClosed : extDeriv (fun z : E ↦ A (t,z)) y = 0)
    (hContraction : (fun z : E ↦ twoToBilin (A (t,z)) (X (t,z))) =ᶠ[𝓝 y] fun z ↦ -α z)
    (hTime : ∀ a b : E, fderiv ℝ (fun z : ℝ × E ↦ twoToBilin (A z)) (t,y) (1,0) a b =
      fderiv ℝ α y a b - fderiv ℝ α y b a) (u v : E) :
    let B : ℝ × E → BilinearForm E := fun z ↦ twoToBilin (A z)
    fderiv ℝ B (t,y) (1,X (t,y)) u v + B (t,y) (fderiv ℝ X (t,y) (0,u)) v +
      B (t,y) u (fderiv ℝ X (t,y) (0,v)) = 0 := by
  dsimp only
  let B : ℝ × E → BilinearForm E := fun z ↦ twoToBilin (A z)
  have hT : HasFDerivAt (twoToBilin (F := E)) (twoToBilin (F := E)) (A (t,y)) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Alt2) (F := BilinearForm E) (twoToBilin (F := E))
  have hB : HasFDerivAt B
      ((twoToBilin (F := E)).comp (fderiv ℝ A (t,y))) (t,y) :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := ℝ × E) (F := Alt2) (G := BilinearForm E)
      (t,y) hT hA.hasFDerivAt
  have hBF : HasFDerivAt B (fderiv ℝ B (t,y)) (t,y) := hB.differentiableAt.hasFDerivAt
  have hIn : HasFDerivAt (fun z : E ↦ (t,z)) (ContinuousLinearMap.inr ℝ ℝ E) y :=
    hasFDerivAt_prodMk_right t y
  have hBS : HasFDerivAt (fun z : E ↦ B (t,z))
      ((fderiv ℝ B (t,y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := ℝ × E) (G := BilinearForm E) y hBF hIn
  have hXS := hX.hasFDerivAt.comp y hIn
  have hDer := ((hBS.clm_apply hXS).congr_of_eventuallyEq hContraction.symm).unique hα.hasFDerivAt.neg
  have hC (a b : E) : B (t,y) (fderiv ℝ X (t,y) (0,a)) b +
      fderiv ℝ B (t,y) (0,a) (X (t,y)) b = -fderiv ℝ α y a b := by
    exact congrArg (fun L : E →L[ℝ] Dual E ↦ L a b) hDer
  have hAS : DifferentiableAt ℝ (fun z : E ↦ A (t,z)) y :=
    (hA.hasFDerivAt.comp y hIn).differentiableAt
  have hSlice : fderiv ℝ (fun z : E ↦ twoToBilin (A (t,z))) y =
      (fderiv ℝ B (t,y)).comp (ContinuousLinearMap.inr ℝ ℝ E) := hBS.fderiv
  have hCyclic := twoToBilin_closed_cyclic (fun z : E ↦ A (t,z)) hAS hClosed (X (t,y)) u v
  rw [hSlice] at hCyclic
  change fderiv ℝ B (t,y) (0,X (t,y)) u v + fderiv ℝ B (t,y) (0,u) v (X (t,y)) +
    fderiv ℝ B (t,y) (0,v) (X (t,y)) u = 0 at hCyclic
  have hDskew : fderiv ℝ B (t,y) (0,u) v (X (t,y)) =
      -fderiv ℝ B (t,y) (0,u) (X (t,y)) v := by
    change fderiv ℝ (fun z : ℝ × E ↦ twoToBilin (A z)) (t,y) (0,u) v (X (t,y)) = _
    rw [joint_twoToBilin_fderiv A hA]
    exact twoToBilin_skew _ _ _
  have hSkew := twoToBilin_skew (A (t,y)) u (fderiv ℝ X (t,y) (0,v))
  have hSplit : ((1,X (t,y)) : ℝ × E) = (1,0)+(0,X (t,y)) := by simp
  change fderiv ℝ B (t,y) (1,X (t,y)) u v + B (t,y) (fderiv ℝ X (t,y) (0,u)) v +
    B (t,y) u (fderiv ℝ X (t,y) (0,v)) = 0
  rw [hSplit,map_add]
  simp only [add_apply]
  have hCu := hC u v
  have hCv := hC v u
  have hTime' := hTime u v
  change fderiv ℝ B (t,y) (1,0) u v = fderiv ℝ α y u v - fderiv ℝ α y v u at hTime'
  change B (t,y) u (fderiv ℝ X (t,y) (0,v)) = -B (t,y) (fderiv ℝ X (t,y) (0,v)) u at hSkew
  linarith only [hCyclic,hDskew,hSkew,hCu,hCv,hTime']

end CannasHarness.Chapter28NativeMoserCancellation
