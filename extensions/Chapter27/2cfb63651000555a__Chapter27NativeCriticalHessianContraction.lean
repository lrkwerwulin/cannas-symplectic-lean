import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Topology Matrix
namespace CannasHarness.Smooth.Ch27MorseHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual continuous-linear dictionary from native alternating1forms to
covectors. Its evaluation is proved, not supplied as an interface. -/
def oneAltToCovector : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem oneAltToCovector_apply (a : E [⋀^Fin 1]→L[ℝ] ℝ) (v : E) :
    oneAltToCovector a v = a ![v] := by
  exact congrArg (fun b : E [⋀^Fin 1]→L[ℝ] ℝ => b ![v])
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).apply_symm_apply a)

/-- The genuine linear operator omega_p contracted with the native
linearization L. This is a constructed operator, not a Hessian witness. -/
def contractionHessianOperator (a : E [⋀^Fin 2]→L[ℝ] ℝ) (L : E →L[ℝ] E) :
    E →L[ℝ] (E →L[ℝ] ℝ) := oneAltToCovector.comp (a.curryLeft.comp L)

theorem contractionHessianOperator_apply (a : E [⋀^Fin 2]→L[ℝ] ℝ) (L : E →L[ℝ] E) (u v : E) :
    contractionHessianOperator a L u v = a ![L u,v] :=
  oneAltToCovector_apply (a.curryLeft (L u)) v

/-- Native local analytic supplier: IF the actual local moment differential
is omega(y)(Y(y),-), and the ACTUAL field is0atp, then differentiating gives
the actual Frechet Hessian omega(p)(D Y(p)-,-). No Hessian, second variation
or vanishing derivative-of-omega term is assumed. W and Y are native maps
and their actual differentiability is the only regularity premise here.

This is explicitly a COORDINATE CALCULUS supplier. Constructing W/Y from
the original manifold/action and deriving this differential equation are
separate geometric work; this theorem alone is NOT A1 or Morse-Bott. -/
theorem hasFDerivAt_actual_critical_differential
    (f : E → ℝ) (W : E → E [⋀^Fin 2]→L[ℝ] ℝ) (Y : E → E) (p : E)
    (hW : DifferentiableAt ℝ W p) (hY : DifferentiableAt ℝ Y p) (hY0 : Y p = 0)
    (hdf : ∀ᶠ y in 𝓝 p, ∀ v : E, fderiv ℝ f y v = W y ![Y y,v]) :
    HasFDerivAt (fderiv ℝ f) (contractionHessianOperator (W p) (fderiv ℝ Y p)) p := by
  let C :=
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)).toContinuousLinearMap
  have hCd : HasFDerivAt (fun a : E [⋀^Fin 2]→L[ℝ] ℝ => a.curryLeft) C (W p) := by
    convert! C.hasFDerivAt (x := W p) using 0
  have hC : HasFDerivAt (fun y => (W y).curryLeft) (C.comp (fderiv ℝ W p)) p := by
    exact HasFDerivAt.comp (f := W) (f' := fderiv ℝ W p)
      (g := fun a : E [⋀^Fin 2]→L[ℝ] ℝ => a.curryLeft) (g' := C) p hCd hW.hasFDerivAt
  have hK := hC.clm_apply hY.hasFDerivAt
  have hs : (C (W p)).comp (fderiv ℝ Y p) + (C.comp (fderiv ℝ W p)).flip (Y p) =
      (W p).curryLeft.comp (fderiv ℝ Y p) := by
    apply ContinuousLinearMap.ext
    intro u
    change (W p).curryLeft (fderiv ℝ Y p u) +
      (fderiv ℝ W p u).curryLeft (Y p) = (W p).curryLeft (fderiv ℝ Y p u)
    rw [hY0,map_zero,add_zero]
  have hK' : HasFDerivAt (fun y => (W y).curryLeft (Y y))
      ((W p).curryLeft.comp (fderiv ℝ Y p)) p := hK.congr_fderiv hs
  have hCov := (oneAltToCovector (E := E)).hasFDerivAt.comp p hK'
  have he : fderiv ℝ f =ᶠ[𝓝 p] (fun y => oneAltToCovector ((W y).curryLeft (Y y))) := by
    filter_upwards [hdf] with y hy
    apply ContinuousLinearMap.ext
    intro v
    exact (hy v).trans (oneAltToCovector_apply ((W y).curryLeft (Y y)) v).symm
  exact hCov.congr_of_eventuallyEq he

theorem actual_critical_hessian_value
    (f : E → ℝ) (W : E → E [⋀^Fin 2]→L[ℝ] ℝ) (Y : E → E) (p : E)
    (hW : DifferentiableAt ℝ W p) (hY : DifferentiableAt ℝ Y p) (hY0 : Y p = 0)
    (hdf : ∀ᶠ y in 𝓝 p, ∀ v : E, fderiv ℝ f y v = W y ![Y y,v]) (u v : E) :
    fderiv ℝ (fderiv ℝ f) p u v = W p ![fderiv ℝ Y p u,v] := by
  have h := (hasFDerivAt_actual_critical_differential f W Y p hW hY hY0 hdf).fderiv
  exact (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) h).trans
    (contractionHessianOperator_apply (W p) (fderiv ℝ Y p) u v)

/-- With genuine omega nondegeneracy, the ACTUAL native Hessian kernel is
EXACTLY the native linearized-field kernel. Still coordinate-supplier scope,
not an assumed Morse-Bott kernel equality for the original manifold. -/
theorem actual_critical_hessian_kernel
    (f : E → ℝ) (W : E → E [⋀^Fin 2]→L[ℝ] ℝ) (Y : E → E) (p : E)
    (hW : DifferentiableAt ℝ W p) (hY : DifferentiableAt ℝ Y p) (hY0 : Y p = 0)
    (hdf : ∀ᶠ y in 𝓝 p, ∀ v : E, fderiv ℝ f y v = W y ![Y y,v])
    (hND : ∀ u : E, (∀ v : E, W p ![u,v] = 0) → u = 0) (u : E) :
    fderiv ℝ (fderiv ℝ f) p u = 0 ↔ fderiv ℝ Y p u = 0 := by
  constructor
  · intro hu
    apply hND
    intro v
    exact (actual_critical_hessian_value f W Y p hW hY hY0 hdf u v).symm.trans
      (congrArg (fun L : E →L[ℝ] ℝ => L v) hu)
  · intro hu
    apply ContinuousLinearMap.ext
    intro v
    rw [actual_critical_hessian_value f W Y p hW hY hY0 hdf,hu]
    exact (W p).map_coord_zero (0 : Fin 2) rfl

#print axioms oneAltToCovector
#print axioms oneAltToCovector_apply
#print axioms contractionHessianOperator
#print axioms contractionHessianOperator_apply
#print axioms hasFDerivAt_actual_critical_differential
#print axioms actual_critical_hessian_value
#print axioms actual_critical_hessian_kernel
end CannasHarness.Smooth.Ch27MorseHessian
