import CannasHarness.Chapter26ActualHW20GlobalCPLinearAction
import CannasHarness.Chapter26ActualHW20UnitaryPivotOrbit
/-! Converting the exact textbook matrix and product actions from raw
coordinate vectors to the accepted Euclidean homogeneous coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function ContinuousLinearMap
open scoped Manifold ContDiff InnerProductSpace Matrix
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch21HW16 Ch25HW19Unitary Ch26HW20Hopf
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "V" => N → ℂ
local notation "E" => EuclideanSpace ℂ N
local notation "M" => Matrix N N ℂ
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)

def hw20ComplexMatrixLinear (A : M) : E →L[ℂ] E := A.toEuclideanLin.toContinuousLinearMap

theorem hw20ComplexMatrixLinear_raw (A : M) (z : E) :
    hw20CPRawEquiv n (hw20ComplexMatrixLinear A z) = A *ᵥ hw20CPRawEquiv n z := rfl

theorem hw20ComplexMatrixLinear_apply (A : M) (z : E) (i : N) :
    hw20ComplexMatrixLinear A z i = (A *ᵥ hw20CPRawEquiv n z) i := rfl

theorem hw20EuclideanInner_raw (z u : E) :
    inner ℂ z u = vectorHerm (hw20CPRawEquiv n z) (hw20CPRawEquiv n u) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact dotProduct_comm _ _

variable {D G : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
local notation "IG" => 𝓘(ℝ,D)
variable (S : SmoothAction D G (Fin (n+1) → ℂ) (Fin (n+1) → ℂ))
  (C : G → EuclideanSpace ℂ (Fin (n+1)) →L[ℂ] EuclideanSpace ℂ (Fin (n+1)))
variable (hC : ∀ (g : G) (z : EuclideanSpace ℂ (Fin (n+1))), hw20CPRawEquiv n (C g z) = S.action g (hw20CPRawEquiv n z))

def hw20ComplexLinearLiftFromRaw : HW20ComplexLinearLift n D G where
  linear := C
  one z := (hw20CPRawEquiv n).injective ((hC 1 z).trans (S.one _))
  mul g h z := by
    apply (hw20CPRawEquiv n).injective
    rw [hC (g*h),S.mul,hC g,hC h]
  smooth := by
    let e := hw20CPRawEquiv n
    have he : ContMDiff IE IV ∞ e := (e.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff
    have he' : ContMDiff IV IE ∞ e.symm :=
      (e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff
    have hS : ContMDiff (ModelWithCorners.prod IG IE) IV ∞
        (fun p : G × E => S.action p.1 (e p.2)) :=
      S.smooth.comp (contMDiff_fst.prodMk (he.comp contMDiff_snd))
    have heq : (fun p : G × E => e.symm (S.action p.1 (e p.2))) = fun p => C p.1 p.2 :=
      funext (fun p => e.injective ((e.apply_symm_apply _).trans (hC p.1 p.2).symm))
    rw [← heq]
    exact he'.comp hS

theorem hw20ComplexLinearLiftFromRaw_fundamental (X : D) (z : E) :
    (hw20ComplexLinearLiftFromRaw S C hC).homogeneousAction.fundamental X z =
      (hw20CPRawEquiv n).symm (S.fundamental X (hw20CPRawEquiv n z)) := by
  let e := hw20CPRawEquiv n
  let O : G → V := fun g => S.action g (e z)
  have hO : ContMDiff IG IV ∞ O := S.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have heq : (fun g : G => C g z) = e.symm ∘ O :=
    funext (fun g => e.injective ((hC g z).trans (e.apply_symm_apply _).symm))
  change mfderiv IG IE (fun g : G => C g z) 1 X =
    e.symm ((mfderiv IG IV O 1 : D →L[ℝ] V) X)
  rw [heq, mfderiv_comp 1 _ (hO.mdifferentiableAt (by simp))]
  · change (mfderiv IV IE e.symm (O 1) : V →L[ℝ] E) _ = _
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun q : V →L[ℝ] E => q ((mfderiv IG IV O 1 : D →L[ℝ] V) X))
      ((e.symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.fderiv)
  · exact (e.symm.toContinuousLinearMap.restrictScalars ℝ).differentiableAt.mdifferentiableAt

#print axioms hw20EuclideanInner_raw
#print axioms hw20ComplexLinearLiftFromRaw
#print axioms hw20ComplexLinearLiftFromRaw_fundamental
end CannasHarness.Smooth.Ch26HW20NativeCP
