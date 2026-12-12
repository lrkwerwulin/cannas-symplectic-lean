import CannasHarness.Chapter11HoferNativeReflectedCoefficientNormalModulus
import CannasHarness.Chapter11HoferNativeRectangularStokes
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Zero signed Jacobian integral for the actual two coordinates on
a rectangle. This uses the exact previously checked planar Stokes
theorem on the literal form u dv, rather than assuming the cross-term
cancels or using an unrelated Euclidean chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11100000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
open Set MeasureTheory Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel

def nativeHoferCRTestRectangle (a b c d : ℝ) : Set P := Ioc a b ×ˢ Ioc c d
def nativeHoferCRClosedRectangle (a b c d : ℝ) : Set P := Icc a b ×ˢ Icc c d
def nativeHoferCRRectMeasure (a b c d : ℝ) : Measure P :=
  ((volume : Measure ℝ).prod volume).restrict (nativeHoferCRTestRectangle a b c d)
def nativeHoferCRRectIntegral (a b c d : ℝ) (g : P→ℝ) : ℝ :=
  ∫ z, g z ∂nativeHoferCRRectMeasure a b c d

theorem native_hofer_CR_rectangle_subset_closed (a b c d : ℝ) :
    nativeHoferCRTestRectangle a b c d⊆nativeHoferCRClosedRectangle a b c d :=
  Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

theorem native_hofer_CR_rectangle_measurable (a b c d : ℝ) :
    MeasurableSet (nativeHoferCRTestRectangle a b c d) := measurableSet_Ioc.prod measurableSet_Ioc

theorem native_hofer_CR_rectangle_integrable
    (a b c d : ℝ) (g : P→ℝ) (hg : ContinuousOn g (nativeHoferCRClosedRectangle a b c d)) :
    Integrable g (nativeHoferCRRectMeasure a b c d) := by
  have h : IntegrableOn g (nativeHoferCRClosedRectangle a b c d) ((volume : Measure ℝ).prod volume) :=
    hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact h.mono_set (native_hofer_CR_rectangle_subset_closed a b c d)

structure NativeHoferCRTestZeroFaces {Z : Type*} [Zero Z] (f : P→Z) (a b c d : ℝ) : Prop where
  left : ∀ t∈Icc c d,f (a,t)=0
  right : ∀ t∈Icc c d,f (b,t)=0
  lower : ∀ s∈Icc a b,f (s,c)=0
  upper : ∀ s∈Icc a b,f (s,d)=0

def nativeHoferCRTestJacobian (u v : P→ℝ) (z : P) : ℝ :=
  fderiv ℝ u z domainS * fderiv ℝ v z domainT -
  fderiv ℝ u z domainT * fderiv ℝ v z domainS

def nativeHoferCRTestPairForm (u v : P→ℝ) : PlaneOneCoefficients :=
  fun z=>u z • (ContinuousAlternatingMap.ofSubsingleton ℝ P ℝ (0:Fin 1)) (fderiv ℝ v z)

theorem native_hofer_CR_test_pair_form_smooth (u v : P→ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (nativeHoferCRTestPairForm u v) := by
  let T := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=P) (F:=ℝ)
    (0:Fin 1)).toContinuousLinearEquiv
  have hD : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  exact hu.smul (T.contDiff.comp hD)

theorem native_hofer_CR_test_pair_form_coefficient (u v : P→ℝ) (e z : P) :
    nativePlaneCoefficient (nativeHoferCRTestPairForm u v) e z=u z*fderiv ℝ v z e := rfl

theorem native_hofer_CR_test_pair_form_exterior (u v : P→ℝ)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (z : P) :
    Form.eval₂ (Form.exteriorDerivative (nativeHoferCRTestPairForm u v)) z domainS domainT=
      nativeHoferCRTestJacobian u v z := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  have hdU := hu.differentiable (by simp) z
  have hdV := hD.differentiable (by simp) z
  have hProd (e q : P) :
      fderiv ℝ (fun y=>u y*fderiv ℝ v y e) z q=
        u z * fderiv ℝ (fderiv ℝ v) z q e + fderiv ℝ v z e * fderiv ℝ u z q := by
    let ev := ContinuousLinearMap.apply ℝ ℝ e
    have he : HasFDerivAt (fun y=>fderiv ℝ v y e) (ev.comp (fderiv ℝ (fderiv ℝ v) z)) z :=
      ev.hasFDerivAt.comp z hdV.hasFDerivAt
    rw [fderiv_fun_mul hdU he.differentiableAt,he.fderiv]
    rfl
  let B := nativeHoferCRTestPairForm u v
  have hB := native_hofer_CR_test_pair_form_smooth u v hu hv
  have hs : nativePlaneCoefficient B domainS=(fun y=>u y*fderiv ℝ v y domainS) :=
    funext (native_hofer_CR_test_pair_form_coefficient u v domainS)
  have ht : nativePlaneCoefficient B domainT=(fun y=>u y*fderiv ℝ v y domainT) :=
    funext (native_hofer_CR_test_pair_form_coefficient u v domainT)
  change Form.eval₂ (Form.exteriorDerivative B) z domainS domainT=_
  rw [actual_plane_exterior_pair_eq_partial_difference B hB z,ht,hs,hProd,hProd]
  have hSym : IsSymmSndFDerivAt ℝ v z := hv.contDiffAt.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  rw [hSym.eq domainS domainT]
  unfold nativeHoferCRTestJacobian
  ring

/-- Stokes on the exact product Lebesgue rectangle, with the test
trace zero on all four faces. Only u needs the trace hypothesis. -/
theorem actual_native_hofer_CR_test_jacobian_integral_zero
    (u v : P→ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (a b c d : ℝ) (hab : a≤b) (hcd : c≤d) (hFace : NativeHoferCRTestZeroFaces u a b c d) :
    nativeHoferCRRectIntegral a b c d (nativeHoferCRTestJacobian u v)=0 := by
  let B := nativeHoferCRTestPairForm u v
  have hB := native_hofer_CR_test_pair_form_smooth u v hu hv
  have hExt : (fun z=>Form.eval₂ (Form.exteriorDerivative B) z domainS domainT)=
      nativeHoferCRTestJacobian u v := funext (native_hofer_CR_test_pair_form_exterior u v hu hv)
  have h := actual_plane_rectangle_stokes B hB a b c d hab hcd
  rw [hExt] at h
  have hV :
      (∫ t in c..d,nativePlaneCoefficient B domainT (b,t)-nativePlaneCoefficient B domainT (a,t))=0 := by
    calc
      _ = ∫ t in c..d,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t∈Icc c d := (uIcc_of_le hcd) ▸ ht
        change nativePlaneCoefficient B domainT (b,t)-nativePlaneCoefficient B domainT (a,t)=0
        rw [show nativePlaneCoefficient B domainT (b,t)=u (b,t)*fderiv ℝ v (b,t) domainT from
            native_hofer_CR_test_pair_form_coefficient u v domainT _,
          show nativePlaneCoefficient B domainT (a,t)=u (a,t)*fderiv ℝ v (a,t) domainT from
            native_hofer_CR_test_pair_form_coefficient u v domainT _,
          hFace.right t ht',hFace.left t ht',zero_mul,zero_mul,sub_zero]
      _ = 0 := intervalIntegral.integral_zero
  have hS :
      (∫ s in a..b,nativePlaneCoefficient B domainS (s,d)-nativePlaneCoefficient B domainS (s,c))=0 := by
    calc
      _ = ∫ s in a..b,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hs' : s∈Icc a b := (uIcc_of_le hab) ▸ hs
        change nativePlaneCoefficient B domainS (s,d)-nativePlaneCoefficient B domainS (s,c)=0
        rw [show nativePlaneCoefficient B domainS (s,d)=u (s,d)*fderiv ℝ v (s,d) domainS from
            native_hofer_CR_test_pair_form_coefficient u v domainS _,
          show nativePlaneCoefficient B domainS (s,c)=u (s,c)*fderiv ℝ v (s,c) domainS from
            native_hofer_CR_test_pair_form_coefficient u v domainS _,
          hFace.upper s hs',hFace.lower s hs',zero_mul,zero_mul,sub_zero]
      _ = 0 := intervalIntegral.integral_zero
  rw [hV,hS,sub_zero] at h
  exact h

#print axioms native_hofer_CR_rectangle_integrable
#print axioms native_hofer_CR_test_pair_form_exterior
#print axioms actual_native_hofer_CR_test_jacobian_integral_zero
end CannasHarness.Smooth.Ch11HoferNativeBoundary
