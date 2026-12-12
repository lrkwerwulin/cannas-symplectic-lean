import CannasHarness.Chapter11HoferNativeCRActualFamilyHessianAndEnergyFromPointwise

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24500000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferReflectedCRPointwiseFamilyCommonHessianRaw

local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def rawTrueBranch (C : W→O) (b : Bool) : W→O :=
  let K : O := nativeHoferTargetConjugation
  if b then fun y=> -(K.comp ((C (K y)).comp K)) else C

def rawTrueForcing (C : W→O) (v : P→W) (i : Fin 2) (z : P) : W :=
  let f := nativeHoferEvenOddExtension v
  let e : Fin 2→P := ![(1,0),(0,1)]
  let D := if z.1≤0 then fderiv ℝ (fun x=>C (f x)) z
    else fderiv ℝ (fun x=>rawTrueBranch C true (f x)) z
  D (e i) (fderiv ℝ f z (1,0))

private theorem rawTrueForcing_eq (C : W→O) (v : P→W) (i : Fin 2) :
    rawTrueForcing C v i=nativeHoferCRSharedOriginalForcing C v i := by
  funext z
  unfold rawTrueForcing nativeHoferCRSharedOriginalForcing nativeHoferReflectedCoefficientWeakPartial nativeHoferCRPiecewisePartial
  split <;> rfl

theorem fixed_original_C1_family_builds_Hessian_tests_and_ae_linearized_equations
    {I : Type*} (p : P) (hp₀ : p.1=0) (R : ℝ) (hR : 0<R)
    (C : I→W→O) (v : I→P→W)
    {U : Set P} (hU : IsOpen U) (hRU : ball p R⊆U) (r : ℝ)
    (hC : ∀ k,ContDiffOn ℝ ∞ (C k) (ball (0:W) r))
    (hStd : ∀ k y,y∈ball (0:W) r→y.2=0→C k y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ k z,z∈U→z.1=0→(v k z).2=0)
    (hf : ∀ k,ContDiffOn ℝ 1 (nativeHoferEvenOddExtension (v k)) U)
    (hIm : ∀ k,MapsTo (nativeHoferEvenOddExtension (v k)) U (ball (0:W) r))
    (M N D₂ : NNReal) (hSize : (M:ℝ)*(N:ℝ)*R≤(1/4:ℝ))
    (hGrad : ∀ k z,z∈ball p R→‖fderiv ℝ (nativeHoferEvenOddExtension (v k)) z‖≤(N:ℝ))
    (hTarget : ∀ k (b : Bool) y,y∈ball (0:W) r→
      ‖fderiv ℝ (rawTrueBranch (C k) b) y‖≤(M:ℝ) ∧
      ∀ w : W,‖fderiv ℝ (fderiv ℝ (rawTrueBranch (C k) b)) y w‖≤(D₂:ℝ)*‖w‖)
    (hCR : ∀ k z,z∈ball p R→fderiv ℝ (nativeHoferEvenOddExtension (v k)) z (0,1)=
      nativeHoferVariableCoefficientExtension (fun x=>C k (v k x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension (v k)) z (1,0))) :
    let s := ball p (R/2)
    let μ := Measure.restrict ν s
    let e : Fin 2→P := ![(1,0),(0,1)]
    let q := fun (k : I) (i : Fin 2) z=>fderiv ℝ (nativeHoferEvenOddExtension (v k)) z (e i)
    let A := fun k=>nativeHoferVariableCoefficientExtension (fun x=>C k (v k x))
    ∃ (χ : P→ℝ) (m s₀ t₀ : NNReal),NativeHoferCRSharedCutoff p (R/2) (3*R/4) χ m s₀ t₀ ∧
      ∃ H : I→Fin 2→Fin 2→P→W,∀ k,
        (∀ i j,MemLp (H k i j) 2 μ) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆s→
          Integrable (fun z=>φ z • H k i j z) μ ∧
          Integrable (fun z=>fderiv ℝ φ z (e j) • q k i z) μ ∧
          (∫ z,φ z • H k i j z ∂μ)= -(∫ z,fderiv ℝ φ z (e j) • q k i z ∂μ)) ∧
        ∀ᵐ z ∂μ,H k 0 1 z=H k 1 0 z ∧
          (∀ j,H k 1 j z-A k z (H k 0 j z)=rawTrueForcing (C k) (v k) j z) ∧
          ∀ i,H k i 1 z-A k z (H k i 0 z)=rawTrueForcing (C k) (v k) i z := by
  dsimp only
  have hTarget' (k : I) (b : Bool) (y : W) (hy : y∈ball (0:W) r) :
      ‖fderiv ℝ (nativeHoferCRTargetSide (C k) b) y‖≤(M:ℝ) ∧
      ∀ w : W,‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide (C k) b)) y w‖≤(D₂:ℝ)*‖w‖ := by
    have he : nativeHoferCRTargetSide (C k) b=rawTrueBranch (C k) b := by cases b <;> rfl
    rw [he]
    exact hTarget k b y hy
  obtain ⟨χ,m,s,t,hχ,H,hH⟩ :=
    actual_native_hofer_CR_family_pointwise_supplies_common_original_Hessian
      p hp₀ R hR C v hU hRU r hC hStd hTrace hf hIm M N D₂ hSize hGrad hTarget' hCR
  refine ⟨χ,m,s,t,hχ,H,?_⟩
  intro k
  refine ⟨(hH k).1.l2,(fun i j φ hc hs=>(hH k).1.tests i j φ hc hs),?_⟩
  have hRows : ∀ᵐ z ∂(Measure.restrict ν (ball p (R/2))),∀ i,
      H k i 1 z-nativeHoferCRSharedReflectedCoefficient (C k) (v k) z (H k i 0 z)=
        nativeHoferCRSharedOriginalForcing (C k) (v k) i z :=
    ae_all_iff.mpr (hH k).1.original_residual
  filter_upwards [(hH k).2,hRows] with z hCol hRow
  exact ⟨hCol.1,fun i=>(hCol.2 i).trans (congrFun (rawTrueForcing_eq (C k) (v k) i) z).symm,
    fun i=>(hRow i).trans (congrFun (rawTrueForcing_eq (C k) (v k) i) z).symm⟩

#print axioms fixed_original_C1_family_builds_Hessian_tests_and_ae_linearized_equations
end ActualHoferReflectedCRPointwiseFamilyCommonHessianRaw
