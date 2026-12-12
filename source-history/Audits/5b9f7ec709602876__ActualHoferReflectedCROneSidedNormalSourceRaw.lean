import CannasHarness.Chapter11HoferNativeReflectedCRActualOneSidedNormalSource

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23500000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferReflectedCROneSidedNormalSourceRaw

local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def actualBranchTarget (C : W→O) (b : Bool) : W→O :=
  let K : O := nativeHoferTargetConjugation
  if b then fun y=> -(K.comp ((C (K y)).comp K)) else C

def originalReflectedSource (C : W→O) (f : P→W) (i : Fin 2) (z : P) : W :=
  let e : Fin 2→P := ![(1,0),(0,1)]
  let dA := if z.1≤0 then fderiv ℝ (fun x=>C (f x)) z
    else fderiv ℝ (fun x=>actualBranchTarget C true (f x)) z
  dA (e i) (fderiv ℝ f z (1,0))

def actualSideThreeTermNormal
    (C : W→O) (f : P→W) (H : Fin 2→Fin 2→P→W) (b : Bool) (i : Fin 2) (z : P) : W :=
  let e : Fin 2→P := ![(1,0),(0,1)]
  let Q := fun (j : Fin 2)=>fderiv ℝ f z (e j)
  let J := fderiv ℝ (actualBranchTarget C b) (f z)
  let J' := fderiv ℝ (fderiv ℝ (actualBranchTarget C b)) (f z) (Q 0)
  J' (Q i) (Q 0)+J (H i 0 z) (Q 0)+J (Q i) (H 0 0 z)

theorem true_original_source_normal_product_formula_on_each_open_side
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) (r : ℝ)
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z (0,1)=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z (1,0)))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let f := nativeHoferEvenOddExtension v
    let e : Fin 2→P := ![(1,0),(0,1)]
    ∃ ε>0,ball p ε⊆U ∧ ∃ γ>0,γ<ε/8 ∧ ∃ H : Fin 2→Fin 2→P→W,
      (∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p ε))) ∧
      (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
        (∫ z in ball p ε,φ z • H i j z ∂ν)=
          -(∫ z in ball p ε,fderiv ℝ φ z (e j) • fderiv ℝ f z (e i) ∂ν)) ∧
      ∀ (b : Bool) (i : Fin 2),
        let S := ball p γ∩{z : P | if b then 0<z.1 else z.1<0}
        let μ := Measure.restrict ν S
        let F := originalReflectedSource C f i
        let J := actualSideThreeTermNormal C f H b i
        IsOpen S ∧ S.Nonempty ∧ MemLp F 2 μ ∧ MemLp J 2 μ ∧
          ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→
            Integrable (fun z=>φ z • J z) μ ∧ Integrable (fun z=>fderiv ℝ φ z (1,0) • F z) μ ∧
            (∫ z,φ z • J z ∂μ)= -(∫ z,fderiv ℝ φ z (1,0) • F z ∂μ) := by
  dsimp only
  obtain ⟨ε,hε,hUε,γ,hγ,hγε,H,_G,_B,_hB,hH,hT,_hG,hSide⟩ :=
    actual_native_hofer_reflected_has_one_sided_normal_weak_forcing C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  refine ⟨ε,hε,hUε,γ,hγ,hγε,H,hH,(fun i j φ hc hs=>(hT i j φ hc hs).2.2),?_⟩
  intro b i
  have he : originalReflectedSource C (nativeHoferEvenOddExtension v) i=
      fun z=>nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis i) z
        (nativeHoferCRWeakFirst (nativeHoferEvenOddExtension v) 0 z) := by
    funext z
    unfold originalReflectedSource nativeHoferReflectedCoefficientWeakPartial nativeHoferCRPiecewisePartial
    split <;> rfl
  have hd : actualSideThreeTermNormal C (nativeHoferEvenOddExtension v) H b i=
      nativeHoferCRSideNormalForcing C (nativeHoferEvenOddExtension v) H b i := by
    cases b <;> rfl
  simpa only [he,hd,nativeHoferCRLocalOpenSide,NativeHoferCRWeakVectorTestIdentity,
    CannasHarness.Smooth.Ch11HoferEnergy.domainS] using hSide b i

#print axioms true_original_source_normal_product_formula_on_each_open_side
end ActualHoferReflectedCROneSidedNormalSourceRaw
