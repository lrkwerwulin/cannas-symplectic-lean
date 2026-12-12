import CannasHarness.Chapter11HoferNativeReflectedCRActualOneSidedPureNormalHessian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23600000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferReflectedCROneSidedPureNormalHessianRaw

local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def rawBranchTarget (C : W→O) (b : Bool) : W→O :=
  let K : O := nativeHoferTargetConjugation
  if b then fun y=> -(K.comp ((C (K y)).comp K)) else C

def rawOriginalSource (C : W→O) (f : P→W) (i : Fin 2) (z : P) : W :=
  let e : Fin 2→P := ![(1,0),(0,1)]
  let D := if z.1≤0 then fderiv ℝ (fun x=>C (f x)) z
    else fderiv ℝ (fun x=>rawBranchTarget C true (f x)) z
  D (e i) (fderiv ℝ f z (1,0))

def rawSourceNormal (C : W→O) (f : P→W) (H : Fin 2→Fin 2→P→W)
    (b : Bool) (i : Fin 2) (z : P) : W :=
  let e : Fin 2→P := ![(1,0),(0,1)]
  let Q := fun (j : Fin 2)=>fderiv ℝ f z (e j)
  let J := fderiv ℝ (rawBranchTarget C b) (f z)
  let J' := fderiv ℝ (fderiv ℝ (rawBranchTarget C b)) (f z) (Q 0)
  J' (Q i) (Q 0)+J (H i 0 z) (Q 0)+J (Q i) (H 0 0 z)

theorem original_Hessian_same_system_and_literal_pure_normal_on_open_halves
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) (r : ℝ)
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hSquare : ∀ y∈ball (0:W) r,∀ w,C y (C y w)=-w)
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
    let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    ∃ γ>0,closedBall p γ⊆U ∧
      ∃ H G : Fin 2→Fin 2→P→W,
        (∀ i j,MemLp (H i j) 2 (Measure.restrict ν (ball p γ))) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p γ→
          (∫ z in ball p γ,φ z • H i j z ∂ν)=
            -(∫ z in ball p γ,fderiv ℝ φ z (e j) • fderiv ℝ f z (e i) ∂ν)) ∧
        (∀ᵐ z ∂(Measure.restrict ν (ball p γ)),H 0 1 z=H 1 0 z ∧
          ∀ i,H i 1 z-A z (H i 0 z)=rawOriginalSource C f i z) ∧
        (∀ i,MemLp (G i 0) 2 (Measure.restrict ν (ball p γ)) ∧
          ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆ball p γ→
            (∫ z in ball p γ,φ z • G i 0 z ∂ν)=
              -(∫ z in ball p γ,fderiv ℝ φ z (1,0) • H i 1 z ∂ν)) ∧
        ∀ (b : Bool) (i : Fin 2),
          let S := ball p γ∩{z : P | if b then 0<z.1 else z.1<0}
          let μ := Measure.restrict ν S
          let C' := rawBranchTarget C b
          let F := rawOriginalSource C f i
          let J := rawSourceNormal C f H b i
          let N := fun z=> -(fderiv ℝ C' (f z) (fderiv ℝ f z (1,0)) (H i 1 z-F z))-
            C' (f z) (G i 0 z-J z)
          IsOpen S ∧ S.Nonempty ∧
            (∀ z∈S,A z=C' (f z) ∧ ∀ w,C' (f z) (C' (f z) w)=-w) ∧
            MemLp F 2 μ ∧ MemLp J 2 μ ∧ MemLp N 2 μ ∧
            (∀ᵐ z ∂μ,H i 0 z= -(C' (f z) (H i 1 z-F z))) ∧
            ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆S→
              Integrable (fun z=>φ z • N z) μ ∧
              Integrable (fun z=>fderiv ℝ φ z (1,0) • H i 0 z) μ ∧
              (∫ z,φ z • N z ∂μ)= -(∫ z,fderiv ℝ φ z (1,0) • H i 0 z ∂μ) := by
  dsimp only
  have he (i : Fin 2) : rawOriginalSource C (nativeHoferEvenOddExtension v) i=fun z=>
      nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis i) z
        (nativeHoferCRWeakFirst (nativeHoferEvenOddExtension v) 0 z) := by
    funext z
    unfold rawOriginalSource nativeHoferReflectedCoefficientWeakPartial nativeHoferCRPiecewisePartial
    split <;> rfl
  obtain ⟨γ,hγ,hUγ,H,G,hH,hT,hAE,hG,hS⟩ :=
    actual_native_hofer_reflected_has_one_sided_pure_normal_weak_Hessian C v hU hC hSquare
      hStd hTrace hF hIm hCR p hp hp₀
  refine ⟨γ,hγ,hUγ,H,G,hH,(fun i j φ hc hs=>(hT i j φ hc hs).2.2),?_,
    (fun i=>⟨(hG i).1,fun φ hc hs=>((hG i).2 φ hc hs).2.2⟩),?_⟩
  · exact hAE.mono (fun z hz=>⟨hz.1,fun i=>(hz.2.2 i).trans (congrFun (he i) z).symm⟩)
  · intro b i
    have hB : rawBranchTarget C b=nativeHoferCRTargetSide C b := by cases b <;> rfl
    rcases hS b i with ⟨hO,hNE,hA,hL,hD,hN,hI,hWeak⟩
    simp only [hB,he i]
    exact ⟨hO,hNE,hA,hL,hD,hN,hI,fun φ hc hs=>(hWeak φ hc hs).2⟩

#print axioms original_Hessian_same_system_and_literal_pure_normal_on_open_halves
end ActualHoferReflectedCROneSidedPureNormalHessianRaw
