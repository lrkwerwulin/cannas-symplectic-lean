import CannasHarness.Chapter11HoferNativeCRActualOneSidedSourceGeometry

/-! Actual sign branches, genuine square minus identity, and the
literal normal derivative of the actual branch coefficient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
set_option synthInstance.maxHeartbeats 730000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W

def nativeHoferCRActualSideCoefficient (C : W→O) (f : P→W) (b : Bool) (z : P) : O :=
  nativeHoferCRTargetSide C b (f z)

def nativeHoferCRActualSidePureNormalJet (C : W→O) (f : P→W)
    (H G : Fin 2→Fin 2→P→W) (F : Fin 2→P→W) (b : Bool) (i : Fin 2) (z : P) : W :=
  let A := nativeHoferCRActualSideCoefficient C f b
  let dA := nativeHoferCRSideJacobian C f b z (nativeHoferCRWeakFirst f 0 z)
  show W from -(dA (H i 1 z-F i z))-A z (G i 0 z-nativeHoferCRSideNormalForcing C f H b i z)

theorem native_hofer_CR_exact_reflected_side_C1_square_chain
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) (r : ℝ) (b : Bool)
    (hC : ContDiffOn ℝ 2 C (ball (0:W) r))
    (hSq : ∀ y∈ball (0:W) r,∀ w,C y (C y w)=-w)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hf : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (p : P) (γ : ℝ) (hUS : ball p γ⊆U) :
    let f := nativeHoferEvenOddExtension v
    let A := nativeHoferCRActualSideCoefficient C f b
    let S := nativeHoferCRLocalOpenSide p γ b
    ContDiffOn ℝ 1 A U ∧
      (∀ z∈S,nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z=A z) ∧
      (∀ z∈S,∀ w,A z (A z w)=-w) ∧
      ∀ z∈S,fderiv ℝ A z domainS=nativeHoferCRSideJacobian C f b z (nativeHoferCRWeakFirst f 0 z) := by
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferCRActualSideCoefficient C f b
  let C' := nativeHoferCRTargetSide C b
  let S := nativeHoferCRLocalOpenSide p γ b
  have hC' : ContDiffOn ℝ 1 C' (ball (0:W) r) :=
    (native_hofer_CR_target_side_C2 C r b hC).of_le (by norm_num)
  have hzU (z : P) (hz : z∈S) : z∈U := hUS hz.1
  refine ⟨hC'.comp hf hIm,?_,?_,?_⟩
  · intro z hz
    cases b
    · have hn : z.1<0 := hz.2
      change nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z=C (f z)
      rw [native_hofer_variable_coefficient_left _ hn.le,show f z=v z from native_hofer_even_odd_left _ hn.le]
    · have hp : 0<z.1 := hz.2
      change nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z=
        nativeHoferReflectedCoefficient (C (nativeHoferTargetConjugation (f z)))
      rw [native_hofer_variable_coefficient_open_right _ hp,
        show f z=nativeHoferTargetConjugation (v (nativeHoferSourceMirror z)) from
          native_hofer_even_odd_right _ hTrace (hzU z hz) hp.le,
        native_hofer_target_conjugation_involutive]
  · intro z hz w
    have hI := hIm (hzU z hz)
    cases b
    · exact hSq _ hI w
    · have hk : nativeHoferTargetConjugation (f z)∈ball (0:W) r := by
        rw [mem_ball_zero_iff,native_hofer_target_conjugation_norm_apply]
        exact mem_ball_zero_iff.mp hI
      exact native_hofer_reflected_coefficient_square _ (hSq _ hk) w
  · intro z hz
    have hZ : DifferentiableAt ℝ f z :=
      ((hf z (hzU z hz)).contDiffAt (hU.mem_nhds (hzU z hz))).differentiableAt one_ne_zero
    have hP : DifferentiableAt ℝ C' (f z) :=
      ((hC' _ (hIm (hzU z hz))).contDiffAt (isOpen_ball.mem_nhds (hIm (hzU z hz)))).differentiableAt one_ne_zero
    have hD := fderiv_comp (𝕜:=ℝ) (f:=f) (g:=C') z hP hZ
    exact congrArg (fun L : P→L[ℝ]O=>L domainS) hD

#print axioms native_hofer_CR_exact_reflected_side_C1_square_chain
end CannasHarness.Smooth.Ch11HoferNativeBoundary
