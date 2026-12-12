import CannasHarness.Chapter11HoferNativeCRWholeStrongL2Approximation

/-! On one buffered ball the actual first and second derivatives of
one mollified map agree with convolution of the true weak jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 760000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRClassicalSecond (f : P→W) (i j : Fin 2) (x : P) : W :=
  fderiv ℝ (nativeHoferCRWeakFirst f i) x (nativeHoferCRWeakAxis j)

theorem native_hofer_CR_smooth_actual_partial
    (f : P→W) (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (nativeHoferCRWeakFirst f i) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact h.clm_apply contDiff_const

theorem native_hofer_CR_convolution_same_map_buffered_two_derivatives
    (p : P) (ε δ : ℝ) (f : P→W) (H : Fin 2→Fin 2→P→W)
    (η : P→ℝ) (ρ : ℝ) (hρ : δ+ρ<ε)
    (hη : ContDiff ℝ 1 η) (hS : tsupport η⊆closedBall (0:P) ρ) :
    let μ := Measure.restrict ν (ball p ε)
    let Q := nativeHoferCRWeakFirst f
    MemLp f 2 μ→(∀ i,MemLp (Q i) 2 μ)→
    (∀ (i : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ f (Q i) φ (nativeHoferCRWeakAxis i))→
    (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j))→
    let u := nativeHoferCRLocalSmoothKernel p ε f η
    (∀ i,EqOn (nativeHoferCRWeakFirst u i) (nativeHoferCRLocalSmoothKernel p ε (Q i) η) (ball p δ)) ∧
    (∀ i j,EqOn (nativeHoferCRClassicalSecond u i j)
      (nativeHoferCRLocalSmoothKernel p ε (H i j) η) (ball p δ)) := by
  dsimp only
  intro hf hQ hFirst hSecond
  let u := nativeHoferCRLocalSmoothKernel p ε f η
  let Q := nativeHoferCRWeakFirst f
  have hMargin (x : P) (hx : x∈ball p δ) : dist x p+ρ<ε := by
    linarith [mem_ball.mp hx]
  have hOne (i : Fin 2) :
      EqOn (nativeHoferCRWeakFirst u i) (nativeHoferCRLocalSmoothKernel p ε (Q i) η) (ball p δ) := by
    intro x hx
    exact native_hofer_CR_interior_weak_kernel_derivative p ε f (Q i) hf
      (nativeHoferCRWeakAxis i) (hFirst i) η hη ρ hS x (hMargin x hx)
  refine ⟨hOne,fun i j x hx=>?_⟩
  have heq :
      nativeHoferCRWeakFirst u i =ᶠ[𝓝 x] nativeHoferCRLocalSmoothKernel p ε (Q i) η := by
    have hN : ∀ᶠ y in 𝓝 x,y∈ball p δ := isOpen_ball.mem_nhds hx
    exact hN.mono (fun y hy=>hOne i hy)
  have hD : fderiv ℝ (nativeHoferCRWeakFirst u i) x=
      fderiv ℝ (nativeHoferCRLocalSmoothKernel p ε (Q i) η) x := heq.fderiv_eq
  change fderiv ℝ (nativeHoferCRWeakFirst u i) x (nativeHoferCRWeakAxis j)=_
  rw [hD]
  exact native_hofer_CR_interior_weak_kernel_derivative p ε (Q i) (H i j) (hQ i)
    (nativeHoferCRWeakAxis j) (hSecond i j) η hη ρ hS x (hMargin x hx)

#print axioms native_hofer_CR_smooth_actual_partial
#print axioms native_hofer_CR_convolution_same_map_buffered_two_derivatives
end CannasHarness.Smooth.Ch11HoferNativeBoundary
