import CannasHarness.Chapter11HoferNativeReflectedCRActualL2ResidualAE

/-! True test uniqueness on the intersection of two actual balls.
The output linearized equation is for the first Hessian witness,
not a substitution of the second one. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 800000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_common_ball_weak_vector_representatives_ae
    (p : P) (γ ε δ : ℝ) (hγε : γ≤ε) (hγδ : γ≤δ)
    (q g h : P→W) (e : P)
    (hg : MemLp g 2 ((ν).restrict (ball p ε))) (hh : MemLp h 2 ((ν).restrict (ball p δ)))
    (hG : ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity ((ν).restrict (ball p ε)) q g φ e)
    (hH : ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆ball p δ→
      NativeHoferCRWeakVectorTestIdentity ((ν).restrict (ball p δ)) q h φ e) :
    g=ᵐ[(ν).restrict (ball p γ)]h := by
  have hS := ball_subset_ball (x:=p) hγε
  have hT := ball_subset_ball (x:=p) hγδ
  apply native_hofer_CR_same_ball_L2_vector_C2_tests_detect_ae_eq p γ g h
    (hg.mono_measure (Measure.restrict_mono_set ν hS))
    (hh.mono_measure (Measure.restrict_mono_set ν hT))
  intro φ hφ hK
  have hv : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have h₁ := native_hofer_CR_weak_test_nested_restriction ν hS q g φ e hK (hG φ hv (hK.trans hS))
  have h₂ := native_hofer_CR_weak_test_nested_restriction ν hT q h φ e hK (hH φ hv (hK.trans hT))
  exact h₁.2.2.trans h₂.2.2.symm

theorem native_hofer_CR_keep_original_Hessian_and_align_linearized_system
    (p : P) (γ ε δ : ℝ) (hγε : γ≤ε) (hγδ : γ≤δ)
    (Q F : Fin 2→P→W) (A : P→O) (H H' : Fin 2→Fin 2→P→W)
    (hH : ∀ i j,MemLp (H i j) 2 ((ν).restrict (ball p ε)))
    (hH' : ∀ i j,MemLp (H' i j) 2 ((ν).restrict (ball p δ)))
    (hT : ∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity ((ν).restrict (ball p ε)) (Q i) (H i j) φ (nativeHoferCRWeakAxis j))
    (hT' : ∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p δ→
      NativeHoferCRWeakVectorTestIdentity ((ν).restrict (ball p δ)) (Q i) (H' i j) φ (nativeHoferCRWeakAxis j))
    (he : ∀ᵐ z ∂((ν).restrict (ball p δ)),H' 0 1 z=H' 1 0 z ∧
      (∀ j,H' 1 j z-A z (H' 0 j z)=F j z) ∧ (∀ i,H' i 1 z-A z (H' i 0 z)=F i z)) :
    ∀ᵐ z ∂((ν).restrict (ball p γ)),H 0 1 z=H 1 0 z ∧
      (∀ j,H 1 j z-A z (H 0 j z)=F j z) ∧ (∀ i,H i 1 z-A z (H i 0 z)=F i z) := by
  have hR (i j : Fin 2) : H i j=ᵐ[(ν).restrict (ball p γ)]H' i j :=
    native_hofer_CR_common_ball_weak_vector_representatives_ae p γ ε δ hγε hγδ
      (Q i) (H i j) (H' i j) (nativeHoferCRWeakAxis j) (hH i j) (hH' i j) (hT i j) (hT' i j)
  have hA : ∀ᵐ z ∂((ν).restrict (ball p γ)),∀ (i j : Fin 2),H i j z=H' i j z :=
    ae_all_iff.mpr (fun i=>ae_all_iff.mpr (hR i))
  have hE := ae_mono (Measure.restrict_mono_set ν (ball_subset_ball (x:=p) hγδ)) he
  filter_upwards [hA,hE] with z hz hez
  simpa only [hz] using hez

#print axioms native_hofer_CR_common_ball_weak_vector_representatives_ae
#print axioms native_hofer_CR_keep_original_Hessian_and_align_linearized_system
end CannasHarness.Smooth.Ch11HoferNativeBoundary
