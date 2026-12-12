import CannasHarness.Chapter11HoferNativeRealLpTwoTests
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms

/-! A genuine bounded functional on the actual linear image, not a
functional on formal test names. The norm bound kills the kernel;
the standard quotient/range equivalence then gives Hahn–Banach. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
noncomputable section
open Set Metric MeasureTheory Filter Function
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary

theorem native_hofer_CR_pairing_descends_to_normed_image
    {X E : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : X→ₗ[ℝ]E) (J : X→ₗ[ℝ]ℝ) {A : ℝ} (hA : 0≤A)
    (hBound : ∀ x,‖J x‖≤A*‖T x‖) :
    ∃ K : LinearMap.range T→L[ℝ]ℝ, ‖K‖≤A ∧ ∀ x,K (T.rangeRestrict x)=J x := by
  have hKer : LinearMap.ker T≤LinearMap.ker J := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have h := hBound x
    rw [hx,norm_zero,mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  let D := (LinearMap.ker T).liftQ J hKer
  let L := D.comp T.quotKerEquivRange.symm.toLinearMap
  have hVal (x : X) : L (T.rangeRestrict x)=J x := by
    change D (T.quotKerEquivRange.symm ⟨T x, _⟩)=J x
    rw [T.quotKerEquivRange_symm_apply_image]
    exact (LinearMap.ker T).liftQ_apply J x
  have hL (y : LinearMap.range T) : ‖L y‖≤A*‖y‖ := by
    obtain ⟨x,hx⟩ := y.property
    have hy : T.rangeRestrict x=y := Subtype.ext hx
    rw [←hy,hVal]
    exact hBound x
  let K := L.mkContinuous A hL
  exact ⟨K,L.mkContinuous_norm_le hA hL,hVal⟩

theorem native_hofer_CR_pairing_hahn_banach_from_test_image
    {X E : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : X→ₗ[ℝ]E) (J : X→ₗ[ℝ]ℝ) {A : ℝ} (hA : 0≤A)
    (hBound : ∀ x,‖J x‖≤A*‖T x‖) :
    ∃ (K : LinearMap.range T→L[ℝ]ℝ) (L : E→L[ℝ]ℝ),
      ‖K‖≤A ∧ ‖L‖=‖K‖ ∧ (∀ y : LinearMap.range T,L y=K y) ∧ ∀ x,L (T x)=J x := by
  obtain ⟨K,hK,hMap⟩ := native_hofer_CR_pairing_descends_to_normed_image T J hA hBound
  obtain ⟨L,hL,hNorm⟩ := exists_extension_norm_eq (LinearMap.range T) K
  refine ⟨K,L,hK,hNorm,hL,?_⟩
  intro x
  exact (hL (T.rangeRestrict x)).trans (hMap x)
#print axioms native_hofer_CR_pairing_descends_to_normed_image
#print axioms native_hofer_CR_pairing_hahn_banach_from_test_image
end CannasHarness.Smooth.Ch11HoferNativeBoundary
