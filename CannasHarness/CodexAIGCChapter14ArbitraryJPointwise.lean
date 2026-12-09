import CannasHarness.CodexAIGCUnnumbered15MixedWirtinger

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped BigOperators
namespace CannasHarness.Smooth.Ch14SmoothTypes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The complex scalar action determined by the actual endomorphism J. -/
abbrev complexModuleOfSquareNeg (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v) : Module ℂ E where
  smul z v := z.re • v + z.im • J v
  one_smul v := by
    change (1 : ℂ).re • v + (1 : ℂ).im • J v = v
    simp
  mul_smul z w v := by
    change (z*w).re • v + (z*w).im • J v =
      z.re • (w.re • v + w.im • J v) + z.im • J (w.re • v + w.im • J v)
    simp only [Complex.mul_re, Complex.mul_im, smul_add, map_add, map_smul,
      hJ, smul_smul, add_smul, sub_smul, smul_neg]
    module
  smul_zero z := by
    change z.re • (0 : E) + z.im • J 0 = 0
    simp
  smul_add z v w := by
    change z.re • (v+w) + z.im • J (v+w) =
      (z.re • v + z.im • J v) + (z.re • w + z.im • J w)
    simp only [map_add, smul_add]
    abel
  add_smul z w v := by
    change (z+w).re • v + (z+w).im • J v =
      (z.re • v + z.im • J v) + (w.re • v + w.im • J v)
    simp only [Complex.add_re, Complex.add_im, add_smul]
    abel
  zero_smul v := by
    change (0 : ℂ).re • v + (0 : ℂ).im • J v = 0
    simp

theorem standard_coordinates_of_squareNeg [FiniteDimensional ℝ E]
    (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v) :
    ∃ (n : ℕ) (e : E ≃L[ℝ] Ch15Chart n),
      ∀ v : E, e (J v) = Ch15Wirtinger.mulI (e v) := by
  letI : Module ℂ E := complexModuleOfSquareNeg J hJ
  letI : IsScalarTower ℝ ℂ E :=
    ⟨fun r z v => by
      change (r • z).re • v + (r • z).im • J v = r • (z.re • v + z.im • J v)
      simp [smul_add, smul_smul]⟩
  letI : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  let n := Module.finrank ℂ E
  let b := Module.finBasis ℂ E
  let eC : E ≃ₗ[ℂ] Ch15Chart n :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  let e := (eC.restrictScalars ℝ).toContinuousLinearEquiv
  refine ⟨n,e,fun v => ?_⟩
  change eC (J v) = Ch15Wirtinger.mulI (eC v)
  have hI : Complex.I • v = J v := by
    change Complex.I.re • v + Complex.I.im • J v = J v
    simp
  rw [← hI, map_smul]
  rfl

open Ch15CoordinateExtDeriv Ch15WirtingerBasis

/-- Pointwise completeness of the bidegree splitting for every J² = −1,
obtained by transporting the verified standard mixed Wirtinger expansion. -/
theorem pointwise_bidegree_complete [FiniteDimensional ℝ E]
    (J : E →L[ℝ] E) (hJ : ∀ v, J (J v) = -v) {k : ℕ}
    (a : E [⋀^Fin k]→L[ℝ] ℂ) :
    ∃ b : Fin (k+1) → (E [⋀^Fin k]→L[ℝ] ℂ),
      (∀ i, PointwiseBidegree J i.val (k-i.val) (b i)) ∧ (∑ i, b i) = a := by
  obtain ⟨n, e, he⟩ := standard_coordinates_of_squareNeg J hJ
  let A := a.compContinuousLinearMap e.symm.toContinuousLinearMap
  let P : (Ch15Chart n [⋀^Fin k]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM e.toContinuousLinearMap
  refine ⟨fun i => P (mixedComponent A i), ?_, ?_⟩
  · intro i
    have h := mixedComponent_bidegree A i
    exact ⟨h.1, pullback_slotEigen e.toContinuousLinearMap J Ch15Wirtinger.mulI he
      (mixedComponent A i) _ h.2⟩
  · rw [← map_sum, ← mixedComponent_sum]
    ext v
    change a (fun j => e.symm (e (v j))) = a v
    simp

#print axioms pointwise_bidegree_complete
#print axioms standard_coordinates_of_squareNeg
end CannasHarness.Smooth.Ch14SmoothTypes
