import CannasHarness.Chapter11ActualS3RadialTwoSignedIdentity

/-! The genuine coordinate exterior of a smooth one-form is smooth
and closed. The two alternating operators are the exact operators
already used in the original stereographic coordinates; symmetry is
that of the actual second Fréchet derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open Ch11ActualS3RadialTwo
open scoped ContDiff

theorem actual_coordinate_exterior_one_is_smooth {A : X → Cov}
    (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (actualCoordinateExterior A) := by
  let L : (X →L[ℝ] AltOne) →L[ℝ] AltTwo :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ
  let f := covToActualOne ∘ A
  have hf : ContDiff ℝ ∞ f := covToActualOne.contDiff.comp hA
  have hL : ContDiff ℝ ∞ (fun D : X →L[ℝ] AltOne => L D) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] AltOne) (F := AltTwo) L
  exact hL.comp (hf.fderiv_right (by simp))

theorem actual_coordinate_exterior_one_is_closed {A : X → Cov}
    (hA : ContDiff ℝ ∞ A) (x : X) :
    actualCoordinateExteriorTwo (actualCoordinateExterior A) x = 0 := by
  let L : (X →L[ℝ] AltOne) →L[ℝ] AltTwo :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ
  let f := covToActualOne ∘ A
  have hf : ContDiff ℝ ∞ f := covToActualOne.contDiff.comp hA
  have hf₂ : ContDiffAt ℝ 2 f x := contDiffAt_infty.1 hf.contDiffAt 2
  have hS : IsSymmSndFDerivAt ℝ f x := hf₂.isSymmSndFDerivAt (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hL : HasFDerivAt (fun D : X →L[ℝ] AltOne => L D) L (fderiv ℝ f x) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := X →L[ℝ] AltOne) (F := AltTwo) L
  have hLD : HasFDerivAt (L ∘ fderiv ℝ f)
      (L.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := X) (F := X →L[ℝ] AltOne) (G := AltTwo)
      (f := fderiv ℝ f) (g := fun D : X →L[ℝ] AltOne => L D) x hL hD.hasFDerivAt
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (L ∘ fderiv ℝ f) x) = 0
  rw [hLD.fderiv]
  exact ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
    (fun u v => hS.eq u v)

#print axioms actual_coordinate_exterior_one_is_smooth
#print axioms actual_coordinate_exterior_one_is_closed
end CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
