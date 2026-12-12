import CannasHarness.Chapter30ActualSmoothSymplecticVolumeForm

/-! Original Def.1.7 and Def.30.1: the actual native normalized top
form and its actual intrinsic orientation are preserved by a
genuine original symplectomorphism. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
noncomputable section
open Set Function Filter Module Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualTopWedge

variable {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  [TopologicalSpace N] [ChartedSpace (RealCoordinates (2*n)) N]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ N]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "SlotsTop" => (Fin (2*n))

theorem actual_intrinsic_top_exterior_pullback_of_two_form
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (f : M→N) (hf : Form.pullback f v.form=w.form) (x : M) :
    (actualIntrinsicSymplecticTopExterior v (f x)).compLinearMap
      (mfderiv IE IE f x).toLinearMap=actualIntrinsicSymplecticTopExterior w x := by
  let L : ES→ₗ[ℝ]ES := (mfderiv IE IE f x).toLinearMap
  let a : ES [⋀^Fin 2]→ₗ[ℝ]ℝ := (v.form (f x)).toAlternatingMap
  let b : ES [⋀^Fin 2]→ₗ[ℝ]ℝ := (w.form x).toAlternatingMap
  have h : a.compLinearMap L=b := by
    have h0 := congrArg (fun A : Form ES M 2 => (A x).toAlternatingMap) hf
    exact h0
  change (actualNormalizedTopExterior (V:=ES) (actualPairedChartOrder n) a).compLinearMap L =
    actualNormalizedTopExterior (V:=ES) (actualPairedChartOrder n) b
  rw [←actual_normalized_top_exterior_pullback,h]

/-- Genuine functoriality of the SAME native normalized smooth top
form. No orientation or scalar volume equality is supplied. -/
theorem actual_native_normalized_symplectic_volume_pullback_of_two_form
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (f : M→N) (hf : Form.pullback f v.form=w.form) :
    Form.pullback f (actualOriginalSmoothSymplecticVolume v)=actualOriginalSmoothSymplecticVolume w := by
  funext x
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change ((actualOriginalSmoothSymplecticVolume v (f x)).toAlternatingMap).compLinearMap
      (mfderiv IE IE f x).toLinearMap=(actualOriginalSmoothSymplecticVolume w x).toAlternatingMap
  rw [actual_original_symplectic_volume_exact_intrinsic,actual_original_symplectic_volume_exact_intrinsic]
  exact actual_intrinsic_top_exterior_pullback_of_two_form w v f hf x

theorem actual_original_symplectomorphism_preserves_normalized_top_volume
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (φ : M ≃ₘ⟮IE,IE⟯ N) (hφ : IsSymplectomorphism w v φ) :
    Form.pullback φ (actualOriginalSmoothSymplecticVolume v)=actualOriginalSmoothSymplecticVolume w :=
  actual_native_normalized_symplectic_volume_pullback_of_two_form w v φ hφ

theorem actual_original_symplectomorphism_preserves_intrinsic_tangent_orientation
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (φ : M ≃ₘ⟮IE,IE⟯ N) (hφ : IsSymplectomorphism w v φ) (x : M) :
    Orientation.map SlotsTop (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
      (actualIntrinsicSymplecticOrientation w x)=actualIntrinsicSymplecticOrientation v (φ x) := by
  let L := (φ.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  let A := actualIntrinsicSymplecticTopExterior v (φ x)
  let B := actualIntrinsicSymplecticTopExterior w x
  have he : A.compLinearMap L.toLinearMap=B :=
    actual_intrinsic_top_exterior_pullback_of_two_form w v φ hφ x
  have hi : B.compLinearMap L.symm.toLinearMap = A := by
    rw [←he]
    ext z
    change A (L ∘ (L.symm ∘ z))=A z
    congr 1
    funext i
    exact L.apply_symm_apply (z i)
  change Orientation.map SlotsTop L (actualIntrinsicSymplecticOrientation w x)=
    actualIntrinsicSymplecticOrientation v (φ x)
  rw [actualIntrinsicSymplecticOrientation,actualIntrinsicSymplecticOrientation,Orientation.map_apply]
  congr 1

/-- The signed coordinate coefficient is an evaluation of the actual
smooth volume form after native pullback, even before taking an absolute value. -/
theorem actual_signed_liouville_coordinates_eq_native_top_eval
    (w : SymplecticForm ES M) (e : ES→M) (y : ES) :
    actualSignedLiouvilleInCoordinates w e y =
      Form.pullback e (actualOriginalSmoothSymplecticVolume w) y (actualLiouvilleOrderedBasis n) := by
  let L : ES→ₗ[ℝ]ES := (mfderiv IE IE e y).toLinearMap
  let a : ES [⋀^Fin 2]→ₗ[ℝ]ℝ := (w.form (e y)).toAlternatingMap
  have h : (Form.pullback e w.form y).toAlternatingMap=a.compLinearMap L := rfl
  change actualNormalizedTopExterior (V:=ES) (actualPairedChartOrder n)
      (Form.pullback e w.form y).toAlternatingMap (actualLiouvilleOrderedBasis n) =
    (actualOriginalSmoothSymplecticVolume w (e y)).toAlternatingMap (L ∘ actualLiouvilleOrderedBasis n)
  rw [h,actual_normalized_top_exterior_pullback,actual_original_symplectic_volume_exact_intrinsic]
  rfl

theorem actual_symplectomorphism_preserves_signed_parametrized_volume
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (φ : M ≃ₘ⟮IE,IE⟯ N) (hφ : IsSymplectomorphism w v φ)
    (e : ES→M) (y : ES) (he : ContMDiffAt IE IE ∞ e y) :
    actualSignedLiouvilleInCoordinates v (φ ∘ e) y=actualSignedLiouvilleInCoordinates w e y := by
  have d := mfderiv_comp y (φ.contMDiff.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
  have h : Form.pullback (E:=ES) (F:=ES) (φ ∘ e) (actualOriginalSmoothSymplecticVolume v) y =
      Form.pullback (E:=ES) (F:=ES) e
        (Form.pullback (E:=ES) (F:=ES) φ (actualOriginalSmoothSymplecticVolume v)) y := by
    ext z
    change actualOriginalSmoothSymplecticVolume v (φ (e y)) (mfderiv IE IE (φ ∘ e) y ∘ z) =
      actualOriginalSmoothSymplecticVolume v (φ (e y))
        (mfderiv IE IE φ (e y) ∘ (mfderiv IE IE e y ∘ z))
    rw [d]
    rfl
  rw [actual_signed_liouville_coordinates_eq_native_top_eval,
    actual_signed_liouville_coordinates_eq_native_top_eval,h,
    actual_original_symplectomorphism_preserves_normalized_top_volume w v φ hφ]

#print axioms actual_intrinsic_top_exterior_pullback_of_two_form
#print axioms actual_original_symplectomorphism_preserves_normalized_top_volume
#print axioms actual_original_symplectomorphism_preserves_intrinsic_tangent_orientation
#print axioms actual_signed_liouville_coordinates_eq_native_top_eval
#print axioms actual_symplectomorphism_preserves_signed_parametrized_volume
end CannasHarness.Smooth.Ch30ActualTopWedge
