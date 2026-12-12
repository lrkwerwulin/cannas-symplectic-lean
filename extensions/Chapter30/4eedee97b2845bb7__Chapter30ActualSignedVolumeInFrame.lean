import CannasHarness.Chapter30ActualSignedLiouvilleTransition
import CannasHarness.Chapter30ActualNativeFiniteCoverHamiltonian

/-! The old normalized signed Liouville coefficient in the exact
differential frame of an actual full-dimensional map. This
intermediate uses the already verified normalized top exterior
calibration rather than changing the Liouville definition. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
noncomputable section
open Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualTopWedge Ch30FiniteCoverVolume

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)

theorem actual_abs_liouville_coefficient_eq_native_jet_skew_det
    (w : SymplecticForm ES M) (f : ES→M) (x : ES) (Z : ES≃L[ℝ]ES)
    (hZ : (mfderiv IS IS f x : ES→L[ℝ]ES)=Z.toContinuousLinearMap) :
    |actualSignedLiouvilleInCoordinates w f x| =
      Real.sqrt (show Matrix (Fin (2*n)) (Fin (2*n)) ℝ from fun i j =>
        Form.eval₂ w.form (f x) (Z (actualLiouvilleOrderedBasis n i)) (Z (actualLiouvilleOrderedBasis n j))).det := by
  let C : ES [⋀^Fin 2]→L[ℝ]ℝ := Form.pullback (E:=ES) (F:=ES) f w.form x
  let C₂ := actualAlternatingTwoBilin C.toAlternatingMap
  have hEval (u v : ES) : C₂ u v=Form.eval₂ w.form (f x) (Z u) (Z v) := by
    change Form.eval₂ (Form.pullback (E:=ES) (F:=ES) f w.form) x u v=_
    exact (actual_cover_native_form_pullback_eval₂ (E:=ES) (F:=ES) f w.form x u v).trans
      (congrArg₂ (fun u' v' : ES => Form.eval₂ w.form (f x) u' v')
        (DFunLike.congr_fun hZ u) (DFunLike.congr_fun hZ v))
  have hND (u : ES) (hu : ∀ v : ES,C₂ u v=0) : u=0 := by
    apply Z.injective
    rw [map_zero]
    apply w.isSymplectic.2.2 (f x) (Z u)
    intro v
    obtain ⟨s,rfl⟩ := Z.surjective v
    exact (hEval u s).symm.trans (hu s)
  let o := actualPairedChartOrder n
  let p : Fin n×Bool→ES := actualLiouvilleOrderedBasis n ∘ o
  let A : Matrix (Fin (2*n)) (Fin (2*n)) ℝ := fun i j =>
    Form.eval₂ w.form (f x) (Z (actualLiouvilleOrderedBasis n i)) (Z (actualLiouvilleOrderedBasis n j))
  let A₀ : Matrix (Fin n×Bool) (Fin n×Bool) ℝ := fun i j => C₂ (p i) (p j)
  have ha : A₀=A.submatrix o o := by
    ext i j
    exact hEval (p i) (p j)
  have hDim : Module.finrank ℝ ES=2*n := by rw [finrank_euclideanSpace_fin]
  have h := actual_nondegenerate_sqrt_skew_det_eq_abs_normalized_top_wedge n
    hDim C₂ (actual_alternating_two_bilin_isAlt C.toAlternatingMap) hND p
  change Real.sqrt A₀.det=|actualNormalizedPairedTopWedge C₂ p| at h
  rw [ha,Matrix.det_submatrix_equiv_self] at h
  exact h.symm

#print axioms actual_abs_liouville_coefficient_eq_native_jet_skew_det
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
