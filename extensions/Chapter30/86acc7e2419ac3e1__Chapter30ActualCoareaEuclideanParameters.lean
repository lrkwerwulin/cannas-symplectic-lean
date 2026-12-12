import CannasHarness.Chapter30ActualCoareaEuclideanFrame
import CannasHarness.Chapter30ActualSignedVolumeInFrame

/-! Actual simultaneous phase/slice parameters of the original
orbit projection. The frame is calibrated to the literal
Euclidean coordinates used by the original Liouville measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
noncomputable section
open Set Function Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30FiniteCoverVolume
open Ch30ActualCoverLiouville Ch30ActualTopWedge Ch30ActualFreePhaseReduction

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IQ" => 𝓘(ℝ,TD×KS)
local notation "IJ" => 𝓘(ℝ,D×(TD×KS))

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  (P : PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,D) D G ∞)
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)

variable {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)

variable {I J : Type*} [Fintype I] [DecidableEq I]
  (b : Basis I ℝ D) (d : Basis J ℝ (ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)))

include hμ hmul hFirst in
theorem actual_coarea_flat_param_signed_density [Fintype J] [DecidableEq J]
    (hω : ψ.IsSymplectic w) (k : Fin (2*n) ≃ ActualCoareaSlot I J)
    (x : ES) (hx : actualCoareaEuclideanFrame b d k x∈actualCoareaProductDomain P a) :
    let v := actualCoareaEuclideanFrame b d k x
    let T := actualCoareaChartPhaseJet P v.1 hx.1
    |actualSignedLiouvilleInCoordinates w (actualCoareaFlatParam W P a b d k) x| =
      |LinearMap.det (T.trans (actualCoareaLeftPhaseJet hmul (P v.1)).symm).toLinearEquiv.toLinearMap| *
      Real.sqrt (actualCoareaSliceBetaMatrix W μ hμ hmul a hFirst d v.2.1 ⟨v.2.2,hx.2⟩).det := by
  let E₀ := actualCoareaEuclideanFrame b d k
  let v := E₀ x
  let T := actualCoareaChartPhaseJet P v.1 hx.1
  let L := actualCoareaProductJet W a (P v.1) v.2 hx.2 T
  let Z := E₀.trans L
  let f := actualCoareaFlatParam W P a b d k
  have hZ : (mfderiv IS IS f x : ES→L[ℝ]ES)=Z.toContinuousLinearMap :=
    ((actual_coarea_product_param_jet W P a v hx).comp x
      E₀.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt).mfderiv
  let A := actualCoareaAmbientSkew W a (P v.1) v.2 hx.2 T b d w
  let B : Matrix (Fin (2*n)) (Fin (2*n)) ℝ := fun i j =>
    Form.eval₂ w.form (f x) (Z (actualLiouvilleOrderedBasis n i)) (Z (actualLiouvilleOrderedBasis n j))
  have hB : B=A.submatrix k k := by
    ext i j
    have he (i' : Fin (2*n)) : Z (actualLiouvilleOrderedBasis n i') =
        L (actualCoareaDomainBasis b d (k i')) :=
      congrArg L (actual_coarea_euclidean_frame_apply b d k i')
    change Form.eval₂ w.form (f x) (Z (actualLiouvilleOrderedBasis n i)) (Z (actualLiouvilleOrderedBasis n j))=_
    exact (congrArg₂ (fun u u' : ES => Form.eval₂ w.form (f x) u u') (he i) (he j)).trans rfl
  have hDen := actual_abs_liouville_coefficient_eq_native_jet_skew_det w f x Z hZ
  change |actualSignedLiouvilleInCoordinates w f x| = _ at hDen
  have hVal : |actualSignedLiouvilleInCoordinates w f x| = Real.sqrt A.det :=
    hDen.trans (by show Real.sqrt B.det=Real.sqrt A.det; rw [hB,Matrix.det_submatrix_equiv_self])
  exact hVal.trans
    (actual_coarea_original_phase_slice_liouville_factor W μ hμ hmul a hFirst b d hω (P v.1) v.2 hx.2 T)

#print axioms actual_coarea_flat_param_signed_density
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
