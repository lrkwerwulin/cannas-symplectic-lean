import CannasHarness.Chapter30ActualCoareaProductParameters
import CannasHarness.Chapter30ActualSignedLiouvilleTransition

/-! Actual simultaneous phase/slice parameters of the original
orbit projection. The frame is calibrated to the literal
Euclidean coordinates used by the original Liouville measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
noncomputable section
open Set Function Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30FiniteCoverVolume
open Ch30ActualCoverLiouville Ch30ActualTopWedge Ch30ActualFreePhaseReduction

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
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

variable {I J : Type*} [Fintype I] [DecidableEq I]
  (b : Basis I ℝ D) (d : Basis J ℝ (ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)))

/-- Only an ordering of the two exact paired frames is chosen; no
unverified linear rescaling is imposed. -/
def actualCoareaEuclideanFrame (k : Fin (2*n) ≃ ActualCoareaSlot I J) :
    ES ≃L[ℝ] (D×(TD×KS)) :=
  ((actualLiouvilleOrderedBasis n).equiv (actualCoareaDomainBasis b d) k).toContinuousLinearEquiv

theorem actual_coarea_euclidean_frame_apply (k : Fin (2*n) ≃ ActualCoareaSlot I J) (i : Fin (2*n)) :
    actualCoareaEuclideanFrame b d k (actualLiouvilleOrderedBasis n i) =
      actualCoareaDomainBasis b d (k i) :=
  (actualLiouvilleOrderedBasis n).equiv_apply i (actualCoareaDomainBasis b d) k

include W b d in
theorem exists_actual_coarea_euclidean_frame_order [Fintype J]
    (v : D×(TD×KS)) (hv : v∈actualCoareaProductDomain P a) :
    Nonempty (Fin (2*n) ≃ ActualCoareaSlot I J) := by
  let L := actualCoareaProductJet W a (P v.1) v.2 hv.2 (actualCoareaChartPhaseJet P v.1 hv.1)
  let C := (actualCoareaDomainBasis b d).map L.toLinearEquiv
  have h := Module.finrank_eq_card_basis C
  rw [finrank_euclideanSpace_fin] at h
  exact ⟨Fintype.equivOfCardEq ((Fintype.card_fin (2*n)).trans h)⟩

def actualCoareaFlatParam (k : Fin (2*n) ≃ ActualCoareaSlot I J) : ES→M :=
  actualCoareaProductParam W P a ∘ actualCoareaEuclideanFrame b d k

theorem actual_coarea_flat_param_smoothAt (k : Fin (2*n) ≃ ActualCoareaSlot I J)
    (x : ES) (hx : actualCoareaEuclideanFrame b d k x∈actualCoareaProductDomain P a) :
    ContMDiffAt IS IS ∞ (actualCoareaFlatParam W P a b d k) x :=
  (actual_coarea_product_param_smoothAt W P a _ hx).comp x
    (actualCoareaEuclideanFrame b d k).toContinuousLinearMap.contMDiff.contMDiffAt

#print axioms exists_actual_coarea_euclidean_frame_order
#print axioms actual_coarea_euclidean_frame_apply
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
