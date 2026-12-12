import CannasHarness.Chapter10ActualProtectedPfaffTransport

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Metric ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace CannasHarness.Smooth
open Ch10ActualProtectedLocalSuspension Ch10ActualProtectedLocalEndpoint Ch10ActualProtectedPfaffTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem ActualProtectedPfaffTransportRaw
  {X : E×ℝ→E} {W : Set (E×ℝ)} (P : ActualProtectedModelMotion X W)
  (Θ : E×ℝ→(E×ℝ) [⋀^Fin 1]→L[ℝ]ℝ) (hΘ : ContDiffOn ℝ ∞ Θ W)
  (a : ℝ→E→E [⋀^Fin 1]→L[ℝ]ℝ) (hHoriz : ∀ q∈W, ∀ v : E×ℝ,Θ q ![v]=a q.2 q.1 ![v.1])
  (hA : ∀ q∈W,Θ q ![(X q,1)]=0)
  (hD : ∀ q∈W, ∀ v : E×ℝ,extDeriv Θ q ![(X q,1),v]=0) :
  ∀ x∈ball (0:E) P.radius, ∀ v : E,
    a 1 (actualProtectedEndpointEval P x) ![fderiv ℝ (actualProtectedEndpointEval P) x v]=
      a 0 x ![v] :=
  actual_protected_native_pfaff_transport P Θ hΘ a hHoriz hA hD
#print axioms ActualProtectedPfaffTransportRaw
end CannasHarness.Smooth

