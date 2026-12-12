import CannasHarness.Chapter28ActualCommonAmbientMarkedMoser

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function TopologicalSpace
open scoped Manifold ContDiff
namespace ActualMarkedAmbientSourceRAW
open CannasHarness.Chapter28ActualMarkedAmbientSource

def rawInterval : Opens ℝ := ⟨Ioo (-1) 1,isOpen_Ioo⟩
def rawZero : rawInterval := ⟨0,by constructor <;> norm_num⟩
def rawHalf : rawInterval := ⟨(1/2:ℝ),by constructor <;> norm_num⟩

local notation "IP" => (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ))
local notation "IX" => 𝓘(ℝ,ℝ×ℝ)

theorem raw_literal_product_inclusion_jet :
    (mfderiv IP IP (actualMarkedAmbientSourceInclusion (L:=ℝ) rawInterval) (2,rawHalf) :
      (ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (3,-4)=(3,-4) := by
  have h := actualMarkedAmbientSourceInclusion_jet (D:=ℝ) rawInterval ((2:ℝ),rawHalf)
  exact congrArg (fun T : (ℝ×ℝ)→L[ℝ](ℝ×ℝ)↦T (3,-4)) h

theorem raw_actual_ambient_product_image :
    actualMarkedAmbientInclusion (D:=ℝ) rawInterval ((0:ℝ),rawZero) ((2:ℝ),rawHalf)=(2,1/2) :=
  actualMarkedAmbientInclusion_value (D:=ℝ) rawInterval ((0:ℝ),rawZero) ((2:ℝ),rawHalf)

end ActualMarkedAmbientSourceRAW

#print axioms CannasHarness.Chapter28ActualMarkedAmbientSource.actualNativeOpenTopDiffeomorph
#print axioms CannasHarness.Chapter28ActualMarkedAmbientSource.actualMarkedAmbientInclusion
#print axioms CannasHarness.Chapter28ActualMarkedAmbientSource.actualMarkedAmbientInclusion_fullSource
#print axioms CannasHarness.Chapter28ActualMarkedAmbientSource.actualMarkedAmbientSourceInclusion
#print axioms CannasHarness.Chapter28ActualMarkedAmbientSource.actualMarkedAmbientInclusion_value
#print axioms CannasHarness.Chapter28ActualMarkedAmbientSource.actualMarkedAmbientSourceInclusion_smooth
#print axioms CannasHarness.Chapter28ActualMarkedAmbientSource.actualMarkedAmbientSourceInclusion_jet
#print axioms CannasHarness.Chapter28ActualMarkedAmbientSource.actualMarkedAmbientSource_transport_jet
#print axioms CannasHarness.Chapter28ActualMarkedAmbientSource.actualMarkedAmbientTube
#print axioms CannasHarness.Chapter28ActualMarkedAmbientSource.actualMarkedAmbientTube_value
#print axioms CannasHarness.Chapter28ActualMarkedAmbientSource.actualMarkedAmbientTube_source_of
#print axioms CannasHarness.Chapter28ActualMarkedAmbientSource.actualMarkedAmbientTube_jet
#print axioms CannasHarness.Chapter28ActualWholeMarkedRestrictedPairing.actualMarkedProductTube_jet
#print axioms CannasHarness.Chapter28ActualWholeMarkedRestrictedPairing.actualMarkedProductTube_form_eval
#print axioms CannasHarness.Chapter28ActualWholeMarkedRestrictedPairing.actualWholeMarkedRestrictedPairing
#print axioms CannasHarness.Chapter28ActualCommonAmbientMarkedMoser.exists_actualCommonAmbientMarkedMoser
#print axioms ActualMarkedAmbientSourceRAW.raw_literal_product_inclusion_jet
#print axioms ActualMarkedAmbientSourceRAW.raw_actual_ambient_product_image
