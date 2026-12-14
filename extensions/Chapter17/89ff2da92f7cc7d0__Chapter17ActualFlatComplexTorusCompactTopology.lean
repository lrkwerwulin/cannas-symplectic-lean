import CannasHarness.Chapter17ActualFlatComplexTorusQuotient

/-! The genuine quotient topology agrees with the product of actual
period-one circles. This supplies compactness, Hausdorffness and
second-countability on the same additive quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 690000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualFlatComplexTorus

variable {n : ℕ}
local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩

theorem flatTorusPeriodCoordinates_continuous (L : FlatTorusMark n) :
    Continuous (flatTorusPeriodCoordinates L) := by
  apply (flatTorusProjection_open_quotient L).isQuotientMap.continuous_iff.2
  exact (flatTorusCoordinateHom_open_quotient L).continuous

theorem flatTorusPeriodCoordinates_open (L : FlatTorusMark n) :
    IsOpenMap (flatTorusPeriodCoordinates L) := by
  intro U hU
  have hP := flatTorusProjection_open_quotient L
  have hPre : IsOpen (flatTorusProjection L ⁻¹' U) := hU.preimage hP.continuous
  have hIm : flatTorusCoordinateHom L '' (flatTorusProjection L ⁻¹' U) =
      flatTorusPeriodCoordinates L '' U := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨flatTorusProjection L z,hz,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,rfl⟩ := hP.surjective x
      exact ⟨z,hx,rfl⟩
  rw [←hIm]
  exact (flatTorusCoordinateHom_open_quotient L).isOpenMap _ hPre

def flatTorusPeriodHomeomorph (L : FlatTorusMark n) :
    ActualFlatComplexTorus L ≃ₜ FlatTorusPeriodProduct n :=
  (flatTorusPeriodCoordinates L).toEquiv.toHomeomorphOfContinuousOpen
    (flatTorusPeriodCoordinates_continuous L) (flatTorusPeriodCoordinates_open L)

theorem flatTorusPeriodHomeomorph_projection (L : FlatTorusMark n) (z : FlatTorusComplexPlane n) :
    flatTorusPeriodHomeomorph L (flatTorusProjection L z) = fun i =>
      ((L z i : ℝ) : AddCircle (1:ℝ)) :=
  rfl

theorem flatTorus_native_compactSpace (L : FlatTorusMark n) : CompactSpace (ActualFlatComplexTorus L) :=
  (flatTorusPeriodHomeomorph L).symm.compactSpace

theorem flatTorus_native_t2Space (L : FlatTorusMark n) : T2Space (ActualFlatComplexTorus L) :=
  (flatTorusPeriodHomeomorph L).isEmbedding.t2Space

theorem flatTorus_native_secondCountable (L : FlatTorusMark n) :
    SecondCountableTopology (ActualFlatComplexTorus L) :=
  (flatTorusProjection_open_quotient L).isQuotientMap.secondCountableTopology
    (flatTorusProjection_open_quotient L).isOpenMap

#print axioms flatTorusPeriodCoordinates_continuous
#print axioms flatTorusPeriodCoordinates_open
#print axioms flatTorusPeriodHomeomorph_projection
#print axioms flatTorus_native_compactSpace
#print axioms flatTorus_native_t2Space
#print axioms flatTorus_native_secondCountable

end CannasHarness.Ch17ActualFlatComplexTorus
