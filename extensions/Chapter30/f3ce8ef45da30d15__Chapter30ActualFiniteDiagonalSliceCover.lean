import CannasHarness.Chapter30ActualFiniteQuotientDHDensity

/-! An actual diagonal product presentation G × S → (G × S)/H.
The finite group can act nonfreely on S, but the right inverse
translation on the genuine group coordinate makes the diagonal
action free. We derive the covering for the inherited quotient
topology; no orbifold atlas or symplectic structure is claimed here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000
noncomputable section
open Function Set Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30FiniteCoverVolume

variable {G S : Type*} [Group G] (H : Subgroup G) [MulAction H S]

/-- Right inverse translation on the phase factor, left action on
the slice. This exact diagonal action does not require slice freeness. -/
@[reducible]
def actualDiagonalSliceAction : MulAction H (G×S) where
  smul h z := (z.1 * ((h⁻¹ : H) : G), h • z.2)
  one_smul z := by
    apply Prod.ext
    · change z.1 * (((1 : H)⁻¹ : H) : G)=z.1
      simp
    · exact one_smul H z.2
  mul_smul a b z := by
    apply Prod.ext
    · change z.1 * (((a*b)⁻¹ : H) : G) =
        (z.1 * ((b⁻¹ : H) : G)) * ((a⁻¹ : H) : G)
      simp [mul_assoc]
    · exact mul_smul a b z.2

def actualDiagonalSliceOrbitRel : Setoid (G×S) :=
  @MulAction.orbitRel H (G×S) _ (actualDiagonalSliceAction H)

abbrev ActualDiagonalSliceQuotient := Quotient (actualDiagonalSliceOrbitRel (S:=S) H)

def actualDiagonalSliceProjection (z : G×S) : ActualDiagonalSliceQuotient (S:=S) H :=
  Quotient.mk _ z

theorem actualDiagonalSliceAction_isCancelSMul :
    letI aD := actualDiagonalSliceAction (S:=S) H
    letI : SMul H (G×S) := aD.toSMul
    IsCancelSMul H (G×S) := by
  letI aD := actualDiagonalSliceAction (S:=S) H
  letI : SMul H (G×S) := aD.toSMul
  refine { left_cancel' := ?_, right_cancel' := ?_ }
  · intro a x y h
    change (x.1*((a⁻¹:H):G),a • x.2)=(y.1*((a⁻¹:H):G),a • y.2) at h
    exact Prod.ext (mul_right_cancel (congrArg Prod.fst h))
      ((smul_left_cancel_iff a).mp (congrArg Prod.snd h))
  · intro a b z h
    have hG := congrArg Prod.fst h
    change z.1*((a⁻¹:H):G)=z.1*((b⁻¹:H):G) at hG
    exact inv_injective (Subtype.ext (mul_left_cancel hG))

variable [TopologicalSpace G] [TopologicalSpace S] [IsTopologicalGroup G]
  [ContinuousConstSMul H S]

theorem actualDiagonalSliceAction_continuousConstSMul :
    letI aD := actualDiagonalSliceAction (S:=S) H
    letI : SMul H (G×S) := aD.toSMul
    ContinuousConstSMul H (G×S) := by
  letI aD := actualDiagonalSliceAction (S:=S) H
  letI : SMul H (G×S) := aD.toSMul
  refine ⟨fun a => ?_⟩
  change Continuous (fun z : G×S => (z.1 * ((a⁻¹:H):G),a • z.2))
  exact (continuous_fst.mul continuous_const).prodMk
    ((continuous_const_smul a).comp continuous_snd)

variable [Finite H] [LocallyCompactSpace G] [LocallyCompactSpace S] [T2Space G] [T2Space S]

/-- The literal quotient projection is a true quotient covering.
A fixed point of the action on S causes no exceptional degree of
this covering, because the action on the product is free. -/
theorem actual_diagonal_slice_projection_quotient_covering :
    letI := actualDiagonalSliceAction (S:=S) H
    IsQuotientCoveringMap (actualDiagonalSliceProjection (S:=S) H) H := by
  letI aD := actualDiagonalSliceAction (S:=S) H
  letI : SMul H (G×S) := aD.toSMul
  letI : IsCancelSMul H (G×S) := actualDiagonalSliceAction_isCancelSMul (S:=S) H
  letI : ContinuousConstSMul H (G×S) := actualDiagonalSliceAction_continuousConstSMul (S:=S) H
  change IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel H (G×S))) H
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

omit [Finite H] in
/-- The exact covering degree at an arbitrary quotient point
is the cardinality of the originally specified subgroup. -/
theorem actual_diagonal_slice_projection_degree [Fintype H] (y : ActualDiagonalSliceQuotient (S:=S) H) :
    Nonempty (((actualDiagonalSliceProjection (S:=S) H) ⁻¹' {y}) ≃ Fin (Fintype.card H)) := by
  letI aD := actualDiagonalSliceAction (S:=S) H
  letI : SMul H (G×S) := aD.toSMul
  have hc := actual_diagonal_slice_projection_quotient_covering (S:=S) H
  obtain ⟨z,hz⟩ := hc.surjective y
  exact ⟨(hc.fiberEquivGroup (⟨z,hz⟩ : actualDiagonalSliceProjection H ⁻¹' {y})).trans
    (Fintype.equivFin H)⟩

#print axioms actualDiagonalSliceAction
#print axioms actualDiagonalSliceAction_isCancelSMul
#print axioms actualDiagonalSliceAction_continuousConstSMul
#print axioms actual_diagonal_slice_projection_quotient_covering
#print axioms actual_diagonal_slice_projection_degree
end CannasHarness.Smooth.Ch30FiniteCoverVolume
