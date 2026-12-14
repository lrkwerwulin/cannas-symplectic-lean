import CannasHarness.Chapter24ActualSO3NativeShiftGaugeOrbitTopology

/-! Cannas da Silva §24.4 (printed p. 150, PDF p. 158:b002).
The literal total-space gauge equivalence of the nonzero shifted zero. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 90000

noncomputable section
open Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftGaugeProduct

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3NativeShiftFree Chapter24ActualSO3NativeShiftGaugeFrame
  Chapter24ActualSO3NativeShiftGaugeCoordinates Chapter24ActualSO3NativeShiftGaugeSection
  Chapter24ActualSO3NativeShiftGaugeOrbitFibers Chapter24ActualSO3NativeShiftGaugeOrbitTopology

variable {x : Position}

private theorem rotation_product_eval (g h : G) (u : Position) :
    rotationCLM (g*h) u = rotationCLM g (rotationCLM h u) := by
  rw [rotation_coordinates,rotation_coordinates,rotation_coordinates]
  change WithLp.toLp 2 ((g.val*h.val) *ᵥ u.ofLp) =
    WithLp.toLp 2 (g.val *ᵥ (h.val *ᵥ u.ofLp))
  rw [Matrix.mulVec_mulVec]

/-- The physical frame, as a true SO(3) element, transforms by left
multiplication under the original diagonal action. -/
theorem actualShiftGaugeFrame_equivariant (hx : x ≠ 0) (g : G) (z : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    actualShiftGaugeFrame hx (g • z) = g * actualShiftGaugeFrame hx z := by
  letI := actualShiftedZeroMulAction x
  have hVec (j : Fin 3) :
      (![actualShiftGaugeU (g • z),actualShiftGaugeV (g • z),actualShiftGaugeN (g • z)] :
        Fin 3 → Position) j =
      rotationCLM g ((![actualShiftGaugeU z,actualShiftGaugeV z,actualShiftGaugeN z] :
        Fin 3 → Position) j) := by
    fin_cases j
    · exact actualShiftGaugeU_equivariant g z
    · exact actualShiftGaugeV_equivariant g z
    · exact actualShiftGaugeN_equivariant g z
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  have h :
      rotationCLM (actualShiftGaugeFrame hx (g • z)) (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      rotationCLM (g*actualShiftGaugeFrame hx z) (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
    rw [rotation_product_eval,actualShiftGaugeFrame_apply_basis,actualShiftGaugeFrame_apply_basis]
    exact hVec j
  have hp := congrArg (fun u : Position => u.ofLp) h
  simpa only [rotation_coordinates,EuclideanSpace.basisFun_apply,PiLp.ofLp_single,WithLp.ofLp_toLp]
    using hp

theorem actualShiftGaugeCoordinates_invariant (hx : x ≠ 0) (g : G) (z : ActualShiftedZero x) :
    letI := actualShiftedZeroMulAction x
    actualShiftGaugeCoordinates hx (g • z) = actualShiftGaugeCoordinates hx z :=
  Prod.ext (Subtype.ext (actualShiftGaugeRadius_invariant g z))
    (actualShiftGaugeRadialCovector_invariant g z)

abbrev ActualShiftGaugeProduct := G × ActualShiftRadialPair

/-- Inverse uses the fixed frame actual representative and the actual
group element g·F₀⁻¹. The frame input g is absolute, not relative. -/
def actualShiftGaugeProductReconstruct (hx : x ≠ 0) (t : ActualShiftGaugeProduct) : ActualShiftedZero x :=
  letI := actualShiftedZeroMulAction x
  (t.1 * (actualShiftGaugeFixedFrame hx)⁻¹) • actualShiftGaugeSection hx t.2.1 t.2.2

def actualShiftGaugeProductCoordinates (hx : x ≠ 0) (z : ActualShiftedZero x) :
    ActualShiftGaugeProduct :=
  (actualShiftGaugeFrame hx z,actualShiftGaugeCoordinates hx z)

theorem actualShiftGaugeProduct_leftInverse (hx : x ≠ 0) :
    LeftInverse (actualShiftGaugeProductReconstruct hx) (actualShiftGaugeProductCoordinates hx) :=
  actualShiftGaugeSection_actualOrbit hx

theorem actualShiftGaugeProduct_rightInverse (hx : x ≠ 0) :
    RightInverse (actualShiftGaugeProductReconstruct hx) (actualShiftGaugeProductCoordinates hx) := by
  letI := actualShiftedZeroMulAction x
  intro t
  let k := t.1 * (actualShiftGaugeFixedFrame hx)⁻¹
  let s := actualShiftGaugeSection hx t.2.1 t.2.2
  change (actualShiftGaugeFrame hx (k • s),actualShiftGaugeCoordinates hx (k • s)) = t
  apply Prod.ext
  · rw [actualShiftGaugeFrame_equivariant,actualShiftGaugeSection_fixedFrame]
    change (t.1 * (actualShiftGaugeFixedFrame hx)⁻¹) * actualShiftGaugeFixedFrame hx = t.1
    rw [mul_assoc,inv_mul_cancel,mul_one]
  · rw [actualShiftGaugeCoordinates_invariant]
    exact actualShiftGaugeCoordinates_section hx t.2

/-- Literal setwise gauge decomposition of the original total zero carrier.
No transported global smooth structure is assigned. -/
def actualShiftGaugeProductEquiv (hx : x ≠ 0) : ActualShiftedZero x ≃ ActualShiftGaugeProduct where
  toFun := actualShiftGaugeProductCoordinates hx
  invFun := actualShiftGaugeProductReconstruct hx
  left_inv := actualShiftGaugeProduct_leftInverse hx
  right_inv := actualShiftGaugeProduct_rightInverse hx

#print axioms actualShiftGaugeFrame_equivariant
#print axioms actualShiftGaugeCoordinates_invariant
#print axioms actualShiftGaugeProduct_leftInverse
#print axioms actualShiftGaugeProduct_rightInverse
#print axioms actualShiftGaugeProductEquiv

end CannasHarness.Chapter24ActualSO3NativeShiftGaugeProduct
