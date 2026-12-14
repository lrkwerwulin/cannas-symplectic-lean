import CannasHarness.Chapter28IntegerPrimitiveDualNormals

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8000000
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter28ActualBookCovectorEdgeDuality
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals

variable {n : ℕ}
local notation "R" => (Fin n → ℝ)
local notation "D" => (R →L[ℝ] ℝ)
local notation "Z" => (Fin n → ℤ)

/-- Coordinate readings of the actual physical book covector. The
range coordinate model is not a new moment map or a chosen isomorphism. -/
def actualBookMomentCoordinates (n : ℕ) :
    ((Fin n → ℝ) →L[ℝ] ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearEquiv.piRing (𝕜 := ℝ) (E := ℝ) (Fin n)

theorem actualBookMomentCoordinates_eval (q : D) (k : Fin n) :
    actualBookMomentCoordinates n q k = q (Pi.basisFun ℝ (Fin n) k) := by
  rw [Pi.basisFun_apply]
  rfl

/-- On every actual integral period, the ordinary coordinate
dot product is precisely evaluation by the original book covector. -/
theorem actualBookMomentCoordinates_integer_read (q : D) (z : Z) :
    actualIntegerRealDot z (actualBookMomentCoordinates n q) = q (actualIntegerVectorCast z) := by
  calc
    actualIntegerRealDot z (actualBookMomentCoordinates n q) =
        q (∑ i : Fin n, (z i : ℝ) • Pi.basisFun ℝ (Fin n) i) := by
      rw [actualIntegerRealDot_value,map_sum]
      simp_rw [map_smul,actualBookMomentCoordinates_eval,smul_eq_mul]
    _ = q (actualIntegerVectorCast z) := by
      apply congrArg q
      simpa only [Pi.basisFun_repr,actualIntegerVectorCast] using
        (Pi.basisFun ℝ (Fin n)).sum_repr (actualIntegerVectorCast z)

/-- The actual unscaled integral edge direction in the original
covector space, obtained by the inverse of the same coordinate map. -/
def actualBookIntegralEdgeCovector (B : Basis (Fin n) ℤ Z) (j : Fin n) : D :=
  (actualBookMomentCoordinates n).symm (actualIntegerVectorCast (B j))

theorem actualBookIntegralEdge_outward_pairing (B : Basis (Fin n) ℤ Z) (j i : Fin n) :
    actualBookIntegralEdgeCovector B j (actualIntegerVectorCast (actualIntegerOutwardBasis B i)) =
        -(if j = i then (1 : ℝ) else 0) := by
  rw [←actualBookMomentCoordinates_integer_read,actualBookIntegralEdgeCovector,
    ContinuousLinearEquiv.apply_symm_apply,←actualIntegerEdgeRealBasis_value]
  exact actualIntegerOutwardBasis_real_pairing B i j

/-- The signed primitive outward readout on the literal book
covector is the negative actual inward-edge coordinate. This uses
the same integral periods and no independent real basis. -/
theorem actualBookMoment_outward_eq_negative_coord (B : Basis (Fin n) ℤ Z)
    (q : D) (i : Fin n) :
    q (actualIntegerVectorCast (actualIntegerOutwardBasis B i)) =
      -(actualIntegerEdgeRealBasis B).coord i (actualBookMomentCoordinates n q) := by
  rw [←actualBookMomentCoordinates_integer_read]
  let C := actualIntegerEdgeRealBasis B
  let x := actualBookMomentCoordinates n q
  have h : actualIntegerRealDot (actualIntegerOutwardBasis B i) =
      -(C.coord i).toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    apply C.ext
    intro j
    change actualIntegerRealDot (actualIntegerOutwardBasis B i) (C j) = -(C.coord i (C j))
    rw [actualIntegerOutwardBasis_real_pairing B i j,Basis.coord_apply,
      Basis.repr_self,Finsupp.single_apply]
  exact DFunLike.congr_fun h x

#print axioms actualBookMomentCoordinates_integer_read
#print axioms actualBookIntegralEdge_outward_pairing
#print axioms actualBookMoment_outward_eq_negative_coord
end CannasHarness.Chapter28ActualBookCovectorEdgeDuality
