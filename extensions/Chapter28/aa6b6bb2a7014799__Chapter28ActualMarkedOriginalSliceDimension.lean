import CannasHarness.Chapter28ActualMarkedSymplecticFiber
import CannasHarness.Chapter28ActualStockIntegerBasisRealification
import CannasHarness.Chapter28ActualStockPeriodExponentialJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualMarkedOriginalSliceDimension
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockIntegerBasisRealification
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualMarkedSymplecticFiber
open CannasHarness.Chapter28ActualNormedSymplecticSlice

variable {I J E : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "D" => CircleProductModel J
variable (O : (CircleProductModel J)→L[ℝ]E) (hO : Injective O)
  (B : BilinForm ℝ E) (hB : B.Nondegenerate) (W T : Submodule ℝ E)
local notation "U" => O.toLinearMap.range
local notation "D'" => ((CircleProductModel J)→L[ℝ]ℝ)

/-- Literal native torus Lie model dimension follows from
the calibrated period exponential's genuine linear equivalence. -/
theorem actualStockPeriodTangent_finrank :
    finrank ℝ D=Fintype.card J := by
  let L : (J→ℝ)≃ₗ[ℝ]D := LinearEquiv.ofBijective
    (actualStockPeriodExponentialJet (K:=J)).toLinearMap actualStockPeriodExponentialJet_bijective
  rw [←L.finrank_eq]
  simp

include hO hB in
/-- For the SAME original marked Bochner transverse slice,
the real dimension balance is exact, including zero-dimensional
free or active blocks. It uses the actual cotangent dual
and the actual injective native orbit differential. -/
theorem actualMarkedOriginalSlice_dimension_balance
    (hU : U⊔W=B.orthogonal U) (hUW : Disjoint U W)
    (hT : IsCompl T (B.orthogonal U)) (hTW : Disjoint T W) :
    2*Fintype.card J+finrank ℝ W=finrank ℝ E := by
  let Y := T⊔W
  have hCY : IsCompl U Y := actualMarkedSymplecticSlice_isCompl B U W T hU hUW hT
  have hUE : finrank ℝ U+finrank ℝ Y=finrank ℝ E := Submodule.finrank_add_eq_of_isCompl hCY
  have hUY : finrank ℝ U=Fintype.card J :=
    (actualMarkedOrbitRangeEquiv O hO).finrank_eq.symm.trans actualStockPeriodTangent_finrank
  let L : T≃L[ℝ]D' := actualMarkedCotangentEquiv O hO B hB T hT
  let A : Module.Dual ℝ D ≃ₗ[ℝ] D' := LinearMap.toContinuousLinearMap
  have hTY : finrank ℝ T=Fintype.card J := by
    rw [L.toLinearEquiv.finrank_eq,←A.finrank_eq,Subspace.dual_finrank_eq,actualStockPeriodTangent_finrank]
  have hWY : finrank ℝ T+finrank ℝ W=finrank ℝ Y := by
    let C := actualTransverseSumEquiv W T hTW
    have h := C.toLinearEquiv.finrank_eq
    rwa [Module.finrank_prod] at h
  omega

include hO hB in
/-- Under the original toric half-dimension and the exact
integer split, the VERY SAME transverse W has real dimension
twice the number of active primitive circles. No abstract new
slice of the right dimension is chosen. -/
theorem actualMarkedOriginalSlice_dimension_of_split {n : ℕ} [DecidableEq (I⊕J)]
    (basis : Basis (I⊕J) ℤ (Fin n→ℤ))
    (hEq : 2*n=finrank ℝ E)
    (hU : U⊔W=B.orthogonal U) (hUW : Disjoint U W)
    (hT : IsCompl T (B.orthogonal U)) (hTW : Disjoint T W) :
    finrank ℝ W=2*Fintype.card I := by
  have hC : Fintype.card I+Fintype.card J=n := by
    have h := (actualStockBasisRealCoordinates basis).finrank_eq
    simpa [Module.finrank_pi,Fintype.card_sum] using h
  have hB := actualMarkedOriginalSlice_dimension_balance O hO B hB W T hU hUW hT hTW
  omega

end CannasHarness.Chapter28ActualMarkedOriginalSliceDimension
