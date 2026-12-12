import CannasHarness.Chapter28ActualStockIntegerBasisRealification
import CannasHarness.Chapter27ActualLineSpaceTorusImage
import CannasHarness.Chapter27IntegerTorusNativeDifferential

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function LinearMap Module Matrix
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27ActualClosureTorus
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockIntegerBasisRealification
open CannasHarness.Chapter28StockProperPeriodSaturation
variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem markedPeriodization_surjective {K : Type} :
    Surjective (actualTorusPeriodization (I:=K)) := by
  intro q
  have h (k:K) : ∃ t, periodOneCircle t=q k := periodOneCircle_surjective_open.1 _
  choose t ht using h
  exact ⟨t,funext ht⟩

omit [DecidableEq I] in
/-- Actual integer torus matrix maps the literal book-normalized
periodization to the literal CAST real matrix, with the same indices. -/
theorem integerMatrixTorusHom_periodization {K : Type} [Fintype K]
    (A : Matrix K I ℤ) (x : I→ℝ) :
    integerTorusHom A (actualTorusPeriodization x)=
      actualTorusPeriodization (A.map (Int.castRingHom ℝ) *ᵥ x) := by
  calc
    integerTorusHom A (actualTorusPeriodization x) =
        actualTorusPeriodization (∑ i, x i • realIntegerLatticePoint (fun k : K => A k i)) :=
      actual_integer_torus_commutes_real_periodization (fun i k => A k i) x
    _ = actualTorusPeriodization (A.map (Int.castRingHom ℝ) *ᵥ x) := by
      congr 1
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realIntegerLatticePoint,
        Matrix.mulVec,dotProduct, Matrix.map_apply, Int.coe_castRingHom, mul_comm]

theorem actualStockBasisTorus_leftInverse (B : Basis I ℤ (Fin n→ℤ)) :
    LeftInverse (integerTorusHom (stockBasisIntegerInverse B))
      (integerTorusHom (stockBasisIntegerMatrix B)) := by
  intro z
  obtain ⟨x,rfl⟩ := markedPeriodization_surjective z
  rw [integerMatrixTorusHom_periodization,integerMatrixTorusHom_periodization,
    ←actualStockBasisRealCoordinates_apply,←actualStockBasisRealCoordinates_symm_apply,
    LinearEquiv.symm_apply_apply]

theorem actualStockBasisTorus_rightInverse (B : Basis I ℤ (Fin n→ℤ)) :
    RightInverse (integerTorusHom (stockBasisIntegerInverse B))
      (integerTorusHom (stockBasisIntegerMatrix B)) := by
  intro z
  obtain ⟨x,rfl⟩ := markedPeriodization_surjective z
  rw [integerMatrixTorusHom_periodization,integerMatrixTorusHom_periodization,
    ←actualStockBasisRealCoordinates_symm_apply,←actualStockBasisRealCoordinates_apply,
    LinearEquiv.apply_symm_apply]

/-- The actual ambient marked stock torus group isomorphism, not just
an isogeny: computation uses both original inverse integer matrices. -/
def actualStockBasisTorusIso (B : Basis I ℤ (Fin n→ℤ)) : (I→Circle)≃*(Fin n→Circle) where
  toFun := integerTorusHom (stockBasisIntegerMatrix B)
  invFun := integerTorusHom (stockBasisIntegerInverse B)
  left_inv := actualStockBasisTorus_leftInverse B
  right_inv := actualStockBasisTorus_rightInverse B
  map_mul' := map_mul _

theorem actualStockBasisTorusIso_smooth (B : Basis I ℤ (Fin n→ℤ)) :
    letI := standardCircleProductChartedSpace I
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,CircleProductModel (Fin n)) ∞
      (actualStockBasisTorusIso B) :=
  integerTorusHom_smooth (stockBasisIntegerMatrix B)

theorem actualStockBasisTorusIso_symm_smooth (B : Basis I ℤ (Fin n→ℤ)) :
    letI := standardCircleProductChartedSpace I
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff 𝓘(ℝ,CircleProductModel (Fin n)) 𝓘(ℝ,CircleProductModel I) ∞
      (actualStockBasisTorusIso B).symm :=
  integerTorusHom_smooth (stockBasisIntegerInverse B)

def actualStockBasisTorusHomeomorph (B : Basis I ℤ (Fin n→ℤ)) : (I→Circle)≃ₜ(Fin n→Circle) := by
  letI := standardCircleProductChartedSpace I
  letI := standardCircleProductChartedSpace (Fin n)
  exact { toEquiv := (actualStockBasisTorusIso B).toEquiv
          continuous_toFun := (actualStockBasisTorusIso_smooth B).continuous
          continuous_invFun := (actualStockBasisTorusIso_symm_smooth B).continuous }

theorem actualStockBasisTorusIso_derivative (B : Basis I ℤ (Fin n→ℤ)) :
    letI := standardCircleProductChartedSpace I
    letI := standardCircleProductChartedSpace (Fin n)
    (show CircleProductModel I →L[ℝ] CircleProductModel (Fin n) from
      mfderiv 𝓘(ℝ,CircleProductModel I) 𝓘(ℝ,CircleProductModel (Fin n)) (actualStockBasisTorusIso B) 1)
      = integerMatrixCLM (stockBasisIntegerMatrix B) :=
  actual_integer_torus_derivative (stockBasisIntegerMatrix B)

theorem actualStockBasisTorusIso_symm_derivative (B : Basis I ℤ (Fin n→ℤ)) :
    letI := standardCircleProductChartedSpace I
    letI := standardCircleProductChartedSpace (Fin n)
    (show CircleProductModel (Fin n) →L[ℝ] CircleProductModel I from
      mfderiv 𝓘(ℝ,CircleProductModel (Fin n)) 𝓘(ℝ,CircleProductModel I) (actualStockBasisTorusIso B).symm 1)
      = integerMatrixCLM (stockBasisIntegerInverse B) :=
  actual_integer_torus_derivative (stockBasisIntegerInverse B)

theorem actualStockBasisTorusIso_periodization (B : Basis I ℤ (Fin n→ℤ)) (x : I→ℝ) :
    actualStockBasisTorusIso B (actualTorusPeriodization x)=
      actualTorusPeriodization (actualStockBasisRealCoordinates B x) :=
  integerMatrixTorusHom_periodization (stockBasisIntegerMatrix B) x
end CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence
