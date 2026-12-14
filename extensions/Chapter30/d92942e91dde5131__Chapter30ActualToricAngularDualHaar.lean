import CannasHarness.Chapter30ActualToricAngularJet
import CannasHarness.Chapter30ActualRegularChartSkewBlocks
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The original marked dual Haar of the finite-rank phase coarea
law, under the actual angular components, has the exact book
Jacobian (2π)^rank. No toric orbit or reduced volume is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function Topology Manifold MeasureTheory Module
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ToricAngular
open Ch30ActualPhaseCoarea Ch30ActualPhaseHaar
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "V" => (I→ℝ)
local notation "D" => CircleProductModel I
local notation "TD" => (D→L[ℝ]ℝ)
local notation "κ" => actualToricBookAngleScale
local notation "b" => (actualStockMarkedPhaseBasis (I:=I))
local notation "bᵈ" => (actualCoareaContinuousDualBasis b)

/-- The literal coordinate functions of the already accepted
phase-coarea continuous dual basis. -/
def actualToricPeriodDualCoordinates : TD≃L[ℝ]V :=
  bᵈ.equivFun.toContinuousLinearEquiv

theorem actual_toric_period_dual_coordinates_apply (q : TD) (i : I) :
    actualToricPeriodDualCoordinates q i=q (b i) := by
  change ((b).dualBasis.map LinearMap.toContinuousLinearMap).equivFun q i=q (b i)
  rw [Basis.map_equivFun]
  exact (b).dualBasis_equivFun q.toLinearMap i

theorem actual_toric_period_dual_basis_map :
    bᵈ.map (actualToricPeriodDualCoordinates (I:=I)).toLinearEquiv=Pi.basisFun ℝ I := by
  ext i j
  rw [Basis.map_apply]
  change actualToricPeriodDualCoordinates (bᵈ i) j=(Pi.basisFun ℝ I i) j
  rw [actual_toric_period_dual_coordinates_apply,actual_coarea_dual_basis_apply,
    Basis.repr_self_apply,Pi.basisFun_apply,Pi.single_apply]

/-- The book's angular coordinates evaluate on the actual
native angle velocities. -/
def actualToricAngularDualCoordinates : TD≃L[ℝ]V :=
  (actualToricPeriodDualCoordinates (I:=I)).trans
    (LinearEquiv.smulOfNeZero ℝ V κ⁻¹ (inv_ne_zero actual_toric_book_angle_scale_pos.ne')).toContinuousLinearEquiv

theorem actual_toric_angular_dual_coordinates_eq_smul (q : TD) :
    actualToricAngularDualCoordinates q=κ⁻¹ • actualToricPeriodDualCoordinates q :=
  rfl

theorem actual_toric_angular_dual_coordinates_apply (q : TD) (i : I) :
    actualToricAngularDualCoordinates q i=q (actualToricAngularDirection i) := by
  rw [actual_toric_angular_dual_coordinates_eq_smul,actual_toric_angular_direction_eq,
    map_smul,Pi.smul_apply,actual_toric_period_dual_coordinates_apply]

variable [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

abbrev actualToricMarkedDualHaar (I : Type) [Fintype I] [DecidableEq I]
    [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)] :
    Measure (CircleProductModel I→L[ℝ]ℝ) :=
  (actualCoareaContinuousDualBasis (actualStockMarkedPhaseBasis (I:=I))).addHaar

theorem actual_toric_period_dual_haar_to_volume :
    Measure.map (actualToricPeriodDualCoordinates (I:=I)) (actualToricMarkedDualHaar I) =
      (volume : Measure V) := by
  change Measure.map (actualToricPeriodDualCoordinates (I:=I)) bᵈ.addHaar = _
  rw [Basis.map_addHaar,actual_toric_period_dual_basis_map,Basis.addHaar_def,
    Basis.parallelepiped_basisFun,addHaarMeasure_eq_volume_pi]

/-- Genuine book-angle pushforward, on the entire original Lie
dual and its Borel measure. The exponent is the actual finite
rank and the statement includes rank zero. -/
theorem actual_toric_angular_dual_haar_to_volume :
    Measure.map (actualToricAngularDualCoordinates (I:=I)) (actualToricMarkedDualHaar I) =
      ENNReal.ofReal (κ ^ Fintype.card I) • (volume : Measure V) := by
  let r : ℝ := κ⁻¹
  have hfun : (actualToricAngularDualCoordinates (I:=I) : TD→V) =
      (r • · : V→V) ∘ (actualToricPeriodDualCoordinates (I:=I)) :=
    funext actual_toric_angular_dual_coordinates_eq_smul
  rw [hfun,←Measure.map_map (measurable_const_smul r)
    (actualToricPeriodDualCoordinates (I:=I)).continuous.measurable,
    actual_toric_period_dual_haar_to_volume,Measure.map_addHaar_smul _ (inv_ne_zero actual_toric_book_angle_scale_pos.ne')]
  have hd : finrank ℝ V=Fintype.card I := by simp
  rw [hd]
  simp only [inv_pow,inv_inv,abs_of_pos (pow_pos actual_toric_book_angle_scale_pos _)]

#print axioms actual_toric_period_dual_coordinates_apply
#print axioms actual_toric_period_dual_basis_map
#print axioms actual_toric_angular_dual_coordinates_eq_smul
#print axioms actual_toric_angular_dual_coordinates_apply
#print axioms actual_toric_period_dual_haar_to_volume
#print axioms actual_toric_angular_dual_haar_to_volume
end CannasHarness.Smooth.Ch30ToricAngular
