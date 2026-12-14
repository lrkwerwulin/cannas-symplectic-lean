import CannasHarness.Chapter30ActualRankOneOriginalProperClock
import CannasHarness.Chapter30ActualRegularChartSkewBlocks
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The literal marked original dual additive Haar is Lebesgue
in the existing signed physical rank-one clock: the period-one
dual lattice basis maps to 1, and centering is a translation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Topology MeasureTheory Module
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30ActualTransverseTube
open Ch30ActualPhaseHaar Ch30ActualPhaseCoarea
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K]
local notation "D" => CircleProductModel K
local notation "TD" => (D→L[ℝ]ℝ)
local notation "B" => (actualStockMarkedPhaseBasis (I:=K))
def actualRankOnePhysicalDualLinear (K : Type) [Fintype K] [Unique K] :
    (CircleProductModel K→L[ℝ]ℝ) ≃L[ℝ] ℝ :=
  let ev := ContinuousLinearMap.apply ℝ ℝ ((actualStockMarkedPhaseBasis (I:=K)) default)
  (LinearEquiv.ofBijective ev.toLinearMap
    (actualRankOneOriginalPhysicalDual (K:=K)).bijective).toContinuousLinearEquiv

theorem actual_rank_one_physical_dual_linear_apply (q : TD) :
    actualRankOnePhysicalDualLinear K q = actualRankOneOriginalPhysicalDual q := rfl

section Haar
variable [DecidableEq K]

theorem actual_rank_one_marked_dual_real_basis :
    (actualCoareaContinuousDualBasis B).map (actualRankOnePhysicalDualLinear K).toLinearEquiv =
      Basis.singleton K ℝ := by
  ext i
  rw [Subsingleton.elim i default]
  change (actualCoareaContinuousDualBasis B) default (B default) = Basis.singleton K ℝ default
  rw [actual_coarea_dual_basis_apply, Basis.repr_self, Finsupp.single_eq_same, Basis.singleton_apply]

omit [DecidableEq K] in
theorem actual_rank_one_real_singleton_basis_haar :
    (Basis.singleton K ℝ).addHaar = (volume : Measure ℝ) := by
  apply (Basis.addHaar_eq_iff _ _).mpr
  have h : ((Basis.singleton K ℝ).parallelepiped : Set ℝ) = Icc 0 1 := by
    rw [Basis.coe_parallelepiped,parallelepiped_basis_eq]
    ext r
    simp
  rw [h,Real.volume_Icc]
  norm_num

variable [MeasurableSpace (CircleProductModel K→L[ℝ]ℝ)] [BorelSpace (CircleProductModel K→L[ℝ]ℝ)]

/-- Same original marked dual measure as in the native band law. -/
abbrev actualRankOneMarkedDualMeasure (K : Type) [Fintype K] [Unique K] [DecidableEq K]
    [MeasurableSpace (CircleProductModel K→L[ℝ]ℝ)] [BorelSpace (CircleProductModel K→L[ℝ]ℝ)] :
    Measure (CircleProductModel K→L[ℝ]ℝ) :=
  (actualCoareaContinuousDualBasis (actualStockMarkedPhaseBasis (I:=K))).addHaar

theorem actual_rank_one_physical_dual_haar_to_volume :
    Measure.map (actualRankOneOriginalPhysicalDual (K:=K)) (actualRankOneMarkedDualMeasure K) =
      (volume : Measure ℝ) := by
  change Measure.map (actualRankOnePhysicalDualLinear K) (actualRankOneMarkedDualMeasure K) = _
  rw [Basis.map_addHaar, actual_rank_one_marked_dual_real_basis, actual_rank_one_real_singleton_basis_haar]

theorem actual_rank_one_centered_dual_haar_to_volume (c : TD) :
    Measure.map (actualRankOneOriginalCenteredDual c) (actualRankOneMarkedDualMeasure K) =
      (volume : Measure ℝ) := by
  let a := c (B default)
  let f := actualRankOneOriginalPhysicalDual (K:=K)
  let g : ℝ→ℝ := fun r=>r-a
  have hg : Measurable g := (continuous_id.sub continuous_const).measurable
  change Measure.map (g∘f) (actualRankOneMarkedDualMeasure K) = _
  rw [←Measure.map_map hg f.continuous.measurable,actual_rank_one_physical_dual_haar_to_volume]
  simpa [g,sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℝ) (-a)

theorem actual_rank_one_centered_dual_measure_preserving (c : TD) :
    MeasurePreserving (actualRankOneOriginalCenteredDual c) (actualRankOneMarkedDualMeasure K)
      (volume : Measure ℝ) :=
  ⟨(actualRankOneOriginalCenteredDual c).continuous.measurable,
    actual_rank_one_centered_dual_haar_to_volume c⟩
end Haar

#print axioms actual_rank_one_physical_dual_linear_apply
#print axioms actual_rank_one_marked_dual_real_basis
#print axioms actual_rank_one_real_singleton_basis_haar
#print axioms actual_rank_one_physical_dual_haar_to_volume
#print axioms actual_rank_one_centered_dual_haar_to_volume
#print axioms actual_rank_one_centered_dual_measure_preserving
end CannasHarness.Smooth.Ch30ActualTransverseTube
