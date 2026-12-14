import CannasHarness.Chapter24WeightedNegativeLevelSlice
import Mathlib.Data.Fin.VecNotation

/-! Literal negative real level ξ=-3, weights (3,5,7), first coordinate positive.
The direct chart is over the transverse ellipsoid 5|v₁|²+7|v₂|²<6. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped BigOperators

namespace CannasHarness.Chapter24WeightedNegativeLevelSlice.Raw
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24EffectiveWeightedProjectivization

abbrev Weight : Fin 3 → ℕ := ![3,5,7]
abbrev vOne : {j : Fin 3 // j ≠ 0} := ⟨1,by decide⟩
abbrev vTwo : {j : Fin 3 // j ≠ 0} := ⟨2,by decide⟩

theorem literal_energy (v : Remaining (0 : Fin 3)) :
    transverseEnergy Weight 0 v = 5*‖v vOne‖^2 + 7*‖v vTwo‖^2 := by
  have he := sum_with_pivot Weight 0 (putPivot 0 0 v)
  have hv : forgetPivot 0 (putPivot 0 0 v) = v := by
    funext j
    exact putPivot_other 0 j.val j.property _ v
  rw [hv,Fin.sum_univ_three] at he
  rw [putPivot_here,putPivot_other 0 1 (by decide),putPivot_other 0 2 (by decide)] at he
  norm_num [Weight] at he
  exact he.symm

theorem literal_open_ellipsoid (v : Remaining (0 : Fin 3)) :
    v ∈ openEllipsoid Weight 0 (-3) ↔ 5*‖v vOne‖^2 + 7*‖v vTwo‖^2 < 6 := by
  change transverseEnergy Weight 0 v < -2*(-3) ↔ _
  rw [literal_energy]
  norm_num

theorem literal_positive_pivot (v : openEllipsoid Weight 0 (-3)) :
    (fillPivot Weight 0 (-3) (by decide) v).val.val 0 =
      ((Real.sqrt ((6 - (5*‖v.val vOne‖^2 + 7*‖v.val vTwo‖^2))/3) : ℝ) : ℂ) := by
  rw [fillPivot_coordinates,putPivot_here,pivotRadius,literal_energy]
  norm_num [Weight]

theorem literal_residual_real_angles (g : RadianGroup) :
    g ∈ RealResidual Weight 0 ↔ ∃ m < (3 : ℕ),
      (((m : ℝ)/3*(2*Real.pi) : ℝ) : Radian) = Multiplicative.toAdd g :=
  mem_realResidual_iff_angles Weight 0 (by decide) g

theorem literal_original_residual_transverse_coordinates (g : RealResidual Weight 0)
    (v : openEllipsoid Weight 0 (-3)) :
    weightedSMul Weight g.val (fillPivot Weight 0 (-3) (by decide) v).val.val 1 =
      circlePhase ((5 : ℕ) • Multiplicative.toAdd g.val)*v.val vOne ∧
    weightedSMul Weight g.val (fillPivot Weight 0 (-3) (by decide) v).val.val 2 =
      circlePhase ((7 : ℕ) • Multiplicative.toAdd g.val)*v.val vTwo := by
  constructor
  · rw [pivotSlice_equivariant,fillPivot_coordinates,putPivot_other 0 1 (by decide)]
    rfl
  · rw [pivotSlice_equivariant,fillPivot_coordinates,putPivot_other 0 2 (by decide)]
    rfl

#print axioms literal_energy
#print axioms literal_open_ellipsoid
#print axioms literal_positive_pivot
#print axioms literal_residual_real_angles
#print axioms literal_original_residual_transverse_coordinates
end CannasHarness.Chapter24WeightedNegativeLevelSlice.Raw
