import CannasHarness.Chapter21ActualLeftInvariantEvaluation
import CannasHarness.Chapter26ActualOrbitCartanProduct

/-! These are the original left-invariant fields in the actual group chart.
Their model derivatives are compared to the actual tangent bracket at one,
with no replaced base or assumed bracket identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Filter Function Set VectorField
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch26OrbitDescent

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

local notation "ID" => 𝓘(ℝ,D)

omit [LieGroup ID ∞ G] in
def ch26GroupCoordinateField (X : TangentSpace ID (1 : G)) : D → D :=
  mpullbackWithin ID ID (extChartAt ID (1 : G)).symm (mulInvariantVectorField X) (range ID)

omit [LieGroup ID ∞ G] [Group G] in
theorem ch26_extChartAt_target_open (g : G) : IsOpen (extChartAt ID g).target := by
  simpa [extChartAt_target] using (chartAt D g).open_target

theorem ch26_extChartAt_symm_smoothOn (g : G) :
    ContMDiffOn ID ID ∞ (extChartAt ID g).symm (extChartAt ID g).target := by
  intro x hx
  exact contMDiffWithinAt_extChartAt_symm_target (I := ID) (n := ∞) g hx

theorem ch26_group_coordinate_field_diff [CompleteSpace D] (X : TangentSpace ID (1 : G)) :
    DifferentiableAt ℝ (ch26GroupCoordinateField X) (extChartAt ID (1 : G) 1) := by
  have hs := (Ch21Left.left_extension_smooth ID X).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have h12 : (1 : ℕ∞ω) + 1 ≤ ∞ := by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top
  have ht := contMDiffWithinAt_mpullbackWithin_extChartAt_symm
    (I := ID) (m := 1) (n := ∞) (s := (univ : Set G))
    (hs.contMDiffAt.contMDiffWithinAt) (uniqueMDiffOn_univ (I := ID)) (mem_univ (1 : G)) h12
  have hb : ContMDiffWithinAt ID (ID).tangent 1
      (fun x : D => (⟨x, ch26GroupCoordinateField (D := D) X x⟩ : TangentBundle ID D) : D → TangentBundle ID D)
      (extChartAt ID (1 : G)).target (extChartAt ID (1 : G) 1) := by
    simpa only [preimage_univ,inter_univ,ch26GroupCoordinateField] using ht
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp (hb.contMDiffAt
    ((ch26_extChartAt_target_open (1 : G)).mem_nhds (mem_extChartAt_target (1 : G))))).differentiableAt (by simp)

theorem ch26_group_coordinate_field_at_one (X : TangentSpace ID (1 : G)) :
    ch26GroupCoordinateField X (extChartAt ID (1 : G) 1) = X := by
  unfold ch26GroupCoordinateField
  rw [mpullbackWithin_apply,mfderivWithin_extChartAt_symm_inverse_apply]
  rw [(extChartAt ID (1 : G)).left_inv (mem_extChartAt_source (1 : G))]
  exact Ch21Left.left_extension_at_one ID X

theorem ch26_group_coordinate_field_transport (X : TangentSpace ID (1 : G)) {x : D}
    (hx : x ∈ (extChartAt ID (1 : G)).target) :
    mfderiv ID ID (extChartAt ID (1 : G)).symm x (ch26GroupCoordinateField (D := D) X x) =
      mulInvariantVectorField X ((extChartAt ID (1 : G)).symm x) := by
  let C := extChartAt ID (1 : G)
  let L : D →L[ℝ] D := mfderivWithin ID ID C.symm (range ID) x
  have hI : L.IsInvertible := isInvertible_mfderivWithin_extChartAt_symm (I := ID) hx
  have hLeq : (show D →L[ℝ] D from mfderiv ID ID C.symm x) = L := by
    unfold L
    rw [ModelWithCorners.range_eq_univ ID, mfderivWithin_univ]
  change (show D →L[ℝ] D from mfderiv ID ID C.symm x) (L.inverse (mulInvariantVectorField X (C.symm x))) = _
  rw [hLeq]
  exact hI.self_apply_inverse _

/- The native tangent bracket at one is the actual coordinate
derivative bracket, in the exact slot order of the book. -/
theorem ch26_group_coordinate_bracket (X Y : GroupLieAlgebra ID G) :
    ch26ChartBracket (ch26GroupCoordinateField X) (ch26GroupCoordinateField Y)
      (extChartAt ID (1 : G) 1) = ⁅X,Y⁆ := by
  rw [GroupLieAlgebra.bracket_def,mlieBracket,mlieBracketWithin_apply,
    mfderiv_extChartAt_self,ContinuousLinearMap.inverse_id]
  let C := extChartAt ID (1 : G)
  change ch26ChartBracket _ _ (C 1) =
    lieBracketWithin ℝ (ch26GroupCoordinateField X) (ch26GroupCoordinateField Y)
      (C.symm ⁻¹' univ ∩ range ID) (C 1)
  rw [preimage_univ,univ_inter,ModelWithCorners.range_eq_univ ID,lieBracketWithin_univ]
  rfl

#print axioms ch26_group_coordinate_field_diff
#print axioms ch26_group_coordinate_field_at_one
#print axioms ch26_group_coordinate_field_transport
#print axioms ch26_group_coordinate_bracket
end CannasHarness.Smooth.Ch26OrbitDescent
