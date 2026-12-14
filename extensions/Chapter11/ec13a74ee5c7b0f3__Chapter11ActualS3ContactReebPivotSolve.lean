import CannasHarness.Chapter11ActualS3ContactReebPivotVolume
import CannasHarness.Chapter11ActualReebHorizontalTwoPlaneSolver

/-! Solve the two original Reeb equations in the actual model chart
using the earlier exact two-plane solver and the original nonzero
wedge. The transverse vector is the genuine normalized coordinate
pivot; the correction is in the actual covector kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Ch11OriginalVolumeContraction Ch11OriginalPositiveCoordinate
open scoped Manifold ContDiff

def actualContactReebPivotForcing (B : AltTwo) (T : X) : X →L[ℝ] ℝ where
  toLinearMap := -actualReebAlternatingSecondLinear B T
  cont := by
    change Continuous (fun v : X => -actualReebAlternatingSecondLinear B T v)
    simp_rw [actual_reeb_alternating_second_linear_true_slots]
    exact ((ContinuousAlternatingMap.coe_continuous B).comp
      (continuous_pi fun i => by
        fin_cases i
        · exact continuous_const
        · exact continuous_id)).neg

theorem actual_contact_reeb_pivot_forcing_is_signed_slot (B : AltTwo) (T v : X) :
    actualContactReebPivotForcing B T v = -B ![T,v] := by
  change -actualReebAlternatingSecondLinear B T v = _
  rw [actual_reeb_alternating_second_linear_true_slots]

def actualContactReebPivotFormula (l : Cov) (B : AltTwo) (j : Fin 3) : X :=
  let T := actualContactReebPivotTransverse l j
  let E := actualContactPivotVector l j
  let k := B ![E 0,E 1]
  T + ((-B ![T,E 1] / k) • E 0 - (-B ![T,E 0] / k) • E 1)

theorem actual_contact_reeb_restricted_model_slots
    (l : Cov) (B : AltTwo) (u v : l.toLinearMap.ker) :
    (B.compContinuousLinearMap l.toLinearMap.ker.subtypeL) ![u,v] =
      B ![(u : X),(v : X)] := by
  change B (fun i => ((![u,v] : Fin 2 → l.toLinearMap.ker) i : X)) = _
  apply congrArg (fun w : Fin 2 → X => B w)
  funext i
  fin_cases i <;> rfl

theorem actual_contact_reeb_pivot_formula_solves_full_model_equations
    (l : Cov) (B : AltTwo) (j : Fin 3) (hj : l (coordinateBasis3 j) ≠ 0)
    (hμ : actualWedgeOneTwo3 l B ≠ 0) :
    l (actualContactReebPivotFormula l B j) = 1 ∧
      ∀ v, B ![actualContactReebPivotFormula l B j,v] = 0 := by
  let K := l.toLinearMap.ker
  let T := actualContactReebPivotTransverse l j
  let E := actualContactPivotVector l j
  let b : Module.Basis (Fin 2) ℝ K := actualContactPivotBasis l j hj
  let BR : K [⋀^Fin 2]→L[ℝ] ℝ := B.compContinuousLinearMap K.subtypeL
  let F : K →L[ℝ] ℝ := (actualContactReebPivotForcing B T).comp K.subtypeL
  have hb (i : Fin 2) : (b i : X) = E i := actual_contact_pivot_basis_is_literal_vector l j hj i
  have hBR (u v : K) : BR ![u,v] = B ![(u : X),(v : X)] :=
    actual_contact_reeb_restricted_model_slots l B u v
  have hF (v : K) : F v = -B ![T,(v : X)] := actual_contact_reeb_pivot_forcing_is_signed_slot B T v
  have hArea : BR ![b 0,b 1] ≠ 0 := by
    rw [hBR,hb,hb]
    exact actual_contact_reeb_pivot_area_nonzero_of_model_wedge l B j hj hμ
  let Z := actualReebHorizontalBasisSolve b BR F
  have hZ : ∀ v : K, B ![(Z : X),(v : X)] = -B ![T,(v : X)] := by
    intro v
    have h := actual_reeb_horizontal_basis_solve_literal_equation b BR F hArea v
    change BR ![Z,v] = F v at h
    rwa [hBR,hF] at h
  let S := T + (Z : X)
  have hS : S = actualContactReebPivotFormula l B j := by
    change T + ((F (b 1) / BR ![b 0,b 1]) • (b 0 : X) -
      (F (b 0) / BR ![b 0,b 1]) • (b 1 : X)) =
      T + ((-B ![T,E 1] / B ![E 0,E 1]) • E 0 - (-B ![T,E 0] / B ![E 0,E 1]) • E 1)
    rw [hF,hF,hBR,hb,hb]
  have hU : l S = 1 := by
    change l (T + (Z : X)) = 1
    have hz : l (Z : X) = 0 := Z.2
    rw [map_add,actual_contact_reeb_pivot_transverse_unit l j hj,hz,add_zero]
  have hHorizontal (v : K) : B ![S,(v : X)] = 0 := by
    change B (Matrix.vecCons (T + (Z : X)) ![(v : X)]) = 0
    rw [ContinuousAlternatingMap.vecCons_add]
    change B ![T,(v : X)] + B ![(Z : X),(v : X)] = 0
    rw [hZ,add_neg_cancel]
  have hFull (v : X) : B ![S,v] = 0 := by
    have hK : v - l v • S ∈ K := by
      change l (v - l v • S) = 0
      rw [map_sub,map_smul,hU,smul_eq_mul,mul_one,sub_self]
    let L := actualReebAlternatingSecondLinear B S
    have hDiag : L S = 0 :=
      (actual_reeb_alternating_second_linear_true_slots B S S).trans
        (actual_reeb_alternating_diagonal_zero B S)
    have hV : L (v - l v • S) = 0 :=
      (actual_reeb_alternating_second_linear_true_slots B S _).trans (hHorizontal ⟨_,hK⟩)
    rw [map_sub,map_smul,hDiag,smul_zero,sub_zero] at hV
    exact (actual_reeb_alternating_second_linear_true_slots B S v).symm.trans hV
  rw [← hS]
  exact ⟨hU,hFull⟩

#print axioms actual_contact_reeb_pivot_forcing_is_signed_slot
#print axioms actual_contact_reeb_restricted_model_slots
#print axioms actual_contact_reeb_pivot_formula_solves_full_model_equations

end CannasHarness.Smooth.Ch11ActualS3NativeTangent
