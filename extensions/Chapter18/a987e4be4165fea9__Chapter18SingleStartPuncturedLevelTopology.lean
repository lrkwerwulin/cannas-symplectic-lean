import CannasHarness.Chapter18SingleStartPuncturedHamiltonian
import Mathlib.Analysis.Convex.PathConnected

/-! The literal common zero level is a connected (indeed path-connected)
punctured plane, not only a chosen crossing or disconnected domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18SingleStartPunctured

open Ch18JointRegular
local notation "Patch" => puncturedPhase

def undeletedConfigOpen : Opens Config :=
  ⟨{q | q ≠ deletedConfig},
    (isClosed_singleton : IsClosed ({deletedConfig} : Set Config)).isOpen_compl⟩

theorem actual_punctured_configuration_pathConnected :
    IsPathConnected (undeletedConfigOpen : Set Config) := by
  let L : Set Config := {x | x 0 < 1}
  let T : Set Config := {x | 1 < x 1}
  let R : Set Config := {x | 1 < x 0}
  let B : Set Config := {x | x 1 < 1}
  let e (i : Index) : Config →ₗ[ℝ] ℝ := LinearMap.proj i
  have l : IsPathConnected L := (convex_halfSpace_lt (e 0).isLinear (1:ℝ)).isPathConnected
    ⟨0,by change (0:ℝ)<1; norm_num⟩
  have t : IsPathConnected T := (convex_halfSpace_gt (e 1).isLinear (1:ℝ)).isPathConnected
    ⟨fun _ => 2,by change (1:ℝ)<2; norm_num⟩
  have r : IsPathConnected R := (convex_halfSpace_gt (e 0).isLinear (1:ℝ)).isPathConnected
    ⟨fun _ => 2,by change (1:ℝ)<2; norm_num⟩
  have b : IsPathConnected B := (convex_halfSpace_lt (e 1).isLinear (1:ℝ)).isPathConnected
    ⟨0,by change (0:ℝ)<1; norm_num⟩
  have hLT : (L ∩ T).Nonempty := by
    refine ⟨![0,2],?_,?_⟩ <;> norm_num [L,T]
  have hLR : ((L ∪ T) ∩ R).Nonempty := by
    refine ⟨(fun _ => 2),Or.inr ?_,?_⟩ <;> norm_num [T,R]
  have hLB : (((L ∪ T) ∪ R) ∩ B).Nonempty := by
    refine ⟨0,Or.inl (Or.inl ?_),?_⟩ <;> norm_num [L,B]
  have hu : IsPathConnected (((L ∪ T) ∪ R) ∪ B) := ((l.union t hLT).union r hLR).union b hLB
  have he : ((L ∪ T) ∪ R) ∪ B = (undeletedConfigOpen : Set Config) := by
    ext x
    change ((x 0 < 1 ∨ 1 < x 1) ∨ 1 < x 0) ∨ x 1 < 1 ↔ x ≠ deletedConfig
    constructor
    · intro hx heq
      subst x
      simp [deletedConfig] at hx
    · intro hx
      by_cases hL : x 0 < 1
      · exact Or.inl (Or.inl (Or.inl hL))
      by_cases hT : 1 < x 1
      · exact Or.inl (Or.inl (Or.inr hT))
      by_cases hR : 1 < x 0
      · exact Or.inl (Or.inr hR)
      by_cases hB : x 1 < 1
      · exact Or.inr hB
      apply False.elim
      apply hx
      funext i
      fin_cases i
      · exact le_antisymm (le_of_not_gt hR) (le_of_not_gt hL)
      · exact le_antisymm (le_of_not_gt hT) (le_of_not_gt hB)
  rwa [he] at hu

abbrev ActualZeroLevel := actualPuncturedHamiltonian.level (0:Config)

def actualLevelOrigin : ActualZeroLevel := ⟨initialPoint,rfl⟩

/-- True homeomorphism with the standard punctured configuration plane,
using exactly the zero of both original momentum functions. -/
def actualZeroLevelHomeomorph : undeletedConfigOpen ≃ₜ ActualZeroLevel where
  toFun := fun q => ⟨⟨(q.val,0),q.property⟩,rfl⟩
  invFun := fun p => ⟨p.val.val.1,p.val.property⟩
  left_inv := fun q => Subtype.ext rfl
  right_inv := by
    intro p
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl p.property.symm
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _ |>.subtype_mk _
  continuous_invFun := (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

theorem actual_zero_level_pathConnected : PathConnectedSpace ActualZeroLevel := by
  letI := isPathConnected_iff_pathConnectedSpace.mp actual_punctured_configuration_pathConnected
  exact actualZeroLevelHomeomorph.surjective.pathConnectedSpace actualZeroLevelHomeomorph.continuous

theorem actual_zero_level_whole_connectedComponent :
    connectedComponent actualLevelOrigin = (univ : Set ActualZeroLevel) := by
  letI := actual_zero_level_pathConnected
  exact PreconnectedSpace.connectedComponent_eq_univ actualLevelOrigin

#print axioms actual_punctured_configuration_pathConnected
#print axioms actualZeroLevelHomeomorph
#print axioms actual_zero_level_pathConnected
#print axioms actual_zero_level_whole_connectedComponent
end CannasHarness.Smooth.Ch18SingleStartPunctured
