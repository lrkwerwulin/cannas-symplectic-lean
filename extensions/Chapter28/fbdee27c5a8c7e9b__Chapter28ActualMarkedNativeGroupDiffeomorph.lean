import CannasHarness.Chapter28ActualMarkedFlatRadialHomotopy
import Mathlib.Geometry.Manifold.LocalDiffeomorph
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedNativeGroupDiffeomorph
open CannasHarness.Chapter28ActualMarkedFlatRadialHomotopy

variable {D Y L : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Group L] [TopologicalSpace L] [ChartedSpace D L] [LieGroup 𝓘(ℝ,D) ∞ L]
variable (A : Opens Y)
local notation "M" => (L×A)
local notation "IE" => 𝓘(ℝ,D×Y)
local instance actionProductChart : ChartedSpace (D×Y) M := prodChartedSpace D L Y A

/-- The literal native marked action is a global smooth
diffeomorphism of this invariant open subtype, not just a
continuous orbit action or an abstract supplied equivalence. -/
def actualMarkedOpenLinearDiffeomorph (z : A) (l : L) (T : Y≃L[ℝ]Y)
    (hT : MapsTo T A A) (hTi : MapsTo T.symm A A) : M ≃ₘ⟮IE,IE⟯ M where
  toEquiv :=
    { toFun := actualMarkedOpenLinearAction A l T.toContinuousLinearMap hT
      invFun := actualMarkedOpenLinearAction A l⁻¹ T.symm.toContinuousLinearMap hTi
      left_inv := by
        intro p
        apply Prod.ext
        · change l⁻¹*(l*p.1)=p.1
          rw [←mul_assoc,inv_mul_cancel,one_mul]
        · exact Subtype.ext (T.symm_apply_apply p.2.val)
      right_inv := by
        intro p
        apply Prod.ext
        · change l*(l⁻¹*p.1)=p.1
          rw [←mul_assoc,mul_inv_cancel,one_mul]
        · exact Subtype.ext (T.apply_symm_apply p.2.val) }
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod]
    exact actualMarkedOpenLinearAction_contMDiff A z l T.toContinuousLinearMap hT
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod]
    exact actualMarkedOpenLinearAction_contMDiff A z l⁻¹ T.symm.toContinuousLinearMap hTi

theorem actualMarkedOpenLinearDiffeomorph_apply (z : A) (l : L) (T : Y≃L[ℝ]Y)
    (hT : MapsTo T A A) (hTi : MapsTo T.symm A A) (q : M) :
    actualMarkedOpenLinearDiffeomorph (D:=D) A z l T hT hTi q=(l*q.1,⟨T q.2.val,hT q.2.property⟩) := rfl

theorem actualMarkedOpenLinearDiffeomorph_native_jet_surjective (z : A) (l : L) (T : Y≃L[ℝ]Y)
    (hT : MapsTo T A A) (hTi : MapsTo T.symm A A) (q : M) :
    Function.Surjective (show (D×Y)→L[ℝ](D×Y) from
      mfderiv IE IE (actualMarkedOpenLinearDiffeomorph (D:=D) A z l T hT hTi) q) :=
  ((actualMarkedOpenLinearDiffeomorph (D:=D) A z l T hT hTi).mfderivToContinuousLinearEquiv (by simp) q).surjective

end CannasHarness.Chapter28ActualMarkedNativeGroupDiffeomorph
