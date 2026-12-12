import CannasHarness.Chapter28ActualBookPolarSymplecticPullback
import Mathlib.Geometry.Manifold.LocalDiffeomorph
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualCoordinateReindexWindows
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback

section Window
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def actualLinearImageOpen (L : E≃L[ℝ]F) (U : Opens E) : Opens F :=
  ⟨L.symm ⁻¹' U,U.isOpen.preimage L.symm.continuous⟩

def actualLinearOpenDiffeomorph (L : E≃L[ℝ]F) (U : Opens E) :
    Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) U (actualLinearImageOpen L U) ∞ := by
  let f : U→actualLinearImageOpen L U := fun x↦⟨L x.val,by
    change L.symm (L x.val)∈U
    simpa only [L.symm_apply_apply] using x.property⟩
  let g : actualLinearImageOpen L U→U := fun y↦⟨L.symm y.val,y.property⟩
  refine ⟨⟨f,g,fun x↦Subtype.ext (L.symm_apply_apply x.val),
    fun y↦Subtype.ext (L.apply_symm_apply y.val)⟩,?_,?_⟩
  · apply (ContMDiff.subtypeVal_comp_iff (actualLinearImageOpen L U) f).mp
    exact L.contDiff.contMDiff.comp contMDiff_subtype_val
  · apply (ContMDiff.subtypeVal_comp_iff U g).mp
    exact L.symm.contDiff.contMDiff.comp contMDiff_subtype_val

theorem actualLinearOpenDiffeomorph_value (L : E≃L[ℝ]F) (U : Opens E) (x : U) :
    (actualLinearOpenDiffeomorph L U x:F)=L x.val := rfl

theorem actualLinearOpenDiffeomorph_inverse_value (L : E≃L[ℝ]F) (U : Opens E)
    (x : actualLinearImageOpen L U) :
    ((actualLinearOpenDiffeomorph L U).symm x:E)=L.symm x.val := rfl
end Window

variable {K K' : Type} [Fintype K] [Fintype K']

/-- Actual real continuous linear reindexing of complex pivot
coordinates; no change of scale or complex polarization. -/
def actualComplexCoordinateReindex (e : K≃K') : (K→ℂ)≃L[ℝ](K'→ℂ) where
  toFun := fun x i↦x (e.symm i)
  invFun := fun x i↦x (e i)
  left_inv := fun x↦funext (fun i↦congrArg x (e.symm_apply_apply i))
  right_inv := fun x↦funext (fun i↦congrArg x (e.apply_symm_apply i))
  map_add' := fun _ _↦rfl
  map_smul' := fun _ _↦rfl
  continuous_toFun := continuous_pi (fun i↦continuous_apply (e.symm i))
  continuous_invFun := continuous_pi (fun i↦continuous_apply (e i))

omit [Fintype K] [Fintype K'] in
theorem actualComplexCoordinateReindex_value (e : K≃K') (x : K→ℂ) (i : K') :
    actualComplexCoordinateReindex e x i=x (e.symm i) := rfl

omit [Fintype K] [Fintype K'] in
theorem actualComplexCoordinateReindex_inverse_value (e : K≃K') (x : K'→ℂ) (i : K) :
    (actualComplexCoordinateReindex e).symm x i=x (e i) := rfl

/-- Exact standard ambient two-tensor equality for the ACTUAL linear
reindexing, before or after any angular normalization. -/
theorem actualComplexCoordinateReindex_tensor (e : K≃K') (u v : K→ℂ) :
    complexEuclideanSymplecticTensor (actualComplexCoordinateReindex e u)
      (actualComplexCoordinateReindex e v)=complexEuclideanSymplecticTensor u v := by
  simp only [complexEuclideanSymplecticTensor,actualComplexCoordinateReindex_value]
  exact e.symm.sum_comp (fun i↦complexCoordinateArea (u i) (v i))

end CannasHarness.Chapter28ActualCoordinateReindexWindows
