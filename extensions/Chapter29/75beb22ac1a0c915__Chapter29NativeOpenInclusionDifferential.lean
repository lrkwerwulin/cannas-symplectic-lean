import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29NativeOpenInclusionDifferential

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

/-- Representative of the local inverse of an actual open-subset inclusion.
Its arbitrary value off the open subset is not used in the derivative. -/
def nativeOpenPointCorestriction (U : Opens M) (z : U) (x : M) : U := by
  classical
  exact if hx : x ∈ U then ⟨x,hx⟩ else z

theorem nativeOpenPointCorestriction_inside (U : Opens M) (z : U) {x : M} (hx : x ∈ U) :
    nativeOpenPointCorestriction U z x = ⟨x,hx⟩ := by
  classical
  simp [nativeOpenPointCorestriction,hx]

theorem nativeOpenPointCorestriction_coe (U : Opens M) (z x : U) :
    nativeOpenPointCorestriction U z x.val = x :=
  nativeOpenPointCorestriction_inside U z x.property

theorem nativeOpenPointCorestriction_contMDiffAt (U : Opens M) (z : U) :
    ContMDiffAt I I ∞ (nativeOpenPointCorestriction U z) z.val := by
  apply (contMDiffAt_subtype_iff (U := U) (f := nativeOpenPointCorestriction U z) (x := z)).mp
  have he : (fun x : U ↦ nativeOpenPointCorestriction U z x.val) = id :=
    funext (nativeOpenPointCorestriction_coe U z)
  rw [he]
  exact contMDiffAt_id

theorem nativeOpenInclusion_mfderiv_leftInverse (U : Opens M) (z : U) :
    LeftInverse (mfderiv I I (nativeOpenPointCorestriction U z) z.val)
      (mfderiv I I (Subtype.val : U → M) z) := by
  let j : U → M := Subtype.val
  let s : M → U := nativeOpenPointCorestriction U z
  have hs : MDifferentiableAt I I s z.val :=
    (nativeOpenPointCorestriction_contMDiffAt I U z).mdifferentiableAt (by simp)
  have hj : MDifferentiableAt I I j z :=
    (contMDiff_subtype_val (I := I) (n := ∞) z).mdifferentiableAt (by simp)
  have he : s ∘ j = id := funext (nativeOpenPointCorestriction_coe U z)
  have hc : mfderiv I I (s ∘ j) z = (mfderiv I I s z.val).comp (mfderiv I I j z) :=
    mfderiv_comp z hs hj
  have hd : mfderiv I I (s ∘ j) z = ContinuousLinearMap.id ℝ (TangentSpace I z) := by
    rw [he,mfderiv_id]
  intro v
  exact DFunLike.congr_fun (hc.symm.trans hd) v

theorem nativeOpenInclusion_mfderiv_rightInverse (U : Opens M) (z : U) :
    RightInverse (mfderiv I I (nativeOpenPointCorestriction U z) z.val)
      (mfderiv I I (Subtype.val : U → M) z) := by
  let j : U → M := Subtype.val
  let s : M → U := nativeOpenPointCorestriction U z
  have hs : MDifferentiableAt I I s z.val :=
    (nativeOpenPointCorestriction_contMDiffAt I U z).mdifferentiableAt (by simp)
  have hj : MDifferentiableAt I I j z :=
    (contMDiff_subtype_val (I := I) (n := ∞) z).mdifferentiableAt (by simp)
  have hc : s z.val = z := nativeOpenPointCorestriction_coe U z z
  have he : j ∘ s =ᶠ[𝓝 z.val] (id : M → M) := by
    filter_upwards [U.isOpen.mem_nhds z.property] with x hx
    exact congrArg Subtype.val (nativeOpenPointCorestriction_inside U z hx)
  let Dfun : U → (E →L[ℝ] E) := fun x ↦ mfderiv I I j x
  have hpt := congrArg (fun d : E →L[ℝ] E ↦ d.comp (mfderiv I I s z.val))
    (congrArg Dfun hc)
  have hcomp : mfderiv I I (j ∘ s) z.val = (mfderiv I I j z).comp (mfderiv I I s z.val) :=
    (mfderiv_comp_of_eq hj hs hc).trans hpt
  have hd : mfderiv I I (j ∘ s) z.val = ContinuousLinearMap.id ℝ E :=
    (he.mfderiv_eq (I := I) (I' := I)).trans mfderiv_id
  intro v
  exact DFunLike.congr_fun (hcomp.symm.trans hd) v

/-- The actual native derivative of the original open inclusion gives
an isomorphism, with inverse the derivative of its genuine local inverse. -/
def nativeOpenInclusion_mfderiv_equiv (U : Opens M) (z : U) :
    TangentSpace I z ≃L[ℝ] TangentSpace I z.val where
  toFun := mfderiv I I (Subtype.val : U → M) z
  invFun := mfderiv I I (nativeOpenPointCorestriction U z) z.val
  left_inv := nativeOpenInclusion_mfderiv_leftInverse I U z
  right_inv := nativeOpenInclusion_mfderiv_rightInverse I U z
  map_add' := (mfderiv I I (Subtype.val : U → M) z).map_add
  map_smul' := (mfderiv I I (Subtype.val : U → M) z).map_smul
  continuous_toFun := (mfderiv I I (Subtype.val : U → M) z).continuous
  continuous_invFun := (mfderiv I I (nativeOpenPointCorestriction U z) z.val).continuous

theorem nativeOpenInclusion_mfderiv_injective (U : Opens M) (z : U) :
    Injective (mfderiv I I (Subtype.val : U → M) z) :=
  (nativeOpenInclusion_mfderiv_leftInverse I U z).injective

theorem nativeOpenInclusion_mfderiv_surjective (U : Opens M) (z : U) :
    Surjective (mfderiv I I (Subtype.val : U → M) z) :=
  (nativeOpenInclusion_mfderiv_rightInverse I U z).surjective

#print axioms nativeOpenPointCorestriction_inside
#print axioms nativeOpenPointCorestriction_contMDiffAt
#print axioms nativeOpenInclusion_mfderiv_leftInverse
#print axioms nativeOpenInclusion_mfderiv_rightInverse
#print axioms nativeOpenInclusion_mfderiv_equiv
#print axioms nativeOpenInclusion_mfderiv_injective
#print axioms nativeOpenInclusion_mfderiv_surjective
end CannasHarness.Chapter29NativeOpenInclusionDifferential
