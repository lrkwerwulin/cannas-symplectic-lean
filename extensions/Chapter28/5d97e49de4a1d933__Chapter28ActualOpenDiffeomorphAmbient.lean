import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 830000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace CannasHarness.Chapter28ActualOpenDiffeomorphAmbient
variable {E F H K X M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace M] [ChartedSpace K M]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

/-- The original smooth map on the actual open subtypes is the
partial diffeomorphism between their ambient manifolds. Values
chosen off its source/target are never used on the true window. -/
def actualOpenDiffeomorphAmbient (U : Opens X) (V : Opens M) (e : Diffeomorph I J U V ∞) (z : U) :
    PartialDiffeomorph I J X M ∞ := by
  classical
  let f : X→M := fun x↦if hx:x∈U then (e ⟨x,hx⟩).val else (e z).val
  let g : M→X := fun y↦if hy:y∈V then (e.symm ⟨y,hy⟩).val else z.val
  have hf : ContMDiff I J ∞ (f ∘ (Subtype.val : U→X)) := by
    apply (contMDiff_subtype_val.comp e.contMDiff).congr
    intro x
    exact dif_pos x.property
  have hg : ContMDiff J I ∞ (g ∘ (Subtype.val : V→M)) := by
    apply (contMDiff_subtype_val.comp e.symm.contMDiff).congr
    intro y
    exact dif_pos y.property
  refine
    { toFun := f
      invFun := g
      source := U
      target := V
      open_source := U.isOpen
      open_target := V.isOpen
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      contMDiffOn_toFun := ?_
      contMDiffOn_invFun := ?_ }
  · intro x hx
    change f x∈V
    rw [show f x=(e ⟨x,hx⟩).val from dif_pos hx]
    exact (e ⟨x,hx⟩).property
  · intro y hy
    change g y∈U
    rw [show g y=(e.symm ⟨y,hy⟩).val from dif_pos hy]
    exact (e.symm ⟨y,hy⟩).property
  · intro x hx
    rw [show f x=(e ⟨x,hx⟩).val from dif_pos hx]
    exact (dif_pos (e ⟨x,hx⟩).property).trans (congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩))
  · intro y hy
    rw [show g y=(e.symm ⟨y,hy⟩).val from dif_pos hy]
    exact (dif_pos (e.symm ⟨y,hy⟩).property).trans (congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩))
  · intro x hx
    exact ((contMDiffAt_subtype_iff (x:=(⟨x,hx⟩ : U)) (f:=f)).mp hf.contMDiffAt).contMDiffWithinAt
  · intro y hy
    exact ((contMDiffAt_subtype_iff (x:=(⟨y,hy⟩ : V)) (f:=g)).mp hg.contMDiffAt).contMDiffWithinAt

theorem actualOpenDiffeomorphAmbient_apply (U : Opens X) (V : Opens M)
    (e : Diffeomorph I J U V ∞) (z x : U) : actualOpenDiffeomorphAmbient U V e z x.val=(e x).val := by
  classical
  exact dif_pos x.property

theorem actualOpenDiffeomorphAmbient_symm_apply (U : Opens X) (V : Opens M)
    (e : Diffeomorph I J U V ∞) (z : U) (y : V) :
    (actualOpenDiffeomorphAmbient U V e z).symm y.val=(e.symm y).val := by
  classical
  exact dif_pos y.property

end CannasHarness.Chapter28ActualOpenDiffeomorphAmbient
