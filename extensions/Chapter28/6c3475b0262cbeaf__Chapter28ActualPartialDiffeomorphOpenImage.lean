import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function TopologicalSpace Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage

variable {D E H K X M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace M] [ChartedSpace K M]
  {I : ModelWithCorners ℝ D H} {J : ModelWithCorners ℝ E K}

variable (e : PartialDiffeomorph I J X M ∞) (U : Opens X)
  (hU : (U:Set X)⊆e.source)

/-- Literal open image of a smaller original open domain.
The underlying map is the chosen original partial chart. -/
def actualPartialDiffeomorphOpenImage : Opens M :=
  ⟨e '' (U:Set X),e.toOpenPartialHomeomorph.isOpen_image_of_subset_source U.isOpen hU⟩

local notation "V" => actualPartialDiffeomorphOpenImage e U hU

theorem actualPartialDiffeomorphOpenImage_le_target : (V:Set M)⊆e.target := by
  rintro _ ⟨x,hx,rfl⟩
  exact e.map_source (hU hx)

def actualPartialDiffeomorphOpenForward (x : U) : V :=
  ⟨e x.val,⟨x.val,x.property,rfl⟩⟩

def actualPartialDiffeomorphOpenInverse (y : V) : U :=
  ⟨e.symm y.val,by
    obtain ⟨x,hx,h⟩ := y.property
    change e.symm y.val∈(U:Set X)
    have hF : e x=y.val := h
    have hi : e.symm (e x)=x := e.left_inv (hU hx)
    have he : e.symm y.val=x := (congrArg (fun m : M↦e.symm m) hF).symm.trans hi
    rwa [he]⟩

/-- Actual diffeomorphism of original open submanifolds, not merely an
abstract homeomorphism, with the literal original forward/inverse maps. -/
def actualPartialDiffeomorphRestrictOpen : Diffeomorph I J U V ∞ := by
  let f := actualPartialDiffeomorphOpenForward e U hU
  let g := actualPartialDiffeomorphOpenInverse e U hU
  have hf : ContMDiff I J ∞ f := (ContMDiff.subtypeVal_comp_iff V f).1 (by
    have hb : ContMDiffOn I J ∞ (e:X→M) (U:Set X) := e.contMDiffOn.mono hU
    exact hb.comp_contMDiff contMDiff_subtype_val (fun x↦x.property))
  have hg : ContMDiff J I ∞ g := (ContMDiff.subtypeVal_comp_iff U g).1 (by
    have hb : ContMDiffOn J I ∞ (e.symm:M→X) (V:Set M) :=
      e.contMDiffOn_invFun.mono (actualPartialDiffeomorphOpenImage_le_target e U hU)
    exact hb.comp_contMDiff contMDiff_subtype_val (fun y↦y.property))
  exact
    { toFun := f
      invFun := g
      left_inv := fun x↦Subtype.ext (e.left_inv (hU x.property))
      right_inv := fun y↦Subtype.ext (e.right_inv (actualPartialDiffeomorphOpenImage_le_target e U hU y.property))
      contMDiff_toFun := hf
      contMDiff_invFun := hg }

theorem actualPartialDiffeomorphRestrictOpen_apply (x : U) :
    (actualPartialDiffeomorphRestrictOpen e U hU x).val=e x.val := rfl

theorem actualPartialDiffeomorphRestrictOpen_symm_apply (x : V) :
    ((actualPartialDiffeomorphRestrictOpen e U hU).symm x).val=e.symm x.val := rfl

end CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage
