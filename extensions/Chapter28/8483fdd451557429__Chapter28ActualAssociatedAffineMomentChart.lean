import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Topology
namespace CannasHarness.Chapter28ActualAssociatedAffineMomentChart

variable {G X Q M : Type}
  [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Q] [TopologicalSpace M]
  [Nonempty G]

variable (V : TopologicalSpace.Opens X) (hV : (V:Set X).Nonempty)

/-- Inclusion of the actual open fiber, with the original product
topology and no replacement of its points by auxiliary coordinates. -/
def actualAssociatedProductInclude (p:G×V) : G×X := (p.1,p.2.val)

omit [Nonempty G] in
theorem actualAssociatedProductInclude_isOpenEmbedding :
    IsOpenEmbedding (actualAssociatedProductInclude (G:=G) V) := by
  exact (Topology.IsOpenEmbedding.id : IsOpenEmbedding (id:G→G)).prodMap V.isOpen.isOpenEmbedding_subtypeVal

/-- The inclusion as a genuine partial chart onto its actual open
image, for use when undoing the original product of the open fiber. -/
def actualAssociatedProductInclusionChart : OpenPartialHomeomorph (G×V) (G×X) := by
  letI : Nonempty V := Set.nonempty_coe_sort.mpr hV
  exact (actualAssociatedProductInclude_isOpenEmbedding (G:=G) V).toOpenPartialHomeomorph
    (actualAssociatedProductInclude (G:=G) V)

theorem actualAssociatedProductInclusionChart_source :
    (actualAssociatedProductInclusionChart (G:=G) V hV).source=Set.univ := by
  letI : Nonempty V := Set.nonempty_coe_sort.mpr hV
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source _ _

theorem actualAssociatedProductInclusionChart_target :
    (actualAssociatedProductInclusionChart (G:=G) V hV).target=
      range (actualAssociatedProductInclude (G:=G) V) := by
  letI : Nonempty V := Set.nonempty_coe_sort.mpr hV
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _

theorem actualAssociatedProductInclusionChart_symm (p:G×V) :
    (actualAssociatedProductInclusionChart (G:=G) V hV).symm
      (actualAssociatedProductInclude (G:=G) V p)=p := by
  letI : Nonempty V := Set.nonempty_coe_sort.mpr hV
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _

variable (F : (G×V)≃ₜ Q) (C : OpenPartialHomeomorph Q M)

/-- The actual product affine chart before any free-momentum shear,
constructed from the same quotient comparison C and its exact
underlying product homeomorphism F. No second normal-form chart
or global inverse is supplied. -/
def actualAssociatedProductOrbitChart : OpenPartialHomeomorph (G×X) M :=
  (actualAssociatedProductInclusionChart (G:=G) V hV).symm.trans (F.transOpenPartialHomeomorph C)

theorem actualAssociatedProductOrbitChart_apply (p:G×V) :
    actualAssociatedProductOrbitChart V hV F C (actualAssociatedProductInclude (G:=G) V p)=C (F p) := by
  change C (F ((actualAssociatedProductInclusionChart (G:=G) V hV).symm
    (actualAssociatedProductInclude (G:=G) V p)))=_
  rw [actualAssociatedProductInclusionChart_symm]

theorem actualAssociatedProductOrbitChart_source_iff (z:G×X) :
    z∈(actualAssociatedProductOrbitChart V hV F C).source ↔
      ∃ hz:z.2∈V,F (z.1,⟨z.2,hz⟩)∈C.source := by
  change z∈((actualAssociatedProductInclusionChart (G:=G) V hV).symm.trans
    (F.transOpenPartialHomeomorph C)).source ↔ _
  rw [OpenPartialHomeomorph.trans_source]
  change z∈(actualAssociatedProductInclusionChart (G:=G) V hV).target∩
    {z | F ((actualAssociatedProductInclusionChart (G:=G) V hV).symm z)∈C.source} ↔ _
  rw [actualAssociatedProductInclusionChart_target]
  constructor
  · rintro ⟨⟨u,rfl⟩,hu⟩
    refine ⟨u.2.property,?_⟩
    change F ((actualAssociatedProductInclusionChart (G:=G) V hV).symm
      (actualAssociatedProductInclude (G:=G) V u))∈C.source at hu
    rwa [actualAssociatedProductInclusionChart_symm] at hu
  · rintro ⟨hz,hc⟩
    have he : actualAssociatedProductInclude (G:=G) V (z.1,⟨z.2,hz⟩)=z := rfl
    refine ⟨⟨_,he⟩,?_⟩
    change F ((actualAssociatedProductInclusionChart (G:=G) V hV).symm z)∈C.source
    rw [←he,actualAssociatedProductInclusionChart_symm]
    exact hc

/-- The exact target of the old original comparison is neither
shrunk nor enlarged by using the open product coordinates. -/
theorem actualAssociatedProductOrbitChart_target :
    (actualAssociatedProductOrbitChart V hV F C).target=C.target := by
  unfold actualAssociatedProductOrbitChart
  rw [OpenPartialHomeomorph.trans_target]
  change C.target∩(F.transOpenPartialHomeomorph C).symm ⁻¹'
    (actualAssociatedProductInclusionChart (G:=G) V hV).source=C.target
  rw [actualAssociatedProductInclusionChart_source,preimage_univ,inter_univ]

variable {Y W D : Type} [TopologicalSpace Y] [TopologicalSpace W] [Zero Y] [Zero W]
  [AddGroup D]

/-- The same native quotient comparison with its genuine open
product coordinates supplies the actual affine original moment
chart, its entire zero orbit and exact source/target conditions.
The existing checked representative formula is transported
without an extra global-fiber or local-normal-cone assumption. -/
theorem actualAssociatedAffineChart_of_representative
    (U : TopologicalSpace.Opens (Y×W)) (h0 : (0,0)∈U)
    (F : (G×U)≃ₜ Q) (C : OpenPartialHomeomorph Q M)
    (μ:M→D) (p:M) (orb:G→M) (lin:Y→D) (quad:W→D)
    (hAxis:∀g:G,F (g,⟨(0,0),h0⟩)∈C.source)
    (hCtr:∀g:G,C (F (g,⟨(0,0),h0⟩))=orb g)
    (hRep:∀ z:G×U,F z∈C.source→μ (C (F z))-μ p=lin z.2.val.1+quad z.2.val.2) :
    ∃ A:OpenPartialHomeomorph (G×(Y×W)) M,A.target=C.target ∧
      (∀g:G,(g,0,0)∈A.source ∧ A (g,0,0)=orb g) ∧
      (∀ z∈A.source,μ (A z)-μ p=lin z.2.1+quad z.2.2) := by
  let hU : (U:Set (Y×W)).Nonempty := ⟨(0,0),h0⟩
  let A := actualAssociatedProductOrbitChart U hU F C
  refine ⟨A,actualAssociatedProductOrbitChart_target U hU F C,?_,?_⟩
  · intro g
    constructor
    · exact (actualAssociatedProductOrbitChart_source_iff U hU F C _).mpr ⟨h0,hAxis g⟩
    · exact (actualAssociatedProductOrbitChart_apply U hU F C (g,⟨(0,0),h0⟩)).trans (hCtr g)
  · intro z hz
    obtain ⟨hZ,hf⟩ := (actualAssociatedProductOrbitChart_source_iff U hU F C z).mp hz
    have hA : A z=C (F (z.1,⟨z.2,hZ⟩)) := actualAssociatedProductOrbitChart_apply U hU F C (z.1,⟨z.2,hZ⟩)
    rw [hA]
    exact hRep (z.1,⟨z.2,hZ⟩) hf

end CannasHarness.Chapter28ActualAssociatedAffineMomentChart

