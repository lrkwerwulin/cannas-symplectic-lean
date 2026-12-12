import CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage
import CannasHarness.Chapter28ActualInvariantConvexTubeCore

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function TopologicalSpace Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube
open CannasHarness.Chapter28ActualPartialDiffeomorphOpenImage
open CannasHarness.Chapter28ActualInvariantConvexTubeCore

variable {D Y L : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace L] [ChartedSpace D L]
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iʸ" => 𝓘(ℝ,Y)
local notation "Iᴾ" => Iᴸ.prod Iʸ

/-- The actual whole compact marked angular factor times the original
transverse open set, as a native open subset of the complete product. -/
def actualMarkedProductCarrier (A : Opens Y) : Opens (L×Y) :=
  ⟨(univ:Set L)×ˢ(A:Set Y),isOpen_univ.prod A.isOpen⟩

/-- Exact same product model, both as L×A and as the original open
subset of L×Y. The map and inverse preserve each actual component. -/
def actualMarkedProductCarrierDiffeomorph (A : Opens Y) :
    Diffeomorph Iᴾ Iᴾ (L×A) (actualMarkedProductCarrier (L:=L) A) ∞ := by
  let U := actualMarkedProductCarrier (L:=L) A
  let f : L×A→U := fun x↦⟨(x.1,x.2.val),mem_univ _,x.2.property⟩
  let g : U→L×A := fun z↦(z.val.1,⟨z.val.2,z.property.2⟩)
  have hf : ContMDiff Iᴾ Iᴾ ∞ f := (ContMDiff.subtypeVal_comp_iff U f).1
    (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))
  have hg₂ : ContMDiff Iᴾ Iʸ ∞ (fun z : U↦(g z).2) :=
    (ContMDiff.subtypeVal_comp_iff A (fun z : U↦(g z).2)).1
      (contMDiff_snd.comp contMDiff_subtype_val)
  have hg : ContMDiff Iᴾ Iᴾ ∞ g :=
    (contMDiff_fst.comp contMDiff_subtype_val).prodMk hg₂
  exact
    { toFun := f
      invFun := g
      left_inv := fun _↦rfl
      right_inv := fun _↦rfl
      contMDiff_toFun := hf
      contMDiff_invFun := hg }

theorem actualMarkedProductCarrierDiffeomorph_apply (A : Opens Y) (x : L×A) :
    (actualMarkedProductCarrierDiffeomorph (D:=D) A x).val=(x.1,x.2.val) := rfl

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iᴹ" => 𝓘(ℝ,E)

/-- Restriction of the actual tube chart to a whole marked product.
The target is its literal open image, not an independently given chart. -/
def actualMarkedProductTubeDiffeomorph
    (e : PartialDiffeomorph Iᴾ Iᴹ (L×Y) M ∞) (A : Opens Y)
    (hA : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e.source) :
    Diffeomorph Iᴾ Iᴹ (L×A) (actualPartialDiffeomorphOpenImage e _ hA) ∞ :=
  (actualMarkedProductCarrierDiffeomorph A).trans (actualPartialDiffeomorphRestrictOpen e _ hA)

theorem actualMarkedProductTubeDiffeomorph_apply
    (e : PartialDiffeomorph Iᴾ Iᴹ (L×Y) M ∞) (A : Opens Y)
    (hA : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e.source) (x : L×A) :
    (actualMarkedProductTubeDiffeomorph e A hA x).val=e (x.1,x.2.val) := rfl

variable {F N H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [CompactSpace L]
  [Group H] [TopologicalSpace H] [CompactSpace H]
local notation "Iᴺ" => 𝓘(ℝ,F)

/-- Two genuine arbitrary native open chart images containing the
same compact zero orbit have the SAME actual small open convex
invariant product source. Both original restricted diffeomorphisms
and their exact evaluations are produced on it. -/
theorem exists_actualCommonMarkedConvexComparisonTube
    (e : PartialDiffeomorph Iᴾ Iᴹ (L×Y) M ∞)
    (f : PartialDiffeomorph Iᴾ Iᴺ (L×Y) N ∞)
    (hz : ∀ l:L,(l,(0:Y))∈e.source ∩ f.source)
    (R : H→* (Y≃L[ℝ]Y)) (hC : Continuous (fun g : H↦(R g).toContinuousLinearMap)) :
    ∃ A : Opens Y, (0:Y)∈A ∧ Convex ℝ (A:Set Y) ∧
      (∀ g:H,MapsTo (R g) A A) ∧
      ∃ (hA₀ : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e.source)
        (hA₁ : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆f.source)
        (e₀ : Diffeomorph Iᴾ Iᴹ (L×A) (actualPartialDiffeomorphOpenImage e _ hA₀) ∞)
        (e₁ : Diffeomorph Iᴾ Iᴺ (L×A) (actualPartialDiffeomorphOpenImage f _ hA₁) ∞),
        ∀ x : L×A,(e₀ x).val=e (x.1,x.2.val) ∧ (e₁ x).val=f (x.1,x.2.val) := by
  have hS : (univ:Set L)×ˢ({(0:Y)}:Set Y)⊆e.source∩f.source := by
    rintro ⟨l,y⟩ ⟨_,hy⟩
    have he : y=0 := mem_singleton_iff.mp hy
    subst y
    exact hz l
  obtain ⟨U,V,_hU,hV,hLU,hzV,hUV⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (e.open_source.inter f.open_source) hS
  let W : Submodule ℝ Y := ⊤
  have hW (g : H)(w : W) : R g w.val∈W := Submodule.mem_top
  let V' : Set W := Subtype.val ⁻¹' V
  have hV' : IsOpen V' := hV.preimage continuous_subtype_val
  have hz' : (0:W)∈V' := hzV (mem_singleton _)
  letI := actualLinearTransverseAction R W hW
  obtain ⟨C,hCo,hCconv,hC0,hCV,hCinv,_hRad⟩ :=
    exists_actualInvariantConvexTransverseCore R W hW hC V' hV' hz'
  have hWopen : IsOpen (W:Set Y) := by change IsOpen (univ:Set Y);exact isOpen_univ
  let A : Opens Y := ⟨Subtype.val '' C,hWopen.isOpenMap_subtype_val C hCo⟩
  have hzA : (0:Y)∈A := ⟨0,hC0,rfl⟩
  have hConvA : Convex ℝ (A:Set Y) := hCconv.linear_image W.subtype
  have hInv (g : H) : MapsTo (R g) A A := by
    rintro y ⟨w,hw,rfl⟩
    exact ⟨g•w,(hCinv g w).mpr hw,actualLinearTransverseAction_eval R W hW g w⟩
  have hA : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e.source∩f.source := by
    rintro ⟨l,y⟩ ⟨_hl,hy⟩
    obtain ⟨w,hw,rfl⟩ := hy
    exact hUV ⟨hLU (mem_univ l),hCV hw⟩
  let hA₀ : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆e.source := fun _ hx↦(hA hx).1
  let hA₁ : (actualMarkedProductCarrier (L:=L) A:Set (L×Y))⊆f.source := fun _ hx↦(hA hx).2
  exact ⟨A,hzA,hConvA,hInv,hA₀,hA₁,actualMarkedProductTubeDiffeomorph e A hA₀,
    actualMarkedProductTubeDiffeomorph f A hA₁,fun _↦⟨rfl,rfl⟩⟩

end CannasHarness.Chapter28ActualCommonMarkedConvexComparisonTube
