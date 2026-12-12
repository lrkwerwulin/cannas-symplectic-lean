import CannasHarness.Chapter28ActualInvariantConvexTubeCore

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2700000
noncomputable section
open Set Function Topology TopologicalSpace
namespace CannasHarness.Chapter28ActualCompactInvariantComparisonWindow
open CannasHarness.Chapter28ActualInvariantConvexTubeCore

variable {Y L H : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace L] [CompactSpace L]
  [Group H] [TopologicalSpace H] [CompactSpace H]
variable (R : H→*(Y≃L[ℝ]Y))

/-- A genuine open Moser source in the existing open-product atlas
can be shrunk to an actual common invariant convex transverse
neighborhood. This shrink is derived from the compact full orbit,
not from a connectedness assumption on the whole Moser source. -/
theorem exists_actualCompactInvariantComparisonWindow
    (hR : Continuous (fun h : H↦(R h).toContinuousLinearMap))
    (A : Opens Y) (z : A) (hz : z.val=0)
    (S : Set (L×A)) (hS : IsOpen S) (h0 : ∀ l:L,(l,z)∈S) :
    ∃ (B : Opens Y), B≤A ∧ (0:Y)∈B ∧ Convex ℝ (B:Set Y) ∧
      (∀ h:H,MapsTo (R h) B B) ∧ ∀ x : L×A,x.2.val∈B→x∈S := by
  have hZ : (univ:Set L)×ˢ({z}:Set A)⊆S := by
    rintro ⟨l,w⟩ ⟨_,hw⟩
    have h : w=z := mem_singleton_iff.mp hw
    subst w
    exact h0 l
  obtain ⟨V,W,_hV,hW,hLU,hZV,hVW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hS hZ
  let W' : Set Y := (Subtype.val:A→Y) '' W
  have hW' : IsOpen W' := A.isOpen.isOpenMap_subtype_val W hW
  have h0W : (0:Y)∈W' := ⟨z,hZV (mem_singleton z),hz⟩
  let Q : Submodule ℝ Y := ⊤
  have hQ (h : H)(x : Q) : R h x.val∈Q := Submodule.mem_top
  letI := actualLinearTransverseAction R Q hQ
  obtain ⟨C,hC,hConv,h0C,hSub,hInv,_⟩ := exists_actualInvariantConvexTransverseCore R Q hQ hR
    (Subtype.val⁻¹' W') (hW'.preimage continuous_subtype_val) h0W
  have hTop : IsOpen (Q:Set Y) := by
    change IsOpen (univ:Set Y)
    exact isOpen_univ
  let B : Opens Y := ⟨Subtype.val '' C,hTop.isOpenMap_subtype_val C hC⟩
  have hBW : (B:Set Y)⊆W' := by
    rintro _ ⟨x,hx,rfl⟩
    exact hSub hx
  refine ⟨B,?_,⟨0,h0C,rfl⟩,hConv.linear_image Q.subtype,?_,?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := hBW hy
    exact x.property
  · intro h
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨h•x,(hInv h x).mpr hx,actualLinearTransverseAction_eval R Q hQ h x⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := hBW hx
    have hxy : y=x.2 := Subtype.ext he
    exact hVW ⟨hLU (mem_univ x.1),hxy ▸ hy⟩

variable [PreconnectedSpace L]

omit [CompactSpace L] in
/-- The original open restriction really is preconnected: it is
exactly the image of the product of the entire original angular
torus and the true convex smaller transverse domain. -/
theorem actualMarkedOpenProduct_preconnected (A B : Opens Y) (hB : B≤A)
    (hConv : Convex ℝ (B:Set Y)) :
    IsPreconnected ({x : L×A | x.2.val∈B}:Set (L×A)) := by
  let f : L×B→L×A := fun x↦(x.1,Opens.inclusion hB x.2)
  have hIncl : Continuous (Opens.inclusion hB : B→A) := continuous_subtype_val.subtype_mk _
  have hF : Continuous f := continuous_fst.prodMk (hIncl.comp continuous_snd)
  have hP : IsPreconnected (B:Set Y) := hConv.isPreconnected
  letI : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.mp hP
  have he : range f={x : L×A | x.2.val∈B} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.2.property
    · intro hx
      exact ⟨(x.1,⟨x.2.val,hx⟩),Prod.ext rfl (Subtype.ext rfl)⟩
  rw [←he]
  exact isPreconnected_range hF

end CannasHarness.Chapter28ActualCompactInvariantComparisonWindow
