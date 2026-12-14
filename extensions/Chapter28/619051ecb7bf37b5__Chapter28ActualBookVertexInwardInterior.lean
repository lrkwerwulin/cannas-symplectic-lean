import CannasHarness.Chapter28ActualFiniteStrictInteriorFromActiveDirection
import CannasHarness.Chapter28ActualOriginalInitialBookMarkFromVertices

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
namespace CannasHarness.Chapter28ActualBookVertexInwardInterior
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalBookMarkInputs
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualNativeBookPhysicalImageCalibration
open CannasHarness.Chapter28ActualFiniteBookRangeTransport
open CannasHarness.Chapter28ActualBookVertexInActiveFace
open CannasHarness.Chapter28ActualFiniteStrictInteriorFromActiveDirection
open CannasHarness.Chapter29FiniteFacetSupportPolar

variable {N F : Type} [Fintype N]
local notation "D" => CircleProductModel N
local notation "D★" => (D →L[ℝ] ℝ)
local notation "Q" => ((N → ℝ) →L[ℝ] ℝ)

/-- Use the actual ambient basis of the indicated book mark to
make one genuine continuous linear covector negative on exactly
the needed active rows. Its value on each such realified ambient
integer vector is literally minus one. -/
theorem actualBookMarkedActiveRows_have_actualInwardCovector
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F) (v : Q)
    (hBook : ActualBookActiveIntegralMarkAt normals bound rows v) :
    ∃ d : Q, ∀ f ∈ rows, v (realIntegerLatticePoint (normals f)) = bound f →
      d (realIntegerLatticePoint (normals f)) = -1 := by
  classical
  rcases hBook with @⟨I,J,hI,hJ,hDec,B,idx,hIdx,hRow,hActive,hCover⟩
  let a : I ⊕ J → ℝ := Sum.elim (fun _ ↦ -1) (fun _ ↦ 0)
  let b : Basis (I ⊕ J) ℝ (N → ℝ) := actualBookRealification B
  let d : Q := (b.constr ℝ a).toContinuousLinearMap
  refine ⟨d,?_⟩
  intro f hf hAct
  obtain ⟨i,hi⟩ := hCover f hf hAct
  rw [← hi,← hRow i,← actualBookRealification_column B (Sum.inl i)]
  change (b.constr ℝ a) (b (Sum.inl i)) = -1
  rw [Basis.constr_basis]
  rfl

variable {M : Type} [TopologicalSpace M] [CompactSpace M]

/-- Start at a literal extreme book vertex of the actual compact
moment image. It is attained by an actual original point. The
supplied exact extreme-vertex mark gives a real inward covector
and an actual strict ray into the ambient interior, not a change
of ambient dimension or use of an assumed regular chamber. -/
theorem exists_actualOriginalBookVertex_attained_inwardRay
    (μ : M → D★) (hμC : Continuous μ) (p₀ : M)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows)
    (hVertices : ∀ v ∈ Set.extremePoints ℝ
      (finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows),
      ActualBookActiveIntegralMarkAt normals bound rows v) :
    let n := fun j ↦ realIntegerLatticePoint (normals j)
    let P := finiteHalfspacePolytope n bound rows
    ∃ (p : M) (v d : Q) (r : ℝ),
      actualOriginalActiveFaceMoment μ p = v ∧ v ∈ Set.extremePoints ℝ P ∧
      (∀ f ∈ rows, v (n f) = bound f → d (n f) = -1) ∧ 0 < r ∧
      ∀ t ∈ Ioo 0 r, v + t • d ∈ interior P ∧ ∀ f ∈ rows, (v + t • d) (n f) < bound f := by
  let n := fun j ↦ realIntegerLatticePoint (normals j)
  let P := finiteHalfspacePolytope n bound rows
  have he : actualOriginalActiveFaceMoment μ = (actualNativeToBookFaceMomentEquiv N) ∘ μ :=
    funext (actualFiniteBookReadout_eq_nativePeriodEquiv μ)
  have hC : Continuous (actualOriginalActiveFaceMoment μ) := by
    rw [he]
    exact (actualNativeToBookFaceMomentEquiv N).continuous.comp hμC
  have hE : range (actualOriginalActiveFaceMoment μ) = P := hImage
  have hP : IsCompact P := hE ▸ isCompact_range hC
  have h0 : actualOriginalActiveFaceMoment μ p₀ ∈ P := hE ▸ mem_range_self p₀
  obtain ⟨v,hv,_hFace⟩ :=
    actualFiniteActiveFace_has_original_vertex n bound rows hP (actualOriginalActiveFaceMoment μ p₀) h0
  have hvP : v ∈ P := extremePoints_subset hv
  have hvRange : v ∈ range (actualOriginalActiveFaceMoment μ) := hE.symm ▸ hvP
  obtain ⟨p,hp⟩ := hvRange
  obtain ⟨d,hd⟩ := actualBookMarkedActiveRows_have_actualInwardCovector normals bound rows v (hVertices v hv)
  obtain ⟨r,hr,hRay⟩ := actualFiniteHalfspace_inwardRay_strict_interior n bound rows v d hvP
    (fun f hf heq ↦ by rw [hd f hf heq]; norm_num)
  exact ⟨p,v,d,r,hp,hv,hd,hr,hRay⟩

/-- The genuine vertex-ray yields nonempty ambient interior from
the same finite image and original nonempty compact source. -/
theorem actualOriginalBookRange_nonemptyInterior_of_vertices
    (μ : M → D★) (hμC : Continuous μ) (p₀ : M)
    (normals : F → (N → ℤ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) =
      finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows)
    (hVertices : ∀ v ∈ Set.extremePoints ℝ
      (finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows),
      ActualBookActiveIntegralMarkAt normals bound rows v) :
    (interior (finiteHalfspacePolytope (fun j ↦ realIntegerLatticePoint (normals j)) bound rows)).Nonempty := by
  obtain ⟨_p,v,d,r,_hp,_hv,_hd,hr,hRay⟩ :=
    exists_actualOriginalBookVertex_attained_inwardRay μ hμC p₀ normals bound rows hImage hVertices
  exact ⟨v + (r / 2) • d,(hRay (r / 2) ⟨by linarith,by linarith⟩).1⟩

#print axioms actualBookMarkedActiveRows_have_actualInwardCovector
#print axioms exists_actualOriginalBookVertex_attained_inwardRay
#print axioms actualOriginalBookRange_nonemptyInterior_of_vertices
end CannasHarness.Chapter28ActualBookVertexInwardInterior
