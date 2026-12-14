import CannasHarness.Chapter29ActualFacetVertexWindowOrbitProduct
import CannasHarness.Chapter29ActualFacetCompactOrbitQuotient

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29ActualFacetVertexQuotientImage
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetVertexPositiveRadialSlice
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (v : (K → ℝ) →L[ℝ] ℝ)

local notation "Z" => facetLevel A
local notation "Quo" => facetQuotient A
local notation "Win" => facetVertexLevelWindow A v
local notation "π" => facetActualOrbitProject A

/-- The actual vertex window's image in the original ambient orbit quotient.
This is not an orbit quotient with a newly chosen relation or topology. -/
def facetVertexQuotientWindow : Set Quo := π '' Win

local notation "QWin" => facetVertexQuotientWindow A v

theorem facetVertexQuotientWindow_isOpen : IsOpen QWin :=
  (facetActualOrbitProject_isOpenQuotientMap A).isOpenMap Win
    (facetVertexLevelWindow_isOpen A v)

/-- Exact saturation: no representative can enter or leave the vertex window
when replaced by another representative in the same original orbit. -/
theorem facetVertexQuotientWindow_preimage : π ⁻¹' QWin = Win := by
  ext z
  change π z ∈ QWin ↔ z ∈ Win
  constructor
  · rintro ⟨w,hw,hπ⟩
    have hrel := (facetActualOrbitProject_fiber_iff A z w).mp hπ.symm
    obtain ⟨g,_,hg⟩ := (facetOrbitRel_iff A z w).mp hrel
    rw [← hg]
    exact facetVertexLevelWindow_rotation A v g w hw
  · intro hz
    exact ⟨z,hz,rfl⟩

theorem facetActualOrbitProject_mem_vertexWindow (z : Z) :
    π z ∈ QWin ↔ z ∈ Win :=
  Set.ext_iff.mp (facetVertexQuotientWindow_preimage A v) z

/-- The restriction and corestriction of the same original projection. -/
def facetVertexWindowProject (z : Win) : QWin := ⟨π z.val,⟨z.val,z.property,rfl⟩⟩

theorem facetVertexWindowProject_isOpenQuotientMap :
    IsOpenQuotientMap (facetVertexWindowProject A v) := by
  have hπ := facetActualOrbitProject_isOpenQuotientMap A
  have hm : ∀ z ∈ Win, π z ∈ QWin := fun z hz ↦ ⟨z,hz,rfl⟩
  refine ⟨?_,hπ.continuous.subtype_map hm, hπ.isOpenMap.subtype_map
    (facetVertexLevelWindow_isOpen A v) hm⟩
  rintro ⟨x,hx⟩
  obtain ⟨z,hz,h⟩ := hx
  exact ⟨⟨z,hz⟩,Subtype.ext h⟩

theorem facetVertexWindowProject_fiber_iff (z w : Win) :
    facetVertexWindowProject A v z = facetVertexWindowProject A v w ↔
      (facetOrbitRel A).r z.val w.val := by
  exact Subtype.ext_iff.trans (facetActualOrbitProject_fiber_iff A z.val w.val)

/-- The original level cover descends to the very same orbit quotient. -/
theorem facetVertexQuotientWindow_cover (hP : IsCompact P) (x : Quo) :
    ∃ w ∈ P.extremePoints ℝ, x ∈ facetVertexQuotientWindow A w := by
  obtain ⟨z,rfl⟩ := (facetActualOrbitProject_isOpenQuotientMap A).surjective x
  obtain ⟨w,hw,hz⟩ := facetVertexLevelWindow_cover A hP z
  exact ⟨w,hw,⟨z,hz,rfl⟩⟩

theorem facetVertexQuotientWindow_chart_data (hP : IsCompact P)
    (hInt : FacetVertexActiveIntegerReadouts A) (x : Quo) :
    ∃ w, ∃ _ : w ∈ P.extremePoints ℝ, ∃ _ : FacetVertexIntegralDual A w,
      x ∈ facetVertexQuotientWindow A w := by
  obtain ⟨w,hw,hx⟩ := facetVertexQuotientWindow_cover A hP x
  exact ⟨w,hw,facetVertexIntegralDual A w hw (hInt w hw),hx⟩

#print axioms facetVertexQuotientWindow_isOpen
#print axioms facetVertexQuotientWindow_preimage
#print axioms facetActualOrbitProject_mem_vertexWindow
#print axioms facetVertexWindowProject_isOpenQuotientMap
#print axioms facetVertexWindowProject_fiber_iff
#print axioms facetVertexQuotientWindow_cover
#print axioms facetVertexQuotientWindow_chart_data
end CannasHarness.Chapter29ActualFacetVertexQuotientImage
