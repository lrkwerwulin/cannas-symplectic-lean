import CannasHarness.Chapter29ActualFacetAuthorLevelDilation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "G" => (↥A.indices → Circle)
local notation "H" => (facetPhaseNormal A).ker
local notation "W" => facetAuthorLevel A
local notation "Z" => facetLevel A
local notation "L" => facetAuthorLevelHomeomorph A

/-- The literal author's orbit relation for the same monomial kernel. -/
def facetAuthorOrbitRel : Setoid W :=
  letI := facetAuthorKernelAction A
  MulAction.orbitRel H W

theorem facetAuthorOrbitRel_iff (x y : W) :
    (facetAuthorOrbitRel A).r x y ↔ ∃ g : G,
      facetPhaseNormal A g = 1 ∧ facetAuthorLevelRotation A g y = x := by
  letI := facetAuthorKernelAction A
  change (∃ g : H, g • y = x) ↔ _
  exact ⟨fun ⟨g,h⟩ ↦ ⟨g.val,g.property,h⟩,
    fun ⟨g,h,k⟩ ↦ ⟨⟨g,h⟩,k⟩⟩

theorem facetAuthorLevelHomeomorph_orbit_iff (x y : W) :
    (facetAuthorOrbitRel A).r x y ↔ (facetOrbitRel A).r (L x) (L y) := by
  rw [facetAuthorOrbitRel_iff,facetOrbitRel_iff]
  constructor
  · rintro ⟨g,hg,h⟩
    exact ⟨g,hg,(facetAuthorLevelHomeomorph_rotation A g y).symm.trans (congrArg L h)⟩
  · rintro ⟨g,hg,h⟩
    refine ⟨g,hg,(L).injective ?_⟩
    exact (facetAuthorLevelHomeomorph_rotation A g y).trans h

abbrev facetAuthorQuotient := Quotient (facetAuthorOrbitRel A)

local notation "Qw" => facetAuthorQuotient A
local notation "Qz" => facetQuotient A
local notation "πw" => (Quotient.mk (facetAuthorOrbitRel A) : W → Qw)
local notation "πz" => (Quotient.mk (facetOrbitRel A) : Z → Qz)

/-- The induced homeomorphism of the actual orbit quotients. Neither the
author quotient nor the already established target quotient is replaced
by a different topological object. -/
def facetAuthorQuotientHomeomorph : Qw ≃ₜ Qz :=
  Homeomorph.Quotient.congr L (facetAuthorLevelHomeomorph_orbit_iff A)

local notation "F" => facetAuthorQuotientHomeomorph A

theorem facetAuthorQuotientHomeomorph_mk (w : W) : F (πw w) = πz (L w) := rfl

theorem facetAuthorQuotientHomeomorph_symm_mk (z : Z) :
    (F).symm (πz z) = πw ((L).symm z) := by
  apply (F).injective
  rw [(F).apply_symm_apply,facetAuthorQuotientHomeomorph_mk,(L).apply_symm_apply]

theorem facetAuthorQuotientHomeomorph_mk_rotation (g : G) (w : W) :
    F (πw (facetAuthorLevelRotation A g w)) = πz (facetLevelRotation A g (L w)) := by
  rw [facetAuthorQuotientHomeomorph_mk,facetAuthorLevelHomeomorph_rotation]

#print axioms facetAuthorOrbitRel_iff
#print axioms facetAuthorLevelHomeomorph_orbit_iff
#print axioms facetAuthorQuotientHomeomorph
#print axioms facetAuthorQuotientHomeomorph_mk
#print axioms facetAuthorQuotientHomeomorph_symm_mk
#print axioms facetAuthorQuotientHomeomorph_mk_rotation
end CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
