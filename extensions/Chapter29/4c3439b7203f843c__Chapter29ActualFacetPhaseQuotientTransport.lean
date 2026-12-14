import CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Subgroup.Ker

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (B : ActualPrimitiveFacetPresentation K J P)

abbrev facetLevel := {z : ↥A.indices → ℂ // facetAffineKernelLevel A z}

/-- The actual monomial normal map in the unchanged ambient period coordinate frame. -/
def facetPhaseNormal : (↥A.indices → Circle) →* (K → Circle) where
  toFun z k := ∏ i, z i ^ (A.rows i.val k)
  map_one' := by funext k; simp
  map_mul' z w := by funext k; simp [mul_zpow,Finset.prod_mul_distrib]

def facetRotation (g : ↥A.indices → Circle) (z : ↥A.indices → ℂ) : ↥A.indices → ℂ :=
  fun i ↦ (g i : ℂ) * z i

theorem facetRotation_normSq (g : ↥A.indices → Circle) (z : ↥A.indices → ℂ) (i : ↥A.indices) :
    Complex.normSq (facetRotation A g z i) = Complex.normSq (z i) := by
  simp [facetRotation,Complex.normSq_mul]

def facetLevelRotation (g : ↥A.indices → Circle) (z : facetLevel A) : facetLevel A :=
  ⟨facetRotation A g z.val, by
    intro a ha
    have hv : facetAffineValue A (facetRotation A g z.val) a = facetAffineValue A z.val a := by
      unfold facetAffineValue
      simp only [facetRotation_normSq]
    rw [hv]
    exact z.property a ha⟩

@[reducible] def facetKernelAction : MulAction (facetPhaseNormal A).ker (facetLevel A) where
  smul g z := facetLevelRotation A g.val z
  one_smul z := by
    apply Subtype.ext
    funext i
    change ((1 : Circle) : ℂ) * z.val i = z.val i
    simp
  mul_smul g h z := by
    apply Subtype.ext
    funext i
    change ((g.val i * h.val i : Circle) : ℂ) * z.val i =
      (g.val i : ℂ) * ((h.val i : ℂ) * z.val i)
    rw [Circle.coe_mul,mul_assoc]

def facetOrbitRel : Setoid (facetLevel A) :=
  letI := facetKernelAction A
  MulAction.orbitRel (facetPhaseNormal A).ker (facetLevel A)

theorem facetOrbitRel_iff (x y : facetLevel A) :
    (facetOrbitRel A).r x y ↔ ∃ g : ↥A.indices → Circle,
      facetPhaseNormal A g = 1 ∧ facetLevelRotation A g y = x := by
  letI := facetKernelAction A
  change (∃ g : (facetPhaseNormal A).ker, g • y = x) ↔ _
  exact ⟨fun ⟨g,h⟩ ↦ ⟨g.val,g.property,h⟩,
    fun ⟨g,h,k⟩ ↦ ⟨⟨g,h⟩,k⟩⟩

variable (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (e i))

include he in
theorem facetPhaseNormal_reindex (g : ↥A.indices → Circle) :
    facetPhaseNormal B (facetReindex A B e g) = facetPhaseNormal A g := by
  funext k
  change (∏ j, facetReindex A B e g j ^ (B.rows j.val k)) = ∏ i, g i ^ (A.rows i.val k)
  rw [← e.prod_comp (fun j ↦ facetReindex A B e g j ^ (B.rows j.val k))]
  apply Finset.prod_congr rfl
  intro i _
  have hi : A.rows i.val = B.rows (e i).val := congrArg Prod.fst (he i)
  rw [facetReindex_apply,hi]

theorem facetReindex_rotation (g : ↥A.indices → Circle) (z : ↥A.indices → ℂ) :
    facetReindex A B e (facetRotation A g z) =
      facetRotation B (facetReindex A B e g) (facetReindex A B e z) := rfl

def facetKernelMulEquiv : (facetPhaseNormal A).ker ≃* (facetPhaseNormal B).ker where
  toFun g := ⟨facetReindex A B e g.val, by
    change facetPhaseNormal B (facetReindex A B e g.val) = 1
    exact (facetPhaseNormal_reindex A B e he g.val).trans g.property⟩
  invFun g := ⟨facetReindex B A e.symm g.val, by
    have h := facetPhaseNormal_reindex A B e he (facetReindex B A e.symm g.val)
    have hg : facetReindex A B e (facetReindex B A e.symm g.val) = g.val :=
      facetReindex_symm B A e.symm g.val
    rw [hg] at h
    exact h.symm.trans g.property⟩
  left_inv g := Subtype.ext (facetReindex_symm A B e g.val)
  right_inv g := Subtype.ext (facetReindex_symm B A e.symm g.val)
  map_mul' _ _ := Subtype.ext rfl

/-- Homeomorphism on the literal affine-kernel zero levels, with the inherited topology. -/
def facetLevelHomeomorph : facetLevel A ≃ₜ facetLevel B where
  toFun z := ⟨facetReindex A B e z.val,(facetAffineKernelLevel_reindex A B e he z.val).mp z.property⟩
  invFun z := ⟨facetReindex B A e.symm z.val, (facetAffineKernelLevel_reindex A B e he _).mpr (by
    have hz : facetReindex A B e (facetReindex B A e.symm z.val) = z.val :=
      facetReindex_symm B A e.symm z.val
    rw [hz]
    exact z.property)⟩
  left_inv z := Subtype.ext (facetReindex_symm A B e z.val)
  right_inv z := Subtype.ext (facetReindex_symm B A e.symm z.val)
  continuous_toFun := ((facetReindex_continuous A B e).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((facetReindex_continuous B A e.symm).comp continuous_subtype_val).subtype_mk _

theorem facetLevelHomeomorph_rotation (g : ↥A.indices → Circle) (z : facetLevel A) :
    facetLevelHomeomorph A B e he (facetLevelRotation A g z) =
      facetLevelRotation B (facetReindex A B e g) (facetLevelHomeomorph A B e he z) :=
  Subtype.ext (facetReindex_rotation A B e g z.val)

theorem facetLevelHomeomorph_orbits (x y : facetLevel A) :
    (facetOrbitRel A).r x y ↔
      (facetOrbitRel B).r (facetLevelHomeomorph A B e he x) (facetLevelHomeomorph A B e he y) := by
  simp only [facetOrbitRel_iff]
  constructor
  · rintro ⟨g,hg,hxy⟩
    exact ⟨facetReindex A B e g,(facetPhaseNormal_reindex A B e he g).trans hg,
      (facetLevelHomeomorph_rotation A B e he g y).symm.trans
        (congrArg (facetLevelHomeomorph A B e he) hxy)⟩
  · rintro ⟨g,hg,hxy⟩
    let f := facetReindex B A e.symm g
    have hf : facetReindex A B e f = g := facetReindex_symm B A e.symm g
    refine ⟨f, (facetPhaseNormal_reindex A B e he f).symm.trans ?_, ?_⟩
    · rwa [hf]
    · apply (facetLevelHomeomorph A B e he).injective
      rwa [facetLevelHomeomorph_rotation,hf]

abbrev facetQuotient := Quotient (facetOrbitRel A)

def facetQuotientHomeomorph : facetQuotient A ≃ₜ facetQuotient B :=
  Homeomorph.Quotient.congr (facetLevelHomeomorph A B e he) (facetLevelHomeomorph_orbits A B e he)

theorem facetQuotientHomeomorph_mk (z : facetLevel A) :
    facetQuotientHomeomorph A B e he (Quotient.mk (facetOrbitRel A) z) =
      Quotient.mk (facetOrbitRel B) (facetLevelHomeomorph A B e he z) := rfl

#print axioms facetOrbitRel_iff
#print axioms facetPhaseNormal_reindex
#print axioms facetKernelMulEquiv
#print axioms facetLevelHomeomorph
#print axioms facetLevelHomeomorph_rotation
#print axioms facetLevelHomeomorph_orbits
#print axioms facetQuotientHomeomorph_mk
end CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
