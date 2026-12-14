import CannasHarness.Chapter29ActualFacetAuthorLinearDilation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set
namespace CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "E" => (↥A.indices → ℂ)
local notation "G" => (↥A.indices → Circle)
local notation "D" => facetAuthorDilation A
local notation "Z" => facetLevel A
local notation "H" => (facetPhaseNormal A).ker

/-- Restrict the author's actual affine value to the very same real
normal kernel. This is stated directly in w, not defined as a pullback. -/
def facetAuthorAffineKernelLevel (w : E) : Prop :=
  ∀ a : ↥A.indices → ℝ, facetRealNormal A a = 0 → facetAuthorAffineValue A w a = 0

theorem facetAuthorAffineKernelLevel_iff_normalized (w : E) :
    facetAuthorAffineKernelLevel A w ↔ facetAffineKernelLevel A (D w) := by
  unfold facetAuthorAffineKernelLevel facetAffineKernelLevel
  simp only [facetAuthorAffineValue_eq_normalized]

abbrev facetAuthorLevel := {w : E // facetAuthorAffineKernelLevel A w}
local notation "W" => facetAuthorLevel A

theorem facetAuthorAffineValue_rotation (g : G) (w : E) (a : ↥A.indices → ℝ) :
    facetAuthorAffineValue A (facetRotation A g w) a = facetAuthorAffineValue A w a := by
  unfold facetAuthorAffineValue facetAuthorMomentCoordinate
  simp only [facetRotation_normSq]

def facetAuthorLevelRotation (g : G) (w : W) : W :=
  ⟨facetRotation A g w.val, fun a ha ↦
    (facetAuthorAffineValue_rotation A g w.val a).trans (w.property a ha)⟩

@[reducible] def facetAuthorKernelAction : MulAction H W where
  smul g w := facetAuthorLevelRotation A g.val w
  one_smul w := by
    apply Subtype.ext
    funext i
    change ((1 : Circle) : ℂ) * w.val i = w.val i
    simp
  mul_smul g h w := by
    apply Subtype.ext
    funext i
    change ((g.val i * h.val i : Circle) : ℂ) * w.val i =
      (g.val i : ℂ) * ((h.val i : ℂ) * w.val i)
    rw [Circle.coe_mul,mul_assoc]

/-- The exact restricted dilation with the inherited subtype topologies. -/
def facetAuthorLevelHomeomorph : W ≃ₜ Z where
  toFun w := ⟨D w.val,(facetAuthorAffineKernelLevel_iff_normalized A w.val).mp w.property⟩
  invFun z := ⟨(D).symm z.val,(facetAuthorAffineKernelLevel_iff_normalized A _).mpr (by
    rw [(D).apply_symm_apply]
    exact z.property)⟩
  left_inv w := Subtype.ext ((D).symm_apply_apply w.val)
  right_inv z := Subtype.ext ((D).apply_symm_apply z.val)
  continuous_toFun := ((D).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((D).symm.continuous.comp continuous_subtype_val).subtype_mk _

local notation "L" => facetAuthorLevelHomeomorph A

theorem facetAuthorLevelHomeomorph_val (w : W) : (L w).val = D w.val := rfl

theorem facetAuthorLevelHomeomorph_symm_val (z : Z) : ((L).symm z).val = (D).symm z.val := rfl

theorem facetAuthorLevelHomeomorph_rotation (g : G) (w : W) :
    L (facetAuthorLevelRotation A g w) = facetLevelRotation A g (L w) :=
  Subtype.ext (facetAuthorDilation_rotation A g w.val)

theorem facetAuthorLevelHomeomorph_symm_rotation (g : G) (z : Z) :
    (L).symm (facetLevelRotation A g z) = facetAuthorLevelRotation A g ((L).symm z) := by
  apply (L).injective
  rw [(L).apply_symm_apply,facetAuthorLevelHomeomorph_rotation,(L).apply_symm_apply]

theorem facetAuthorLevelHomeomorph_kernel_smul (g : H) (w : W) :
    letI := facetAuthorKernelAction A
    letI := facetKernelAction A
    L (g • w) = g • L w :=
  facetAuthorLevelHomeomorph_rotation A g.val w

#print axioms facetAuthorAffineKernelLevel_iff_normalized
#print axioms facetAuthorAffineValue_rotation
#print axioms facetAuthorKernelAction
#print axioms facetAuthorLevelHomeomorph
#print axioms facetAuthorLevelHomeomorph_val
#print axioms facetAuthorLevelHomeomorph_symm_val
#print axioms facetAuthorLevelHomeomorph_rotation
#print axioms facetAuthorLevelHomeomorph_symm_rotation
#print axioms facetAuthorLevelHomeomorph_kernel_smul
end CannasHarness.Chapter29ActualFacetAuthorLevelDilation
