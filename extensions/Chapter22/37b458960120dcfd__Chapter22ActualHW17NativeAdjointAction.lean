import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! The actual adjoint and coadjoint actions of a smooth real Lie group.
There is no supplied representation or assumed infinitesimal action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function ChartedSpace
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {G : Type*} [Group G]

def actualConjugation (g h : G) : G := g * h * g⁻¹

@[simp] theorem actualConjugation_one (g : G) : actualConjugation g 1 = 1 := by
  simp [actualConjugation]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]

local notation "𝔤" => GroupLieAlgebra I G
-- TangentSpace at 1 is the model vector type E; use the ambient stock norm
-- dictionaries directly when considering the operator spaces.
local notation "𝔤ᵛ" => (E →L[ℝ] ℝ)

theorem actualConjugationFamily_smooth :
    ContMDiff (I.prod I) I ∞ (Function.uncurry (actualConjugation (G := G))) := by
  exact (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv

include I in
theorem actualConjugation_smooth (g : G) : ContMDiff I I ∞ (actualConjugation g) :=
  (contMDiff_const.mul contMDiff_id).mul contMDiff_const

/-- The actual derivative at the identity of conjugation by `g`. -/
def actualAdjoint (g : G) : E →L[ℝ] E :=
  mfderiv I I (actualConjugation g) 1

omit [LieGroup I ∞ G] in
@[simp] theorem actualAdjoint_one :
    actualAdjoint I (1 : G) = ContinuousLinearMap.id ℝ E := by
  unfold actualAdjoint
  have he : actualConjugation (1 : G) = id := by
    funext h
    simp [actualConjugation]
  rw [he, mfderiv_id]
  rfl

theorem actualAdjoint_mul (g h : G) :
    actualAdjoint I (g*h) = (actualAdjoint I g).comp (actualAdjoint I h) := by
  unfold actualAdjoint
  have he : actualConjugation (g*h) = actualConjugation g ∘ actualConjugation h := by
    funext k
    simp [actualConjugation,mul_assoc]
  rw [he]
  have hg : MDifferentiableAt I I (actualConjugation g) (actualConjugation h 1) :=
    (actualConjugation_smooth I g).contMDiffAt.mdifferentiableAt (by simp)
  have hh : MDifferentiableAt I I (actualConjugation h) 1 :=
    (actualConjugation_smooth I h).contMDiffAt.mdifferentiableAt (by simp)
  rw [mfderiv_comp _ hg hh,actualConjugation_one]

/-- The actual adjoint action; no appeal to an assigned linear representation. -/
abbrev actualAdjointAction : MulAction G 𝔤 where
  smul g v := actualAdjoint I g v
  one_smul v := by
    change actualAdjoint I (1 : G) v = v
    rw [actualAdjoint_one]
    rfl
  mul_smul g h v := by
    change actualAdjoint I (g*h) v = actualAdjoint I g (actualAdjoint I h v)
    rw [actualAdjoint_mul]
    rfl

/-- Smoothness of the actual adjoint linear operators in the group variable. -/
theorem actualAdjoint_smooth :
    ContMDiff I 𝓘(ℝ,E →L[ℝ] E) ∞ (actualAdjoint (G := G) I) := by
  intro g
  have hF := (actualConjugationFamily_smooth (G := G) I).contMDiffAt (x := (g, (1 : G)))
  have hc : ContMDiffAt I I ∞ (fun _ : G => (1 : G)) g := contMDiffAt_const
  have h := hF.mfderiv (actualConjugation (G := G)) (fun _ : G => (1 : G)) hc (by simp)
  simp only [actualConjugation_one] at h
  have heq :
      inTangentCoordinates I I (fun _ : G => (1 : G)) (fun _ : G => (1 : G))
        (actualAdjoint I) g = actualAdjoint I := by
    funext a
    have hsrc : (1 : G) ∈ (chartAt H (1 : G)).source := mem_chart_source H _
    rw [inTangentCoordinates_eq (I := I) (I' := I)
      (fun _ : G => (1 : G)) (fun _ : G => (1 : G))
      (actualAdjoint I) (x₀ := g) (x := a) hsrc hsrc]
    ext v
    have he (w : E) : tangentCoordChange I (1 : G) 1 1 w = w :=
      tangentCoordChange_self (I := I) (mem_extChartAt_source (I := I) (1 : G))
    change tangentCoordChange I (1 : G) 1 1
        (actualAdjoint I a (tangentCoordChange I (1 : G) 1 1 v)) = actualAdjoint I a v
    rw [he,he]
  change ContMDiffAt I 𝓘(ℝ,E →L[ℝ] E) ∞
    (inTangentCoordinates I I (fun _ : G => (1 : G)) (fun _ : G => (1 : G))
      (actualAdjoint I) g) g at h
  rwa [heq] at h

/-- The native coadjoint action, dual to the inverse of the actual adjoint. -/
def actualCoadjoint (g : G) (ξ : 𝔤ᵛ) : 𝔤ᵛ :=
  ξ.comp (actualAdjoint I g⁻¹)

omit [LieGroup I ∞ G] in
@[simp] theorem actualCoadjoint_one (ξ : 𝔤ᵛ) : actualCoadjoint I (1 : G) ξ = ξ := by
  ext v
  simp [actualCoadjoint]

theorem actualCoadjoint_mul (g h : G) (ξ : 𝔤ᵛ) :
    actualCoadjoint I (g*h) ξ = actualCoadjoint I g (actualCoadjoint I h ξ) := by
  ext v
  simp [actualCoadjoint,actualAdjoint_mul]

abbrev actualCoadjointAction : MulAction G 𝔤ᵛ where
  smul := actualCoadjoint I
  one_smul := actualCoadjoint_one I
  mul_smul := actualCoadjoint_mul I

theorem actualCoadjoint_smooth :
    ContMDiff (I.prod 𝓘(ℝ,𝔤ᵛ)) 𝓘(ℝ,𝔤ᵛ) ∞
      (Function.uncurry (actualCoadjoint (G := G) I)) := by
  have hA : ContMDiff I 𝓘(ℝ,E →L[ℝ] E) ∞ (fun g : G => actualAdjoint I g⁻¹) :=
    (actualAdjoint_smooth (G := G) I).comp (contMDiff_inv I ∞)
  exact contMDiff_snd.clm_comp (hA.comp contMDiff_fst)

#print axioms actualConjugationFamily_smooth
#print axioms actualAdjoint_mul
#print axioms actualAdjoint_smooth
#print axioms actualCoadjoint_mul
#print axioms actualCoadjoint_smooth
end CannasHarness.Smooth.Ch22HW17.NativeGroup
