import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Ring

/-! The two original ambient vectors spaces need not be identified.
First extend only the mixed pairing with the common marked tangent
space. A half correction of the remaining defect then preserves the
whole alternating form, and is natural for genuine intertwiners. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

noncomputable section
open Set Function LinearMap
namespace CannasHarness.Smooth.Ch30ActualCoisotropicLinearExtension

variable {V₀ V₁ W : Type*}
  [AddCommGroup V₀] [Module ℝ V₀] [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup W] [Module ℝ W]

/-- The coisotropic condition for the actual image of the marked
linear injection. The left orthogonal is used consistently here. -/
def actualCoisotropicTangentImage (A : LinearMap.BilinForm ℝ V₀) (j : W →ₗ[ℝ] V₀) : Prop :=
  ∀ v, (∀ t, A v (j t) = 0) → v ∈ LinearMap.range j

/-- The mixed comparison, before any claim of full symplecticity. -/
structure ActualTangentCrossComparison
    (A : LinearMap.BilinForm ℝ V₀) (B : LinearMap.BilinForm ℝ V₁) (j₀ : W→ₗ[ℝ]V₀) (j₁ : W→ₗ[ℝ]V₁) where
  lin : V₀ →ₗ[ℝ] V₁
  fixes : ∀ t, lin (j₀ t) = j₁ t
  cross : ∀ v t, B (lin v) (j₁ t) = A v (j₀ t)

def actualTangentCrossRestriction (A : LinearMap.BilinForm ℝ V₀) (j : W→ₗ[ℝ]V₀) :
    V₀ →ₗ[ℝ] Module.Dual ℝ W := j.dualMap.comp A

@[simp] theorem actual_tangentCrossRestriction_apply
    (A : LinearMap.BilinForm ℝ V₀) (j : W→ₗ[ℝ]V₀) (v : V₀) (t : W) :
    actualTangentCrossRestriction A j v t = A v (j t) := rfl

/-- Extend from just the two original tangent injections and the common
restricted form. Neither a full linear comparison nor a mixed one is
an input. The formula uses a left inverse to j₀ and a right inverse to
the genuine target mixed pairing. -/
theorem exists_actual_tangentCrossComparison [FiniteDimensional ℝ V₁]
    (A : LinearMap.BilinForm ℝ V₀) (B : LinearMap.BilinForm ℝ V₁) (j₀ : W→ₗ[ℝ]V₀) (j₁ : W→ₗ[ℝ]V₁)
    (hB : B.Nondegenerate) (hj₀ : Injective j₀) (hj₁ : Injective j₁)
    (hCommon : ∀ t u, B (j₁ t) (j₁ u) = A (j₀ t) (j₀ u)) :
    Nonempty (ActualTangentCrossComparison A B j₀ j₁) := by
  let a := actualTangentCrossRestriction A j₀
  let b := actualTangentCrossRestriction B j₁
  have hsur : Surjective b := (LinearMap.dualMap_surjective_of_injective hj₁).comp
    (B.toDual hB).surjective
  obtain ⟨r,hr⟩ := j₀.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj₀)
  obtain ⟨s,hs⟩ := b.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsur)
  have hR (t : W) : r (j₀ t) = t := DFunLike.congr_fun hr t
  have hS (ξ : Module.Dual ℝ W) : b (s ξ) = ξ := DFunLike.congr_fun hs ξ
  let L : V₀→ₗ[ℝ]V₁ := j₁.comp r + s.comp (a.comp (LinearMap.id - j₀.comp r))
  have hl (v : V₀) : L v = j₁ (r v) + s (a (v - j₀ (r v))) := rfl
  refine ⟨⟨L,?_ ,?_⟩⟩
  · intro t
    rw [hl,hR,sub_self,map_zero,map_zero,add_zero]
  · intro v t
    have hSb : B (s (a (v - j₀ (r v)))) (j₁ t) = A (v - j₀ (r v)) (j₀ t) :=
      DFunLike.congr_fun (hS (a (v - j₀ (r v)))) t
    rw [hl,B.add_left,hCommon,hSb,A.sub_left]
    ring

variable {A : LinearMap.BilinForm ℝ V₀} {B : LinearMap.BilinForm ℝ V₁}
  {j₀ : W→ₗ[ℝ]V₀} {j₁ : W→ₗ[ℝ]V₁}

/-- The remaining full bilinear defect, with the required sign. -/
def actualCrossDefect (L : ActualTangentCrossComparison A B j₀ j₁) : LinearMap.BilinForm ℝ V₀ :=
  A - B.comp L.lin L.lin

theorem actual_crossDefect_apply (L : ActualTangentCrossComparison A B j₀ j₁) (x y : V₀) :
    actualCrossDefect L x y = A x y - B (L.lin x) (L.lin y) := rfl

theorem actual_crossDefect_alt (L : ActualTangentCrossComparison A B j₀ j₁)
    (hA : A.IsAlt) (hB : B.IsAlt) : (actualCrossDefect L).IsAlt :=
  hA.sub (fun v ↦ hB.self_eq_zero (L.lin v))

theorem actual_crossDefect_zero_right (L : ActualTangentCrossComparison A B j₀ j₁)
    (x : V₀) (t : W) : actualCrossDefect L x (j₀ t) = 0 := by
  rw [actual_crossDefect_apply,L.fixes,L.cross,sub_self]

theorem actual_crossDefect_zero_left (L : ActualTangentCrossComparison A B j₀ j₁)
    (hA : A.IsAlt) (hB : B.IsAlt) (t : W) (y : V₀) : actualCrossDefect L (j₀ t) y = 0 := by
  rw [← (actual_crossDefect_alt L hA hB).neg_eq y (j₀ t),actual_crossDefect_zero_right,neg_zero]

section Correct
variable [FiniteDimensional ℝ V₀]

/-- The half-defect correction is defined using the actual symplectic
isomorphism to the dual, not a choice of orbit or a scalar witness. -/
def actualCrossHalfCorrection (L : ActualTangentCrossComparison A B j₀ j₁)
    (hA : A.Nondegenerate) : V₀→ₗ[ℝ]V₀ :=
  (A.toDual hA).symm.toLinearMap.comp ((1/2:ℝ) • actualCrossDefect L)

theorem actual_crossHalfCorrection_pair (L : ActualTangentCrossComparison A B j₀ j₁)
    (hA : A.Nondegenerate) (x y : V₀) :
    A (actualCrossHalfCorrection L hA x) y = (1/2:ℝ) * actualCrossDefect L x y := by
  change A ((A.toDual hA).symm ((1/2:ℝ) • (actualCrossDefect L x))) y = _
  rw [LinearMap.BilinForm.apply_toDual_symm_apply]
  rfl

theorem actual_crossHalfCorrection_in_tangent (L : ActualTangentCrossComparison A B j₀ j₁)
    (hA : A.Nondegenerate) (hc : actualCoisotropicTangentImage A j₀) (x : V₀) :
    actualCrossHalfCorrection L hA x ∈ LinearMap.range j₀ := by
  apply hc
  intro t
  rw [actual_crossHalfCorrection_pair,actual_crossDefect_zero_right,mul_zero]

theorem actual_crossHalfCorrection_zero_tangent (L : ActualTangentCrossComparison A B j₀ j₁)
    (hA : A.Nondegenerate) (ha : A.IsAlt) (hb : B.IsAlt) (t : W) :
    actualCrossHalfCorrection L hA (j₀ t) = 0 := by
  apply hA.1
  intro y
  rw [actual_crossHalfCorrection_pair,actual_crossDefect_zero_left L ha hb,mul_zero]

theorem actual_crossHalfCorrection_square_zero (L : ActualTangentCrossComparison A B j₀ j₁)
    (hA : A.Nondegenerate) (ha : A.IsAlt) (hb : B.IsAlt)
    (hc : actualCoisotropicTangentImage A j₀) (v : V₀) :
    actualCrossHalfCorrection L hA (actualCrossHalfCorrection L hA v) = 0 := by
  obtain ⟨t,ht⟩ := actual_crossHalfCorrection_in_tangent L hA hc v
  rw [← ht,actual_crossHalfCorrection_zero_tangent L hA ha hb]

def actualCrossCorrectedMap (L : ActualTangentCrossComparison A B j₀ j₁)
    (hA : A.Nondegenerate) : V₀→ₗ[ℝ]V₁ :=
  L.lin.comp (LinearMap.id + actualCrossHalfCorrection L hA)

theorem actual_crossCorrectedMap_fixes (L : ActualTangentCrossComparison A B j₀ j₁)
    (hA : A.Nondegenerate) (ha : A.IsAlt) (hb : B.IsAlt) (t : W) :
    actualCrossCorrectedMap L hA (j₀ t) = j₁ t := by
  change L.lin (j₀ t + actualCrossHalfCorrection L hA (j₀ t)) = _
  rw [actual_crossHalfCorrection_zero_tangent L hA ha hb,add_zero,L.fixes]

theorem actual_crossCorrectedMap_preserves (L : ActualTangentCrossComparison A B j₀ j₁)
    (hA : A.Nondegenerate) (ha : A.IsAlt) (hb : B.IsAlt)
    (hc : actualCoisotropicTangentImage A j₀) (x y : V₀) :
    B (actualCrossCorrectedMap L hA x) (actualCrossCorrectedMap L hA y) = A x y := by
  let S := actualCrossHalfCorrection L hA
  have hSL (v w : V₀) : actualCrossDefect L (S v) w = 0 := by
    obtain ⟨t,ht⟩ := actual_crossHalfCorrection_in_tangent L hA hc v
    rw [← ht,actual_crossDefect_zero_left L ha hb]
  have hSR (v w : V₀) : actualCrossDefect L v (S w) = 0 := by
    obtain ⟨t,ht⟩ := actual_crossHalfCorrection_in_tangent L hA hc w
    rw [← ht,actual_crossDefect_zero_right]
  have l : B (L.lin (S x)) (L.lin y) = (1/2:ℝ) * actualCrossDefect L x y :=
    (sub_eq_zero.mp (hSL x y)).symm.trans (actual_crossHalfCorrection_pair L hA x y)
  have r : B (L.lin x) (L.lin (S y)) = (1/2:ℝ) * actualCrossDefect L x y := by
    calc
      B (L.lin x) (L.lin (S y)) = -B (L.lin (S y)) (L.lin x) := (hb.neg_eq _ _).symm
      _ = -A (S y) x := congrArg Neg.neg (sub_eq_zero.mp (hSL y x)).symm
      _ = -(1/2:ℝ) * actualCrossDefect L y x := by
        rw [actual_crossHalfCorrection_pair]
        ring
      _ = (1/2:ℝ) * actualCrossDefect L x y := by
        rw [← (actual_crossDefect_alt L ha hb).neg_eq x y]
        ring
  have q : B (L.lin (S x)) (L.lin (S y)) = 0 := by
    calc
      _ = A (S x) (S y) := (sub_eq_zero.mp (hSL x (S y))).symm
      _ = (1/2:ℝ) * actualCrossDefect L x (S y) := actual_crossHalfCorrection_pair L hA x (S y)
      _ = 0 := by rw [hSR,mul_zero]
  change B (L.lin (x+S x)) (L.lin (y+S y)) = _
  rw [L.lin.map_add x (S x),L.lin.map_add y (S y)]
  rw [B.add_left,B.add_right,B.add_right,l,r,q,actual_crossDefect_apply]
  ring

theorem actual_crossCorrectedMap_injective (L : ActualTangentCrossComparison A B j₀ j₁)
    (hA : A.Nondegenerate) (ha : A.IsAlt) (hb : B.IsAlt)
    (hc : actualCoisotropicTangentImage A j₀) : Injective (actualCrossCorrectedMap L hA) := by
  intro x y h
  apply sub_eq_zero.mp
  apply hA.1
  intro z
  rw [A.sub_left,← actual_crossCorrectedMap_preserves L hA ha hb hc x z,
    ← actual_crossCorrectedMap_preserves L hA ha hb hc y z,h,sub_self]

/-- The canonical correction of a given mixed map still intertwines
the actual form-preserving actions on both different ambients. -/
theorem actual_crossCorrectedMap_intertwines (L : ActualTangentCrossComparison A B j₀ j₁)
    (hA : A.Nondegenerate) (R₀ : V₀ ≃ₗ[ℝ] V₀) (R₁ : V₁ ≃ₗ[ℝ] V₁)
    (h₀ : ∀ u v, A (R₀ u) (R₀ v) = A u v)
    (h₁ : ∀ u v, B (R₁ u) (R₁ v) = B u v)
    (hL : ∀ u, L.lin (R₀ u) = R₁ (L.lin u)) (x : V₀) :
    actualCrossCorrectedMap L hA (R₀ x) = R₁ (actualCrossCorrectedMap L hA x) := by
  let S := actualCrossHalfCorrection L hA
  have hd (v w : V₀) : actualCrossDefect L (R₀ v) (R₀ w) = actualCrossDefect L v w := by
    rw [actual_crossDefect_apply,actual_crossDefect_apply,hL,hL,h₀,h₁]
  have heq : S (R₀ x) = R₀ (S x) := by
    apply sub_eq_zero.mp
    apply hA.1
    intro z
    obtain ⟨y,rfl⟩ := R₀.surjective z
    rw [A.sub_left,h₀]
    change A (actualCrossHalfCorrection L hA (R₀ x)) (R₀ y) -
      A (actualCrossHalfCorrection L hA x) y = 0
    rw [actual_crossHalfCorrection_pair,actual_crossHalfCorrection_pair,hd,sub_self]
  change L.lin (R₀ x+S (R₀ x)) = R₁ (L.lin (x+S x))
  rw [heq,← R₀.map_add,hL]

end Correct

#print axioms exists_actual_tangentCrossComparison
#print axioms actual_crossHalfCorrection_square_zero
#print axioms actual_crossCorrectedMap_fixes
#print axioms actual_crossCorrectedMap_preserves
#print axioms actual_crossCorrectedMap_injective
#print axioms actual_crossCorrectedMap_intertwines
end CannasHarness.Smooth.Ch30ActualCoisotropicLinearExtension
