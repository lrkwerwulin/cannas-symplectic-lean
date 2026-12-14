import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The native derivative of conjugation on the identity tangent fiber.
The topology comes from the smooth two-variable conjugation map, not an
assumed continuous abstract representation. Cannas §25.3, p.158 b004. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Manifold Function Bundle Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch25CompactAdjoint

variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "I₀" => 𝓘(ℝ,D)

/-- The very same linear map whose application defines the historic
Cannas adjoint, taken on the actual tangent fiber over the unit. -/
def identityTangentAd (g : G) :
    TangentSpace I₀ (1 : G) →L[ℝ] TangentSpace I₀ (1 : G) :=
  mfderiv I₀ I₀ (fun h : G ↦ g * h * g⁻¹) 1

omit [LieGroup I₀ ∞ G] in
theorem identityTangentAd_apply (g : G) (X : TangentSpace I₀ (1 : G)) :
    identityTangentAd g X = adjointAtOne (D := D) g X := rfl

omit [LieGroup I₀ ∞ G] in
theorem identityTangentAd_one :
    identityTangentAd (D := D) (1 : G) = 1 := by
  rw [identityTangentAd,show (fun h : G ↦ 1 * h * (1 : G)⁻¹) = id by
    funext h; simp, mfderiv_id]
  rfl

private theorem conjugation_smooth :
    ContMDiff ((I₀).prod I₀) I₀ ∞ (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) :=
  (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv

private theorem conjugation_at_smooth (g : G) :
    ContMDiff I₀ I₀ ∞ (fun h : G ↦ g * h * g⁻¹) :=
  conjugation_smooth.comp (contMDiff_const.prodMk contMDiff_id)

theorem identityTangentAd_mul (g h : G) :
    identityTangentAd (D := D) (g * h) =
      identityTangentAd g * identityTangentAd h := by
  have e : ((fun k : G ↦ g * k * g⁻¹) ∘ (fun k : G ↦ h * k * h⁻¹)) =
      (fun k : G ↦ (g * h) * k * (g * h)⁻¹) := by
    funext k
    simp [Function.comp_apply,mul_inv_rev,mul_assoc]
  have d := mfderiv_comp (I := I₀) (I' := I₀) (I'' := I₀) (1 : G)
    ((conjugation_at_smooth (D := D) g).mdifferentiableAt (by simp))
    ((conjugation_at_smooth (D := D) h).mdifferentiableAt (by simp))
  rw [e,show h * (1:G) * h⁻¹ = 1 by simp] at d
  exact d

theorem identityTangentAd_pointwiseContinuous (X : TangentSpace I₀ (1 : G)) :
    Continuous (fun g : G ↦ identityTangentAd g X) := by
  let F : G × G → G := fun p ↦ p.1 * p.2 * p.1⁻¹
  let K : G → (TangentBundle I₀ G) × (TangentBundle I₀ G) :=
    fun g ↦ (⟨g,0⟩,⟨1,X⟩)
  let L := (equivTangentBundleProd I₀ G I₀ G).symm
  have hK : Continuous K :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I₀ : G → Type _)
      (IB := I₀) (n := ∞)).continuous.prodMk continuous_const
  have hL : Continuous L :=
    (contMDiff_equivTangentBundleProd_symm (I := I₀) (M := G) (I' := I₀)
      (M' := G) (n := 0)).continuous
  have hF : Continuous (tangentMap (I := (I₀).prod I₀) (I' := I₀) F) :=
    (conjugation_smooth (D := D) (G := G)).continuous_tangentMap (by simp)
  apply (totalSpaceMk_isInducing D (TangentSpace I₀) (1 : G)).continuous_iff.mpr
  apply (hF.comp (hL.comp hK)).congr
  intro g
  let j : G → G × G := fun h ↦ (g,h)
  have hj : MDifferentiable I₀ ((I₀).prod I₀) j :=
    (contMDiff_const.prodMk contMDiff_id : ContMDiff I₀ ((I₀).prod I₀) ∞ j).mdifferentiable (by simp)
  have h := mfderiv_comp (I := I₀) (I' := (I₀).prod I₀) (I'' := I₀) (1 : G)
    ((conjugation_smooth (D := D) (G := G)).mdifferentiableAt (by simp)) (hj 1)
  rw [show mfderiv I₀ ((I₀).prod I₀) j (1 : G) =
    ContinuousLinearMap.inr ℝ D D from mfderiv_prod_right] at h
  have e := DFunLike.congr_fun h X
  change (⟨F (g,1), mfderiv ((I₀).prod I₀) I₀ F (g,1) (0,X)⟩ : TangentBundle I₀ G) =
    ⟨1, identityTangentAd g X⟩
  have hbase : F (g,1) = 1 := by simp [F]
  have hd : (mfderiv ((I₀).prod I₀) I₀ F (g,1) (0,X) : D) = identityTangentAd g X := e.symm
  rw [show (⟨F (g,1), mfderiv ((I₀).prod I₀) I₀ F (g,1) (0,X)⟩ : TangentBundle I₀ G) =
    ⟨F (g,1), (identityTangentAd g X : D)⟩ from by rw [hd], hbase]

/-- Continuous linear conjugation on the single genuine identity tangent
fiber, with inverse supplied by conjugation by the inverse group element. -/
def identityTangentAdEquiv (g : G) : D ≃L[ℝ] D :=
  { identityTangentAd g with
    invFun := identityTangentAd g⁻¹
    left_inv := fun x ↦ by
      change ((identityTangentAd g⁻¹ * identityTangentAd g) : D →L[ℝ] D) x = x
      rw [← identityTangentAd_mul,inv_mul_cancel,identityTangentAd_one]
      rfl
    right_inv := fun x ↦ by
      change ((identityTangentAd g * identityTangentAd g⁻¹) : D →L[ℝ] D) x = x
      rw [← identityTangentAd_mul,mul_inv_cancel,identityTangentAd_one]
      rfl
    continuous_toFun := (identityTangentAd g).continuous
    continuous_invFun := (identityTangentAd g⁻¹).continuous }

/-- The actual monoid homomorphism, not an extra input to averaging. -/
def identityTangentAdRep : G →* (D ≃L[ℝ] D) where
  toFun := identityTangentAdEquiv
  map_one' := by ext x; exact DFunLike.congr_fun identityTangentAd_one x
  map_mul' g h := by ext x; exact DFunLike.congr_fun (identityTangentAd_mul g h) x

theorem identityTangentAdRep_continuous [FiniteDimensional ℝ D] :
    Continuous (fun g : G ↦ (identityTangentAdRep (D := D) g).toContinuousLinearMap) := by
  apply continuous_clm_apply.mpr
  exact identityTangentAd_pointwiseContinuous

#print axioms identityTangentAd_apply
#print axioms identityTangentAd_mul
#print axioms identityTangentAd_pointwiseContinuous
#print axioms identityTangentAdRep
#print axioms identityTangentAdRep_continuous
end CannasHarness.Smooth.Ch25CompactAdjoint

