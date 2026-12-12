import CannasHarness.Chapter22ActualHW17NativeAdjointAction
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Actual differentials of the inversion and coadjoint orbit maps.
The differential of coadjoint action is proved to be minus the dual of the
actual adjoint differential. Identifying the latter with the bracket of
left-invariant vector fields remains a separate statement. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Function
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]

local notation "V" => (E →L[ℝ] E)
local notation "D" => (E →L[ℝ] ℝ)

/-- Derived directly from the actual product and inverse maps. -/
theorem actualInversionDifferential_at_one (x : E) :
    mfderiv I I (fun g : G => g⁻¹) (1 : G) x = -x := by
  let invG : G → G := fun g => g⁻¹
  let mult : G × G → G := fun p => p.1 * p.2
  let pair : G → G × G := fun g => (id g,invG g)
  have hinv : MDifferentiableAt I I invG (1 : G) :=
    (contMDiff_inv I ∞).contMDiffAt.mdifferentiableAt (by simp)
  have hid : MDifferentiableAt I I (id : G → G) 1 := mdifferentiableAt_id
  have hp : MDifferentiableAt I (I.prod I) pair 1 := hid.prodMk hinv
  have hm : MDifferentiableAt (I.prod I) I mult ((1 : G),(1 : G)) :=
    (contMDiff_mul I ∞).contMDiffAt.mdifferentiableAt (by simp)
  have hc := mfderiv_comp_of_eq hm hp (show pair 1 = ((1 : G),1) by simp [pair,invG])
  have hconst : mult ∘ pair = fun _ : G => (1 : G) := by
    funext g
    simp [mult,pair,invG]
  have hp' : mfderiv I (I.prod I) pair 1 =
      (ContinuousLinearMap.id ℝ E).prod (mfderiv I I invG 1) := by
    have h := mfderiv_prodMk hid hinv
    rw [mfderiv_id] at h
    exact h
  have hm' (u v : E) : mfderiv (I.prod I) I mult ((1 : G),(1 : G)) (u,v) = u+v := by
    have h := mfderiv_prod_eq_add_apply (v := (u,v)) hm
    have hR : (fun z : G => z * 1) = id := by funext z; simp
    have hL : (fun z : G => 1 * z) = id := by funext z; simp
    dsimp only [mult] at h
    rw [hR,hL,mfderiv_id] at h
    exact h
  have hpairOne : pair 1 = ((1 : G),1) := by simp [pair,invG]
  rw [hconst,mfderiv_const,hpairOne,hp'] at hc
  have h := congrArg (fun A : V => A x) hc
  change 0 = mfderiv (I.prod I) I mult ((1 : G),(1 : G)) (x,mfderiv I I invG 1 x) at h
  rw [hm'] at h
  exact add_left_cancel (h.symm.trans (add_neg_cancel x).symm)

/-- The actual adjoint differential applied first to the group direction,
then to the Lie-algebra argument. -/
def actualAdjointDerivative (X Y : GroupLieAlgebra I G) : GroupLieAlgebra I G :=
  (show V from mfderiv I 𝓘(ℝ,V) (actualAdjoint (G := G) I) 1 X) Y

/-- The actual coadjoint orbit differential, independently of any
identification with the algebraic bracket. -/
def actualCoadjointOrbitDerivative (ξ : D) :
    GroupLieAlgebra I G →L[ℝ] D :=
  mfderiv I 𝓘(ℝ,D) (fun g : G => actualCoadjoint I g ξ) 1

theorem actualCoadjointOrbitDerivative_apply (ξ : D) (X Y : GroupLieAlgebra I G) :
    actualCoadjointOrbitDerivative (G := G) I ξ X Y =
      -ξ (actualAdjointDerivative I X Y) := by
  let invG : G → G := fun g => g⁻¹
  let A : G → V := actualAdjoint I
  let post : V →L[ℝ] D := ξ.postcomp E
  have hinv : MDifferentiableAt I I invG (1 : G) :=
    (contMDiff_inv I ∞).contMDiffAt.mdifferentiableAt (by simp)
  have hA : MDifferentiableAt I 𝓘(ℝ,V) A (invG 1) :=
    (actualAdjoint_smooth (G := G) I).contMDiffAt.mdifferentiableAt (by simp)
  have hleft := mfderiv_comp (1 : G) hA hinv
  have hpost : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,D) post ((A ∘ invG) 1) :=
    (post.hasFDerivAt (x := (A ∘ invG) 1)).hasMFDerivAt.mdifferentiableAt
  have hright := mfderiv_comp (1 : G) hpost (hA.comp (1 : G) hinv)
  have hpost' : mfderiv 𝓘(ℝ,V) 𝓘(ℝ,D) post ((A ∘ invG) 1) = post := by
    rw [mfderiv_eq_fderiv]
    exact post.hasFDerivAt.fderiv
  have hi : invG 1 = (1 : G) := by simp [invG]
  have hX : mfderiv I I invG (1 : G) X = -X := actualInversionDifferential_at_one I X
  change (show D from mfderiv I 𝓘(ℝ,D) (post ∘ (A ∘ invG)) (1 : G) X) Y = _
  rw [hright,hpost',hleft,hi]
  let dA : E →L[ℝ] V := mfderiv I 𝓘(ℝ,V) A (1 : G)
  change ξ ((dA (mfderiv I I invG (1 : G) X)) Y) = -ξ ((dA X) Y)
  rw [hX,dA.map_neg,neg_apply,ξ.map_neg]

#print axioms actualInversionDifferential_at_one
#print axioms actualCoadjointOrbitDerivative_apply
end CannasHarness.Smooth.Ch22HW17.NativeGroup
