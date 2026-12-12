import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The actual pullback of a true native smooth vector field by a true
smooth action is a jointly smooth family in base point and group
element. Use the tangent map of the joint native action and the actual
smooth tangent-bundle product, not a pointwise smoothness assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17500000

noncomputable section
open Set Function Topology ChartedSpace Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IG" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

omit [LieGroup 𝓘(ℝ, D) ∞ G] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Exact derivative of the original joint action along a vector with
zero group component. -/
theorem native_joint_action_jet_along_fixed_group
    (ψ : SmoothAction D G E M) (g : G) (p : M) (v : E) :
    (show D×E →L[ℝ] E from mfderiv ((IG).prod IE) IE
      (fun q : G×M => ψ.action q.1 q.2) (g,p)) (0,v) =
    (show E →L[ℝ] E from mfderiv IE IE (ψ.action g) p) v := by
  let A : G×M → M := fun z => ψ.action z.1 z.2
  let B : (D×E) →L[ℝ] E := mfderiv ((IG).prod IE) IE A (g,p)
  let C : E →L[ℝ] (D×E) := (0 : E →L[ℝ] D).prod (ContinuousLinearMap.id ℝ E)
  let j : M → G×M := fun z => (g,z)
  have hj : HasMFDerivAt IE ((IG).prod IE) j p C :=
    (hasMFDerivAt_const (I:=IE) (I':=IG) g p).prodMk (hasMFDerivAt_id (I:=IE) p)
  have h' : (show E →L[ℝ] E from mfderiv IE IE (ψ.action g) p)=
      B.comp (show E →L[ℝ] (D×E) from mfderiv IE ((IG).prod IE) j p) :=
    mfderiv_comp p (ψ.smooth.mdifferentiableAt (x:=(g,p)) (by simp)) hj.mdifferentiableAt
  have h : (show E →L[ℝ] E from mfderiv IE IE (ψ.action g) p)=B.comp C :=
    h'.trans (congrArg (fun L : E →L[ℝ] (D×E) => B.comp L) hj.mfderiv)
  exact (congrArg (fun L : E →L[ℝ] E => L v) h).symm

/-- The original pullback vector at p along the action of g. -/
def nativeActionPullbackSection
    (ψ : SmoothAction D G E M) (V : SmoothVectorField E M) (p : M) (g : G) :
    TangentSpace IE p :=
  (show E →L[ℝ] E from mfderiv IE IE (ψ.action g⁻¹) (ψ.action g p))
    (V.atPoint (ψ.action g p))

theorem native_action_pullback_section_smooth
    (ψ : SmoothAction D G E M) (V : SmoothVectorField E M) :
    ContMDiff ((IE).prod IG) (IE).tangent ∞
      (fun q : M×G => (⟨q.1,nativeActionPullbackSection ψ V q.1 q.2⟩ : TangentBundle IE M)) := by
  let A : G×M → M := fun q => ψ.action q.1 q.2
  let J : M×G → G×M := fun q => (q.2,q.1)
  have hJ : ContMDiff ((IE).prod IG) ((IG).prod IE) ∞ J := contMDiff_snd.prodMk contMDiff_fst
  have hTrack : ContMDiff ((IE).prod IG) IE ∞ (A ∘ J) := ψ.smooth.comp hJ
  let Z : M×G → TangentBundle IG G := fun q => ⟨q.2⁻¹,0⟩
  let Y : M×G → TangentBundle IE M := fun q => ⟨A (J q),V.atPoint (A (J q))⟩
  have hZ : ContMDiff ((IE).prod IG) (IG).tangent ∞ Z :=
    (contMDiff_zeroSection ℝ (TangentSpace IG)).comp (contMDiff_snd.inv)
  have hY : ContMDiff ((IE).prod IG) (IE).tangent ∞ Y := V.smooth.comp hTrack
  let L : (TangentBundle IG G × TangentBundle IE M) ≃ TangentBundle ((IG).prod IE) (G×M) :=
    (equivTangentBundleProd IG G IE M).symm
  have hL : ContMDiff ((IG).tangent.prod (IE).tangent) (((IG).prod IE).tangent) ∞ L :=
    contMDiff_equivTangentBundleProd_symm
  let T : TangentBundle ((IG).prod IE) (G×M) → TangentBundle IE M :=
    tangentMap ((IG).prod IE) IE A
  have hT : ContMDiff (((IG).prod IE).tangent) (IE).tangent ∞ T :=
    ψ.smooth.contMDiff_tangentMap (by simp)
  have h : ContMDiff ((IE).prod IG) (IE).tangent ∞ (T ∘ L ∘ fun q : M×G => (Z q,Y q)) :=
    hT.comp (hL.comp (hZ.prodMk hY))
  have he : (T ∘ L ∘ fun q : M×G => (Z q,Y q)) =
      fun q : M×G => (⟨q.1,nativeActionPullbackSection ψ V q.1 q.2⟩ : TangentBundle IE M) := by
    funext q
    have hp : ψ.action q.2⁻¹ (ψ.action q.2 q.1)=q.1 :=
      (ψ.mul q.2⁻¹ q.2 q.1).symm.trans (by rw [inv_mul_cancel,ψ.one])
    apply Bundle.TotalSpace.ext hp
    exact heq_of_eq (native_joint_action_jet_along_fixed_group ψ q.2⁻¹
      (ψ.action q.2 q.1) (V.atPoint (ψ.action q.2 q.1)))
  exact he ▸ h

#print axioms native_joint_action_jet_along_fixed_group
#print axioms native_action_pullback_section_smooth
end CannasHarness.Smooth.Ch30ActualCircleCoupling
