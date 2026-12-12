import CannasHarness.Chapter06IsotopySpaceTimeInverse
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section

open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,E×ℝ)
local notation "IP" => ModelWithCorners.prod IE IR

omit [IsManifold IE ∞ M] in
def nativeIsotopyEval (ρ : Isotopy E M) (q : M×ℝ) : M :=
  ρ.atTime q.2 q.1

omit [IsManifold IE ∞ M] in
theorem nativeIsotopyEval_smooth (ρ : Isotopy E M) :
    ContMDiff IF IE ∞ (nativeIsotopyEval ρ) := by
  rw [modelWithCornersSelf_prod]
  exact ρ.smooth

omit [IsManifold IE ∞ M] in
def actualNativeIsotopyGenerator (ρ : Isotopy E M) : ActualTimeField E M :=
  fun t y => mfderiv IR IE (fun s => ρ.atTime s ((ρ.atTime t).symm y)) t (1:ℝ)

omit [IsManifold IE ∞ M] in
private theorem nativeIsotopy_velocity_from_tangent (ρ : Isotopy E M) (q : M×ℝ) :
    (show E from mfderiv IR IE (fun r => ρ.atTime r q.1) q.2 (1:ℝ)) =
      (show E from mfderiv IF IE (nativeIsotopyEval ρ) q ((0:E),(1:ℝ))) := by
  have hx : HasMFDerivAt IR IF (fun r : ℝ => (q.1,r)) q.2
      (ContinuousLinearMap.inr ℝ E ℝ) := by
    rw [modelWithCornersSelf_prod]
    apply ((hasMFDerivAt_const (I:=IR) (I':=IE) q.1 q.2).prodMk
      (hasMFDerivAt_id (I:=IR) (x:=q.2))).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro u
    rfl
  have hρ := ((nativeIsotopyEval_smooth ρ).mdifferentiableAt (x:=q) (by simp)).hasMFDerivAt
  exact congrArg (fun L : ℝ→L[ℝ]E => L (1:ℝ)) (hρ.comp q.2 hx).mfderiv

variable [CompleteSpace E]

theorem actualNativeIsotopyGenerator_smooth (ρ : Isotopy E M) :
    SmoothTimeField (actualNativeIsotopyGenerator ρ) := by
  let W : ActualTimeField E M := fun _ _ => 0
  have hW : SmoothTimeField W := by
    have hz : ContMDiff IE (IE).tangent ∞ (fun x : M => (⟨x,0⟩ : TangentBundle IE M)) :=
      contMDiff_zeroSection ℝ (TangentSpace IE)
    exact hz.comp contMDiff_fst
  let S := timeSuspension W hW (fun _ => 1) contMDiff_const
  let T : M×ℝ→TangentBundle IF (M×ℝ) := fun q => ⟨q,S.atPoint q⟩
  have hT : ContMDiff IF (IF).tangent ∞ T := S.smooth
  have hD : ContMDiff (IF).tangent (IE).tangent ∞ (tangentMap IF IE (nativeIsotopyEval ρ)) :=
    (nativeIsotopyEval_smooth ρ).contMDiff_tangentMap (by simp)
  let F := tangentMap IF IE (nativeIsotopyEval ρ) ∘ T ∘ nativeIsotopySpaceTimeInv ρ
  have hF : ContMDiff IF (IE).tangent ∞ F :=
    hD.comp (hT.comp (nativeIsotopySpaceTimeInv_smooth ρ))
  have he : (fun q : M×ℝ => (⟨q.1,actualNativeIsotopyGenerator ρ q.2 q.1⟩ : TangentBundle IE M))=F := by
    funext q
    let p := nativeIsotopySpaceTimeInv ρ q
    apply Bundle.TotalSpace.ext
    · exact ((ρ.atTime q.2).apply_symm_apply q.1).symm
    · have hv : (show E×ℝ from S.atPoint p)=((0:E),(1:ℝ)) := rfl
      change HEq (show E from mfderiv IR IE (fun r => ρ.atTime r p.1) p.2 (1:ℝ))
        (show E from mfderiv IF IE (nativeIsotopyEval ρ) p (S.atPoint p))
      exact heq_of_eq ((nativeIsotopy_velocity_from_tangent ρ p).trans
        (congrArg (fun z : E×ℝ => (show E from mfderiv IF IE (nativeIsotopyEval ρ) p z)) hv).symm)
  change ContMDiff IP (IE).tangent ∞
    (fun q : M×ℝ => (⟨q.1,actualNativeIsotopyGenerator ρ q.2 q.1⟩ : TangentBundle IE M))
  rw [←modelWithCornersSelf_prod,he]
  exact hF

theorem actualNativeIsotopyGenerator_smooth_in_charts (ρ : Isotopy E M) :
    SmoothTimeFieldInCharts (actualNativeIsotopyGenerator ρ) :=
  (smoothTimeField_iff_native_charts _).mp (actualNativeIsotopyGenerator_smooth ρ)

#print axioms actualNativeIsotopyGenerator_smooth
#print axioms actualNativeIsotopyGenerator_smooth_in_charts
end CannasHarness.Smooth.Ch06ActualTimeFlow
