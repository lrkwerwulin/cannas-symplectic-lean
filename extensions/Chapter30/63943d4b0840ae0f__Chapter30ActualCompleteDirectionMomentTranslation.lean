import CannasHarness.Chapter30ActualCompleteFlowMomentAndEquivariance
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! If a genuine complete native flow has the exact bumped vector
moment derivative, the original moment translates in that actual
fixed direction on a real signed window as long as the straight
line comparison stays in the core. The result is derived by true
target ODE uniqueness, not a hypothesized orbit-control property. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27NativeCompactFlow

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

def actual_native_moment_bump_direction_field {a : F} (c : ContDiffBump a) (η : F) :
    SmoothVectorField F F := by
  let Q : F→ModelProd F F := fun x => (x,c x • η)
  have hQ : ContMDiff IF (IF).tangent ∞ Q := by
    change ContMDiff IF ((IF).prod IF) ∞ Q
    rw [← modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk (c.contDiff.smul contDiff_const)).contMDiff
  have hS : ContMDiff (IF).tangent (IF).tangent ∞
      ((tangentBundleModelSpaceHomeomorph IF).symm : ModelProd F F→TangentBundle IF F) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  exact ⟨fun x => c x • η,hS.comp hQ⟩

theorem actual_native_complete_flow_vector_moment_curve {a : F} (c : ContDiffBump a) (η : F)
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (μ : M→F) (hμ : ContMDiff IE IF ∞ μ)
    (hD : ∀ p, (mfderiv IE IF μ p) (V.atPoint p)=c (μ p) • η) (p : M) :
    IsMIntegralCurve (I:=IF) (fun t => μ (P.eval (p,t)))
      (actual_native_moment_bump_direction_field c η).atPoint := by
  intro t
  let x := P.eval (p,t)
  let A : E→L[ℝ]F := mfderiv IE IF μ x
  let v : E := V.atPoint x
  let w : F := c (μ x) • η
  have hAv : A v=w := hD x
  have hT : HasMFDerivAt IR IF (fun s => μ (P.eval (p,s))) t
      (A.comp ((1 : ℝ→L[ℝ]ℝ).smulRight v)) :=
    (hμ.mdifferentiableAt (by simp)).hasMFDerivAt.comp t (P.derivative p t)
  have hEq : A.comp ((1 : ℝ→L[ℝ]ℝ).smulRight v)=(1 : ℝ→L[ℝ]ℝ).smulRight w := by
    apply ContinuousLinearMap.ext
    intro r
    change A (r • v)=r • w
    rw [map_smul,hAv]
  exact hEq ▸ hT

/-- Exact honest translation along the native trajectory in any
fixed finite-dimensional real target direction on a common actual
signed-time window whose linear comparison stays in the core. -/
theorem actual_native_complete_flow_vector_moment_translation {a : F}
    (c : ContDiffBump a) (η : F)
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (μ : M→F) (hμ : ContMDiff IE IF ∞ μ)
    (hD : ∀ p, (mfderiv IE IF μ p) (V.atPoint p)=c (μ p) • η)
    (p : M) (T : ℝ) (hT : 0<T)
    (hCore : dist (μ p) a+T*‖η‖≤c.rIn)
    (t : ℝ) (ht : t∈Ioo (-T) T) :
    μ (P.eval (p,t))=μ p+t • η := by
  let Z := actual_native_moment_bump_direction_field c η
  let ℓ : ℝ→F := fun s => μ p+s • η
  have hl : IsMIntegralCurveOn (I:=IF) ℓ Z.atPoint (Ioo (-T) T) := by
    intro s hs
    have hsT : |s|≤T := abs_le.mpr ⟨hs.1.le,hs.2.le⟩
    have hSeg : dist (ℓ s) (μ p)=|s| *‖η‖ := by
      rw [dist_eq_norm]
      change ‖μ p+s • η-μ p‖=_
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
    have hCore' : ℓ s∈Metric.closedBall a c.rIn := by
      apply Metric.mem_closedBall.mpr
      calc
        dist (ℓ s) a≤dist (ℓ s) (μ p)+dist (μ p) a := dist_triangle _ _ _
        _≤dist (μ p) a+T*‖η‖ := by
          rw [hSeg,add_comm (dist (μ p) a)]
          exact add_le_add (mul_le_mul_of_nonneg_right hsT (norm_nonneg η)) le_rfl
        _≤c.rIn := hCore
    have hZ : (show F from Z.atPoint (ℓ s))=η := by
      change c (ℓ s) • η=η
      rw [c.one_of_mem_closedBall hCore',one_smul]
    let L : ℝ→L[ℝ]F := (1 : ℝ→L[ℝ]ℝ).smulRight η
    have hFD : HasFDerivAt ℓ L s := L.hasFDerivAt.const_add (μ p)
    have hEq : (1 : ℝ→L[ℝ]ℝ).smulRight (show F from Z.atPoint (ℓ s))=L :=
      congrArg (fun v : F => (1 : ℝ→L[ℝ]ℝ).smulRight v) hZ
    exact hEq.symm ▸ hFD.hasMFDerivAt.hasMFDerivWithinAt
  have hPath := IsMIntegralCurve.isMIntegralCurveOn
    (actual_native_complete_flow_vector_moment_curve c η V P μ hμ hD p) (Ioo (-T) T)
  have h0 : (0:ℝ)∈Ioo (-T) T := ⟨by linarith,hT⟩
  have hStart : μ (P.eval (p,0))=ℓ 0 := by rw [P.zero]; simp [ℓ]
  exact actual_native_flow_eq_on_interval Z (fun s => μ (P.eval (p,s))) ℓ
    (-T) T 0 h0 hPath hl hStart ht

#print axioms actual_native_moment_bump_direction_field
#print axioms actual_native_complete_flow_vector_moment_curve
#print axioms actual_native_complete_flow_vector_moment_translation
end CannasHarness.Smooth.Ch30BookCircle
