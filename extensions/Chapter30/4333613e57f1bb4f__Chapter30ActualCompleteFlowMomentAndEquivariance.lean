import CannasHarness.Chapter30ActualCompactlySupportedCompleteFlow
import CannasHarness.Chapter30NativeGroupPullbackCovariance
import Mathlib.Geometry.Manifold.BumpFunction

/-! Exact equivariance and original scalar moment clock for a genuine
continuous complete native flow. Group action intertwining and moment
translation are derived from the actual original ODE via uniqueness.
No joint smoothness of the complete flow is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17500000

noncomputable section
open Set Function Filter Topology Metric Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

section Action
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]

/-- A true equivariant field yields an actual equivariant complete
flow, without requiring joint smoothness of that complete flow. -/
theorem actual_native_complete_flow_equivariant
    (ψ : SmoothAction D G E M) (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (hV : ∀ g p, (show E from V.atPoint (ψ.action g p)) =
      (show E →L[ℝ] E from mfderiv IE IE (ψ.action g) p) (V.atPoint p))
    (g : G) (p : M) (t : ℝ) :
    P.eval (ψ.action g p,t)=ψ.action g (P.eval (p,t)) := by
  let γ : ℝ → M := fun t => ψ.action g (P.eval (p,t))
  let η : ℝ → M := fun t => P.eval (ψ.action g p,t)
  have hγ : IsMIntegralCurve (I:=IE) γ V.atPoint := by
    intro s
    let x := P.eval (p,s)
    let A : E →L[ℝ] E := mfderiv IE IE (ψ.action g) x
    let v : E := V.atPoint x
    let z : E := V.atPoint (ψ.action g x)
    have hAz : A v=z := (hV g x).symm
    have hC : HasMFDerivAt IR IE γ s (A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :=
      ((native_actual_action_element_smooth ψ g).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
        (P.derivative p s)
    have hEq : A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)=(1 : ℝ →L[ℝ] ℝ).smulRight z := by
      apply ContinuousLinearMap.ext
      intro r
      change A (r • v)=r • z
      rw [map_smul,hAz]
    exact hEq ▸ hC
  have hη : IsMIntegralCurve (I:=IE) η V.atPoint := P.derivative (ψ.action g p)
  have h0 : η 0=γ 0 := by dsimp [η,γ]; rw [P.zero,P.zero]
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (t₀ := 0) (native_field_contMDiff_one V) hη hγ h0) t
end Action

/-- The actual scalar bump as a bundled native smooth vector field. -/
def nativeMomentBumpScalarField (c : ContDiffBump (0:ℝ)) : SmoothVectorField ℝ ℝ := by
  let J : ℝ → ModelProd ℝ ℝ := fun x => (x,c x)
  have hJ : ContMDiff IR (IR).tangent ∞ J := by
    change ContMDiff IR ((IR).prod IR) ∞ J
    rw [← modelWithCornersSelf_prod]
    exact (contDiff_id.prodMk c.contDiff).contMDiff
  have hS : ContMDiff (IR).tangent (IR).tangent ∞
      ((tangentBundleModelSpaceHomeomorph IR).symm : ModelProd ℝ ℝ → TangentBundle IR ℝ) :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm
  exact ⟨fun x => c x,hS.comp hJ⟩

omit [T2Space M] in
/-- The original moment along the actual complete trajectory solves
its genuine scalar bump ODE on every real time, not just as a
formal derivative at time zero. -/
theorem actual_native_complete_flow_moment_scalar_curve
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ) (c : ContDiffBump (0:ℝ))
    (hD : ∀ p, (show E →L[ℝ] ℝ from mfderiv IE IR μ p) (V.atPoint p)=c (μ p))
    (p : M) :
    IsMIntegralCurve (I:=IR) (fun t => μ (P.eval (p,t))) (nativeMomentBumpScalarField c).atPoint := by
  intro t
  let x := P.eval (p,t)
  let A : E →L[ℝ] ℝ := mfderiv IE IR μ x
  let v : E := V.atPoint x
  have hAv : A v=c (μ x) := hD x
  have hT : HasMFDerivAt IR IR (fun s => μ (P.eval (p,s))) t
      (A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :=
    (hμ.mdifferentiableAt (by simp)).hasMFDerivAt.comp t (P.derivative p t)
  have hEq : A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)=
      (1 : ℝ →L[ℝ] ℝ).smulRight (c (μ x)) := by
    apply ContinuousLinearMap.ext
    intro r
    change A (r • v)=r • c (μ x)
    rw [map_smul,hAv]
  exact hEq ▸ hT

omit [T2Space M] in
/-- On a true positive-width band and a uniform signed time interval,
the original moment is translated exactly. Use the preceding actual
scalar ODE and its true solution on the region where the bump is one. -/
theorem actual_native_complete_flow_moment_translation
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (μ : M → ℝ) (hμ : ContMDiff IE IR ∞ μ) (c : ContDiffBump (0:ℝ))
    (hD : ∀ p, (show E →L[ℝ] ℝ from mfderiv IE IR μ p) (V.atPoint p)=c (μ p))
    (δ : ℝ) (hδ : 0<δ) (hδc : 2*δ<c.rIn)
    (p : M) (hp : μ p∈Ioo (-δ) δ) (t : ℝ) (ht : t∈Ioo (-δ) δ) :
    μ (P.eval (p,t))=μ p+t := by
  let Z := nativeMomentBumpScalarField c
  let ℓ : ℝ → ℝ := fun s => μ p+s
  have hℓ : IsMIntegralCurveOn (I:=IR) ℓ Z.atPoint (Ioo (-δ) δ) := by
    intro s hs
    have hBound : ℓ s ∈ Metric.closedBall (0:ℝ) c.rIn := by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
      have hpδ : |μ p|<δ := abs_lt.mpr hp
      have hsδ : |s|<δ := abs_lt.mpr hs
      have hsum := abs_add_le (μ p) s
      dsimp [ℓ]
      linarith
    have hOne : (show ℝ from Z.atPoint (ℓ s))=(1:ℝ) := c.one_of_mem_closedBall hBound
    have hId : (1 : ℝ →L[ℝ] ℝ).smulRight (1:ℝ) = ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro r
      change r*1=r
      exact mul_one r
    have he : (1 : ℝ →L[ℝ] ℝ).smulRight (show ℝ from Z.atPoint (ℓ s)) =
        ContinuousLinearMap.id ℝ ℝ :=
      (congrArg (fun a : ℝ => (1 : ℝ →L[ℝ] ℝ).smulRight a) hOne).trans hId
    have hF : HasFDerivAt ℓ (ContinuousLinearMap.id ℝ ℝ) s :=
      (hasFDerivAt_id s).const_add (μ p)
    exact he.symm ▸ hF.hasMFDerivAt.hasMFDerivWithinAt
  have hμCurve := IsMIntegralCurve.isMIntegralCurveOn
    (actual_native_complete_flow_moment_scalar_curve V P μ hμ c hD p) (Ioo (-δ) δ)
  have h0 : (0:ℝ)∈Ioo (-δ) δ := ⟨by linarith,hδ⟩
  have hz : μ (P.eval (p,0))=ℓ 0 := by rw [P.zero]; simp [ℓ]
  exact actual_native_flow_eq_on_interval Z (fun s => μ (P.eval (p,s))) ℓ
    (-δ) δ 0 h0 hμCurve hℓ hz ht

#print axioms actual_native_complete_flow_equivariant
#print axioms actual_native_complete_flow_moment_scalar_curve
#print axioms actual_native_complete_flow_moment_translation
end CannasHarness.Smooth.Ch30ActualCircleCoupling
