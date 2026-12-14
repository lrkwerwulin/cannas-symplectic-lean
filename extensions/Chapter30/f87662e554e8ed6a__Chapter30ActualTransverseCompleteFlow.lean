import CannasHarness.Chapter30ActualTransverseHaarSection
import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow

/-! The clock is proved by true scalar ODE uniqueness after composing
the constructed global complete flow with the original scalar moment.
This does not assume that the trajectory stays in the regular band. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3150000
noncomputable section
open Set Function Filter Topology Manifold Bundle Metric
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualTransverseTube
open Ch27NativeCompactFlow Ch30ActualCircleCoupling Ch27HW21InvariantMetric
open CannasHarness.Chapter29StandardCircleProductManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR

omit [T2Space M] in
/-- If the true scalar derivative of the field is a function of the
physical clock alone, the true scalar image of every ambient trajectory
solves that very scalar ODE at every time. -/
theorem actual_tube_project_complete_flow_scalar_curve
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (f : M→ℝ) (hf : ContMDiff IE IR ∞ f) (χ : ℝ→ℝ)
    (hV : ∀ x, actualTubeScalarDerivative (E:=E) f x (V.atPoint x)=χ (f x)) (x : M) :
    IsMIntegralCurve (I:=IR) (fun t=>f (P.eval (x,t))) χ := by
  intro t
  let γ : ℝ→M := fun s=>P.eval (x,s)
  let d : E→L[ℝ]ℝ := actualTubeScalarDerivative (E:=E) f (γ t)
  have hF : HasMFDerivAt IE IR f (γ t) d := (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have hD := hF.comp t (P.derivative x t)
  have he : d.comp ((1:ℝ→L[ℝ]ℝ).smulRight (V.atPoint (γ t))) =
      (1:ℝ→L[ℝ]ℝ).smulRight (χ (f (γ t))) := by
    apply ContinuousLinearMap.ext
    intro u
    change d (u • V.atPoint (γ t))=u • χ (f (γ t))
    rw [map_smul,show d (V.atPoint (γ t))=χ (f (γ t)) from hV (γ t)]
  exact hD.congr_mfderiv he

omit [T2Space M] in
/-- A trajectory whose affine clock endpoints lie in the unit plateau
has the exact clock throughout that signed interval. The proof compares
two scalar ODE solutions; no ambient staying premise is used. -/
theorem actual_tube_complete_flow_clock_translation
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (f : M→ℝ) (hf : ContMDiff IE IR ∞ f) (χ : ContDiffBump (0:ℝ))
    (hV : ∀ x, actualTubeScalarDerivative (E:=E) f x (V.atPoint x)=χ (f x))
    (x : M) (t : ℝ) (hx : f x∈Ioo (-χ.rIn) χ.rIn)
    (ht : f x+t∈Ioo (-χ.rIn) χ.rIn) :
    f (P.eval (x,t))=f x+t := by
  let a := -χ.rIn-f x
  let b := χ.rIn-f x
  let l (u : ℝ) := f x+u
  have h0 : (0:ℝ)∈Ioo a b := ⟨by dsimp [a]; linarith [hx.1],by dsimp [b]; linarith [hx.2]⟩
  have hT : t∈Ioo a b := ⟨by dsimp [a]; linarith [ht.1],by dsimp [b]; linarith [ht.2]⟩
  have hχ : ContMDiff IR (IR).tangent 1
      (fun y : ℝ=>(⟨y,χ y⟩:TangentBundle IR ℝ)) := by
    intro y
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mpr χ.contDiffAt
  have hL : IsMIntegralCurveOn (I:=IR) l χ (Ioo a b) := by
    intro u hu
    have h1 : χ (l u)=1 := by
      apply χ.one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
      change -χ.rIn≤f x+u ∧ f x+u≤χ.rIn
      exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
    rw [h1]
    have hD : HasMFDerivAt IR IR l u (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_const (f x) u).add (hasFDerivAt_id u) |>.congr_fderiv (by simp)).hasMFDerivAt
    exact (hD.congr_mfderiv (ContinuousLinearMap.ext (fun v=>by change v=v*1; exact (mul_one v).symm))).hasMFDerivWithinAt
  have hG := (actual_tube_project_complete_flow_scalar_curve V P f hf χ hV x).isMIntegralCurveOn (Ioo a b)
  have hZ : f (P.eval (x,0))=l 0 := by simp [P.zero,l]
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0 hχ hG hL hZ hT

variable {K : Type} [Fintype K]
local notation "T" => (K→Circle)
local notation "D" => CircleProductModel K
local notation "IT" => 𝓘(ℝ,D)
local instance actualTubeFlowStockCharts : ChartedSpace D T := standardCircleProductChartedSpace K

/-- Full real-time equivariance follows from uniqueness of the native
ambient ODE after applying the actual original derivative of the action. -/
theorem actual_tube_native_complete_flow_equivariant (ψ : SmoothAction D T E M)
    (V : SmoothVectorField E M) (P : ActualNativeCompleteFlow V)
    (hV : ∀ (g : T) (x : M), actualTubeActionDerivative ψ g x (V.atPoint x)=V.atPoint (ψ.action g x))
    (g : T) (x : M) (t : ℝ) :
    P.eval (ψ.action g x,t)=ψ.action g (P.eval (x,t)) := by
  let γ (s : ℝ) := P.eval (ψ.action g x,s)
  let η (s : ℝ) := ψ.action g (P.eval (x,s))
  have hγ : IsMIntegralCurve (I:=IE) γ V.atPoint := P.derivative _
  have hη : IsMIntegralCurve (I:=IE) η V.atPoint := by
    intro s
    let p := P.eval (x,s)
    let d : E→L[ℝ]E := actualTubeActionDerivative ψ g p
    have hd : HasMFDerivAt IE IE (ψ.action g) p d :=
      ((hw21ActionElement_smooth ψ g).mdifferentiableAt (by simp)).hasMFDerivAt
    have h := hd.comp s (P.derivative x s)
    have he : d.comp ((1:ℝ→L[ℝ]ℝ).smulRight (V.atPoint p)) =
        (1:ℝ→L[ℝ]ℝ).smulRight (V.atPoint (ψ.action g p)) := by
      apply ContinuousLinearMap.ext
      intro u
      change d (u • V.atPoint p)=u • V.atPoint (ψ.action g p)
      rw [map_smul,show d (V.atPoint p)=V.atPoint (ψ.action g p) from hV g p]
    exact h.congr_mfderiv he
  have h0 : γ 0=η 0 := by simp [γ,η,P.zero]
  exact congrFun
    (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
      (V.smooth.of_le (by simp)) hγ hη h0) t

/-- Genuine invariant cutoff field plus its actual smooth complete
flow; the field supports the formal clock derivation above. -/
structure ActualTubeStockCompleteFlow (ψ : SmoothAction D T E M) (f : M→ℝ) where
  bump : ContDiffBump (0:ℝ)
  radius : ℝ
  shoulder : bump.rOut<radius
  field : SmoothVectorField E M
  flow : ActualNativeCompleteFlow field
  smooth : ContMDiff IP IE ∞ flow.eval
  scalarODE : ∀ x,actualTubeScalarDerivative (E:=E) f x (field.atPoint x)=bump (f x)
  supported : ∀ x, f x∉Metric.closedBall (0:ℝ) radius→field.atPoint x=0
  regular : ∀ x, f x∈Metric.closedBall (0:ℝ) radius→Surjective (actualTubeScalarDerivative (E:=E) f x)
  equivariantField : ∀ (g : T) (x : M),
    actualTubeActionDerivative ψ g x (field.atPoint x)=field.atPoint (ψ.action g x)
  equivariantFlow : ∀ (g : T) (x : M) (t : ℝ),flow.eval (ψ.action g x,t)=ψ.action g (flow.eval (x,t))

variable [FiniteDimensional ℝ E] [SigmaCompactSpace M]

/-- Any true proper invariant physical clock, regular on its zero
level, supplies the actual cutoff field and its smooth maximal flow. -/
theorem exists_actual_native_proper_transverse_complete_flow
    (ψ : SmoothAction D T E M) (f : M→ℝ)
    (hf : ContMDiff IE IR ∞ f) (hP : IsProperMap f) (hInv : ∀ g x,f (ψ.action g x)=f x)
    (hR : ∀ p : f ⁻¹' {(0:ℝ)},Surjective (actualTubeScalarDerivative (E:=E) f p.val)) :
    Nonempty (ActualTubeStockCompleteFlow ψ f) := by
  obtain ⟨χ,r,hr,V,hV,hS,hR'⟩ := exists_actual_tube_proper_compact_transverse_section f hf hP hR
  let Y := actualTubeHaarField ψ V
  obtain ⟨hY,hY'⟩ := actual_tube_haar_preserves_compact_normalizer ψ f hf hInv χ r V hV hS
  let K₀ := f ⁻¹' Metric.closedBall (0:ℝ) r
  have hK : IsCompact K₀ := hP.isCompact_preimage (isCompact_closedBall (0:ℝ) r)
  have hs : closure {p | Y.atPoint p≠0}⊆K₀ := by
    refine closure_minimal (fun p hp=>?_ ) hK.isClosed
    exact by_contra (fun h=>hp (hY' p h))
  have hC := hK.of_isClosed_subset isClosed_closure hs
  obtain ⟨P,hP'⟩ := actual_native_smooth_compactly_supported_complete_flow Y hC
  have he := actual_tube_haar_field_equivariant ψ V
  exact ⟨⟨χ,r,hr,Y,P,hP',hY,hY',hR',he,
    actual_tube_native_complete_flow_equivariant ψ Y P he⟩⟩

#print axioms actual_tube_project_complete_flow_scalar_curve
#print axioms actual_tube_complete_flow_clock_translation
#print axioms actual_tube_native_complete_flow_equivariant
#print axioms exists_actual_native_proper_transverse_complete_flow
end CannasHarness.Smooth.Ch30ActualTransverseTube
