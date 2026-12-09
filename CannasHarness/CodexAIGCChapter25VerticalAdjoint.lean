import CannasHarness.CodexAIGCChapter25MixedVanishing
import CannasHarness.CodexAIGCChapter25LocalTestSmooth

/-! §25.2, physical PDF165:b005(a): identify the vertical exterior
derivative with the derivative of the actual adjoint representation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Differentiation of the native smooth Ad map at the identity, before
the separate comparison with the bracket of left invariant fields. -/
def connectionAdjointDifferential : D →L[ℝ] D →L[ℝ] D :=
  mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] D) (adjointCLM (D := D) : G → _) (1 : G)

theorem connectionAdjoint_curve_eval_hasDerivAt (X Y : D) :
    HasDerivAt (fun t : ℝ => adjointCLM (D := D) (unitVelocityCurve (G := G) X t) Y)
      (connectionAdjointDifferential (G := G) X Y) 0 := by
  let γ := unitVelocityCurve (G := G) X
  let ad : G → D →L[ℝ] D := adjointCLM (D := D)
  let ev : (D →L[ℝ] D) →L[ℝ] D := ContinuousLinearMap.apply ℝ D Y
  have hγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0 :=
    (unitVelocityCurve_smoothAt X).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] D) ad (γ 0) :=
    connectionAdjointCLM_contMDiff.mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ,D →L[ℝ] D) 𝓘(ℝ,D) ev ((ad ∘ γ) 0) :=
    ev.differentiableAt.mdifferentiableAt
  have hchain := mfderiv_comp 0 he (ha.comp 0 hγ)
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv (f := (ev : (D →L[ℝ] D) → D)),
    ev.fderiv, mfderiv_comp 0 ha hγ] at hchain
  let dAd (g : G) : D →L[ℝ] D →L[ℝ] D := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] D) ad g
  let dγ : ℝ →L[ℝ] D := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,D) γ 0
  have hval : fderiv ℝ (ev ∘ ad ∘ γ) 0 1 = ev (dAd (γ 0) (dγ 1)) :=
    DFunLike.congr_fun hchain (1 : ℝ)
  have hzero : γ 0 = 1 := unitVelocityCurve_zero X
  have hX : dγ 1 = X := unitVelocityCurve_derivative X
  rw [hzero,hX] at hval
  have hDiff := ((he.comp 0 (ha.comp 0 hγ)).differentiableAt).hasDerivAt
  change HasDerivAt (ev ∘ ad ∘ γ) (fderiv ℝ (ev ∘ ad ∘ γ) 0 1) 0 at hDiff
  rw [hval] at hDiff
  exact hDiff

theorem exteriorDerivative_fundamental_eq_adjointDifferential
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (p : M) (X : D) (v : E) :
    exteriorDerivative A.1 p ![ψ.fundamental X p,v] =
      connectionAdjointDifferential (G := G) X (A.1 p v) := by
  let e := chartAt E p
  let y := e p
  let de : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  have hp : p ∈ e.source := mem_chart_source E p
  have hy : y ∈ e.target := e.map_source hp
  have hl : e.symm y = p := e.left_inv hp
  have hi : di (de v) = v :=
    DFunLike.congr_fun (Ch15ChartNaturality.chartInverse_forwardDeriv p p hp) v
  have hf : fundamentalInChart ψ p y X = de (ψ.fundamental X p) := by
    let f (q : M) : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q
    change f (e.symm y) (fundamentalCLM ψ (e.symm y) X) = _
    rw [hl]
    rfl
  have hd := principalCartanFamily_pullback_hasDerivAt ψ A p X hy (de v)
  have hE := principalCartanFamily_pullback_eventuallyEq ψ A p X hy (de v)
  have hY : A.1 (e.symm y) (di (de v)) = A.1 p v := by rw [hi, hl]
  have hE' : (fun t : ℝ => A.1.inChart p (principalCartanFamily ψ p X (t,y))
      (fderiv ℝ (principalCartanFamily ψ p X) (t,y) (0,de v))) =ᶠ[𝓝 0]
      (fun t => adjointCLM (D := D) (unitVelocityCurve (G := G) X t) (A.1 p v)) := by
    filter_upwards [hE] with t ht
    change _ = adjointCLM (D := D) (unitVelocityCurve (G := G) X t)
      (A.1 (e.symm y) (di (de v))) at ht
    rw [hY] at ht
    exact ht
  have hder := (hd.congr_of_eventuallyEq hE'.symm).unique
    (connectionAdjoint_curve_eval_hasDerivAt (G := G) X (A.1 p v))
  rw [hf] at hder
  let C : E → E [⋀^Fin 1]→L[ℝ] D := lieFormInChart (lieOneAsForm A.1) p
  have hC : C = (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1)
      (A.1.inChart p q)) := funext (lieOneInChart_eval A.1 p)
  change extDerivWithin (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1)
      (A.1.inChart p q)) e.target y (fun i => de (![ψ.fundamental X p,v] i)) = _
  rw [← hC]
  have hargs : (fun i => de (![ψ.fundamental X p,v] i)) = ![de (ψ.fundamental X p),de v] := by
    funext i
    fin_cases i <;> rfl
  rw [hargs]
  simpa only [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds (e.open_target.mem_nhds hy)]
    using hder

theorem exteriorDerivative_fundamental_pair_eq_adjointDifferential
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) (p : M) (X Y : D) :
    exteriorDerivative A.1 p ![ψ.fundamental X p,ψ.fundamental Y p] =
      connectionAdjointDifferential (G := G) X Y := by
  rw [exteriorDerivative_fundamental_eq_adjointDifferential, A.2.vertical]

#print axioms exteriorDerivative_fundamental_eq_adjointDifferential
#print axioms connectionAdjoint_curve_eval_hasDerivAt
#print axioms exteriorDerivative_fundamental_pair_eq_adjointDifferential
end CannasHarness.Smooth.Ch25Curvature
