import CannasHarness.CodexAIGCChapter25GaugeIntegratedComparison
import CannasHarness.CodexAIGCChapter25GaugeIntegralInvariance

/-! §25.4, physical PDF167:b002–004: actual gauge covariance of the
paired curvature functional, including its base form before integration. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25GaugeAction Ch25InvariantWedge Ch25BasicDescent
  Ch25IntegratedWedge Ch17EuclideanStokes Ch17TopFormLinearity

variable {D G E M B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace SurfaceModel B] [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B]

/-- Genuine smooth adjoint-equivariant maps on the principal space. -/
def SmoothGaugeParameter (ψ : SmoothAction D G E M) :=
  {ξ : M → D // ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ ∧
    ∀ (g : G) (p : M), ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p)}

/-- Pullback on the actual smooth adjoint-equivariant gauge parameters. -/
def gaugeParameterPullback (ψ : SmoothAction D G E M) (π : M → B)
    (f : GaugeTransformations ψ π) (ξ : SmoothGaugeParameter ψ) : SmoothGaugeParameter ψ :=
  ⟨ξ.1 ∘ f.1, ξ.2.1.comp f.1.contMDiff, fun g p => by
    change ξ.1 (f.1 (ψ.action g p)) = adjointCLM (D := D) g (ξ.1 (f.1 p))
    rw [f.2.1]
    exact ξ.2.2 g _⟩

/-- The parameter transport is an actual equivalence; its inverse is
pullback by the inverse gauge diffeomorphism. -/
def gaugeParameterPullbackEquiv (ψ : SmoothAction D G E M) (π : M → B)
    (f : GaugeTransformations ψ π) : SmoothGaugeParameter ψ ≃ SmoothGaugeParameter ψ where
  toFun := gaugeParameterPullback ψ π f
  invFun := gaugeParameterPullback ψ π f⁻¹
  left_inv ξ := Subtype.ext (funext fun p => congrArg ξ.1 (f.1.apply_symm_apply p))
  right_inv ξ := Subtype.ext (funext fun p => congrArg ξ.1 (f.1.symm_apply_apply p))

/-- Left gauge action on the test parameters via inverse composition. -/
instance ch25GaugeParameterInverseCompositionAction (ψ : SmoothAction D G E M) (π : M → B) :
    MulAction (GaugeTransformations ψ π) (SmoothGaugeParameter ψ) where
  smul f ξ := gaugeParameterPullback ψ π f⁻¹ ξ
  one_smul ξ := by
    apply Subtype.ext
    funext p
    rfl
  mul_smul f g ξ := by
    apply Subtype.ext
    funext p
    change ξ.1 (((f*g)⁻¹).1 p) = ξ.1 ((g⁻¹).1 ((f⁻¹).1 p))
    rw [mul_inv_rev]
    rfl

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [FiniteDimensional ℝ E]
  [TopologicalSpace B] [ChartedSpace SurfaceModel B] [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B] in
theorem pairedCurvature_pullback_gauge
    (ψ : SmoothAction D G E M) (π : M → B) (f : GaugeTransformations ψ π)
    (A : ConnectionForms ψ) (κ : D →L[ℝ] D →L[ℝ] ℝ)
    (ξ : SmoothGaugeParameter ψ) :
    let A' : ConnectionForms ψ := ⟨pullback f.1 A.1, pullback_connection ψ π f A.2⟩
    let η := gaugeParameterPullback ψ π f⁻¹ ξ
    pairedLieTwoForm κ ξ.1 (curvatureMap ψ A') =
      Form.pullback (E := E) f.1 (pairedLieTwoForm κ η.1 (curvatureMap ψ A)) := by
  intro A' η
  funext p
  apply ContinuousAlternatingMap.ext
  intro w
  let df : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f.1 p
  change κ (ξ.1 p) (curvature ψ (pullback f.1 A.1) p w) =
    κ (η.1 (f.1 p)) (curvature ψ A.1 (f.1 p) (fun i => df (w i)))
  rw [curvature_pullback_gauge ψ π f A p]
  have he : η.1 (f.1 p) = ξ.1 p := congrArg ξ.1 (f.1.symm_apply_apply p)
  rw [he]
  rfl

/-- Gauge covariance at the actual descended base-form level; no
integration or choice of point representatives is involved. -/
theorem pairedCurvatureBaseForm_gaugeAction
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (f : GaugeTransformations ψ π) (A : ConnectionForms ψ)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : SmoothGaugeParameter ψ) :
    let η := gaugeParameterPullback ψ π f ξ
    pairedCurvatureBaseForm ψ π hπ (f • A) κ hκ ξ.1 ξ.2.1 ξ.2.2 =
      pairedCurvatureBaseForm ψ π hπ A κ hκ η.1 η.2.1 η.2.2 := by
  let η := gaugeParameterPullback ψ π f ξ
  let K := pairedCurvatureBaseForm ψ π hπ A κ hκ η.1 η.2.1 η.2.2
  let K' := pairedCurvatureBaseForm ψ π hπ (f • A) κ hκ ξ.1 ξ.2.1 ξ.2.2
  change K' = K
  apply Subtype.ext
  apply principalFormPullback_injective hπ 2
  have hK : Form.pullback (E := E) π K.1 = pairedLieTwoForm κ η.1 (curvatureMap ψ A) :=
    (pairedCurvature_descends_native ψ π hπ A κ hκ η.1 η.2.1 η.2.2).exists.choose_spec.2
  have hK' : Form.pullback (E := E) π K'.1 = pairedLieTwoForm κ ξ.1 (curvatureMap ψ (f • A)) :=
    (pairedCurvature_descends_native ψ π hπ (f • A) κ hκ ξ.1 ξ.2.1 ξ.2.2).exists.choose_spec.2
  rw [hK']
  have hp := pairedCurvature_pullback_gauge ψ π f⁻¹ A κ ξ
  dsimp only at hp
  rw [inv_inv] at hp
  have hnat : pairedLieTwoForm κ ξ.1 (curvatureMap ψ (f • A)) =
      Form.pullback (E := E) (f⁻¹).1 (pairedLieTwoForm κ η.1 (curvatureMap ψ A)) := hp
  rw [hnat, ← hK]
  have hπf : π ∘ (f⁻¹).1 = π := funext (f⁻¹).2.2
  rw [← ch24_formPullback_comp ((f⁻¹).1.contMDiff.mdifferentiable (by simp))
    (hπ.projection_smooth.mdifferentiable (by simp)), hπf]

variable [T2Space B] [CompactSpace B]

/-- The actual compact, integrated curvature functional transforms by
pullback on the test parameter (the inverse of its left action). -/
theorem pairedCurvatureIntegral_gaugeAction
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (f : GaugeTransformations ψ π) (A : ConnectionForms ψ)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : SmoothGaugeParameter ψ) :
    let I := compactTopIntegralLinear (M := B) (volume : Measure SurfaceModel) (l2Frame 1)
    let η := gaugeParameterPullback ψ π f ξ
    I (pairedCurvatureBaseForm ψ π hπ (f • A) κ hκ ξ.1 ξ.2.1 ξ.2.2) =
      I (pairedCurvatureBaseForm ψ π hπ A κ hκ η.1 η.2.1 η.2.2) := by
  intro I η
  exact congrArg I (pairedCurvatureBaseForm_gaugeAction ψ π hπ f A κ hκ ξ)

#print axioms ch25GaugeParameterInverseCompositionAction
#print axioms gaugeParameterPullbackEquiv
#print axioms pairedCurvature_pullback_gauge
#print axioms pairedCurvatureBaseForm_gaugeAction
#print axioms pairedCurvatureIntegral_gaugeAction
end CannasHarness.Smooth.Ch25Curvature
