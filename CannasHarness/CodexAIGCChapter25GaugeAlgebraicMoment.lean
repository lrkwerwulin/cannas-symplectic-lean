import CannasHarness.CodexAIGCChapter25GaugeCurvatureEquivariance

/-! §25.4, physical PDF167:b002–004: the curvature moment functional
in the actual algebraic dual of the smooth equivariant parameter space. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25GaugeAction Ch25InvariantWedge Ch25BasicDescent
  Ch25IntegratedWedge Ch17EuclideanStokes Ch17TopFormLinearity Ch17HodgeOverlap

variable {D G E M B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace SurfaceModel B] [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B]

/-- The actual vector subspace of smooth adjoint-equivariant maps. -/
def smoothGaugeParameterSubmodule (ψ : SmoothAction D G E M) : Submodule ℝ (M → D) where
  carrier := {ξ | ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ ξ ∧
    ∀ (g : G) (p : M), ξ (ψ.action g p) = adjointCLM (D := D) g (ξ p)}
  zero_mem' := ⟨contMDiff_const, fun _ _ => (map_zero _).symm⟩
  add_mem' := by
    intro x y hx hy
    change ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ (fun p => x p + y p) ∧ _
    refine ⟨hx.1.add hy.1, ?_⟩
    intro g p
    change x (ψ.action g p) + y (ψ.action g p) = adjointCLM (D := D) g (x p + y p)
    rw [hx.2,hy.2,map_add]
  smul_mem' := by
    intro r x hx
    refine ⟨?_, ?_⟩
    · let L : D →L[ℝ] D := r • ContinuousLinearMap.id ℝ D
      exact L.contDiff.contMDiff.comp hx.1
    · intro g p
      change r • x (ψ.action g p) = adjointCLM (D := D) g (r • x p)
      rw [hx.2,map_smul]

abbrev GaugeParameterModule (ψ : SmoothAction D G E M) :=
  ↥(smoothGaugeParameterSubmodule ψ)

def gaugeParameterToSmooth (ψ : SmoothAction D G E M) (ξ : GaugeParameterModule ψ) :
    SmoothGaugeParameter ψ := ⟨ξ.1,ξ.2⟩

/-- The true invertible gauge pullback, linear on the parameter space. -/
def gaugeParameterLinearPullback (ψ : SmoothAction D G E M) (π : M → B)
    (f : GaugeTransformations ψ π) : GaugeParameterModule ψ ≃ₗ[ℝ] GaugeParameterModule ψ := by
  let e := gaugeParameterPullbackEquiv ψ π f
  refine
    { toFun := fun ξ => ⟨(e (gaugeParameterToSmooth ψ ξ)).1, (e (gaugeParameterToSmooth ψ ξ)).2⟩
      invFun := fun ξ => ⟨(e.symm (gaugeParameterToSmooth ψ ξ)).1, (e.symm (gaugeParameterToSmooth ψ ξ)).2⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro ξ η
    exact Subtype.ext rfl
  · intro r ξ
    exact Subtype.ext rfl
  · intro ξ
    exact Subtype.ext (congrArg (fun z : SmoothGaugeParameter ψ => z.1)
      (e.left_inv (gaugeParameterToSmooth ψ ξ)))
  · intro ξ
    exact Subtype.ext (congrArg (fun z : SmoothGaugeParameter ψ => z.1)
      (e.right_inv (gaugeParameterToSmooth ψ ξ)))

private def smoothParameterBaseForm
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : GaugeParameterModule ψ) : SmoothForms (E := SurfaceModel) (M := B) 2 :=
  let η := gaugeParameterToSmooth ψ ξ
  pairedCurvatureBaseForm ψ π hπ A κ hκ η.1 η.2.1 η.2.2

private theorem smoothParameterBaseForm_pullback
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : GaugeParameterModule ψ) :
    Form.pullback (E := E) π (smoothParameterBaseForm ψ π hπ A κ hκ ξ).1 =
      pairedLieTwoForm κ ξ.1 (curvatureMap ψ A) :=
  (pairedCurvature_descends_native ψ π hπ A κ hκ ξ.1 ξ.2.1 ξ.2.2).exists.choose_spec.2

def smoothParameterCurvatureBaseLinear
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ) :
    GaugeParameterModule ψ →ₗ[ℝ] SmoothForms (E := SurfaceModel) (M := B) 2 := by
  let K := smoothParameterBaseForm ψ π hπ A κ hκ
  let C := curvatureMap ψ A
  refine {toFun := K, map_add' := ?_, map_smul' := ?_}
  · intro ξ η
    apply Subtype.ext
    apply principalFormPullback_injective hπ 2
    have he : Form.pullback (E := E) π (K (ξ+η)).1 =
        pairedLieTwoForm κ (ξ.1+η.1) C :=
      smoothParameterBaseForm_pullback ψ π hπ A κ hκ (ξ+η)
    change _ = Form.pullback (E := E) π (K ξ).1 + Form.pullback (E := E) π (K η).1
    rw [he, smoothParameterBaseForm_pullback, smoothParameterBaseForm_pullback]
    funext p; ext w
    change κ (ξ.1 p + η.1 p) (C p w) = κ (ξ.1 p) (C p w) + κ (η.1 p) (C p w)
    rw [map_add]
    rfl
  · intro r ξ
    apply Subtype.ext
    apply principalFormPullback_injective hπ 2
    have he : Form.pullback (E := E) π (K (r • ξ)).1 =
        pairedLieTwoForm κ (r • ξ.1) C :=
      smoothParameterBaseForm_pullback ψ π hπ A κ hκ (r • ξ)
    change _ = r • Form.pullback (E := E) π (K ξ).1
    rw [he, smoothParameterBaseForm_pullback]
    funext p; ext w
    change κ (r • ξ.1 p) (C p w) = r • κ (ξ.1 p) (C p w)
    rw [map_smul]
    rfl

variable [T2Space B] [CompactSpace B]

/-- Gauge curvature as a functional in the algebraic dual, not the
topological dual of an infinite-dimensional manifold model. -/
def gaugeCurvatureAlgebraicMoment
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ) :
    Module.Dual ℝ (GaugeParameterModule ψ) :=
  (compactTopIntegralLinear (volume : Measure SurfaceModel) (l2Frame 1)).comp
    (smoothParameterCurvatureBaseLinear ψ π hπ A κ hκ)

theorem gaugeCurvatureAlgebraicMoment_equivariant
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (f : GaugeTransformations ψ π) (A : ConnectionForms ψ)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ) :
    gaugeCurvatureAlgebraicMoment ψ π hπ (f • A) κ hκ =
      (gaugeCurvatureAlgebraicMoment ψ π hπ A κ hκ).comp
        (gaugeParameterLinearPullback ψ π f).toLinearMap := by
  ext ξ
  exact pairedCurvatureIntegral_gaugeAction ψ π hπ f A κ hκ (gaugeParameterToSmooth ψ ξ)

theorem gaugeCurvatureAlgebraicMoment_derivative_eval
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction D G E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hκ : IsAdInvariant (G := G) κ)
    (ξ : GaugeParameterModule ψ) :
    let η := gaugeParameterToSmooth ψ ξ
    let hn := hasPairedWedgeDescent_native ψ π hπ κ hκ
    let δ := gaugeParameterCovariantDifferenceForm ψ A η.1 η.2.1 η.2.2
    HasDerivAt
      (fun t : ℝ => gaugeCurvatureAlgebraicMoment ψ π hπ (curvatureConnectionLine ψ A a t) κ hκ ξ)
      (variationIntegral ho hn (-δ) a) 0 :=
  pairedCurvatureIntegral_hasDerivAt_signedGaugeDirection ho ψ π hπ A a κ hκ
    ξ.1 ξ.2.1 ξ.2.2

#print axioms gaugeParameterLinearPullback
#print axioms smoothParameterCurvatureBaseLinear
#print axioms gaugeCurvatureAlgebraicMoment_equivariant
#print axioms gaugeCurvatureAlgebraicMoment_derivative_eval
end CannasHarness.Smooth.Ch25Curvature
