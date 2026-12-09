import CannasHarness.CodexAIGCChapter25GaugeMomentQuotient
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! §25.5, physical PDF169:b004–005: literal curvature equals dA for
abelian structure group, and the real-normalized circle base curvature
is invariant under the actual gauge action. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25GaugeAction Ch25InvariantWedge Ch25IntegratedWedge
open Ch17TopFormLinearity

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem connectionAdjointCLM_eq_id_of_comm (g : G) :
    adjointCLM (D := D) g = ContinuousLinearMap.id ℝ D := by
  unfold adjointCLM
  have h : (fun x : G => g * x * g⁻¹) = id := by
    funext x
    simp [mul_comm g x, mul_assoc]
  rw [h, mfderiv_id]
  rfl

theorem lieBracketAtUnit_eq_zero_of_comm (X Y : D) :
    lieBracketAtUnit (G := G) X Y = 0 := by
  rw [← connectionAdjointDifferential_eq_lieBracketAtUnit]
  unfold connectionAdjointDifferential
  rw [show (adjointCLM (D := D) : G → D →L[ℝ] D) =
    (fun _ : G => ContinuousLinearMap.id ℝ D) from funext connectionAdjointCLM_eq_id_of_comm]
  rw [mfderiv_const]
  rfl

theorem curvature_eq_exteriorDerivative_of_comm
    (ψ : SmoothAction D G E M) (A : ConnectionForms ψ) :
    curvatureMap ψ A = exteriorDerivative A.1 := by
  funext p
  have hs := connection_exteriorDerivative_eq_vertical_add_curvature ψ A p
  let V := connectionVerticalProjection ψ A p
  have hV : (exteriorDerivative A.1 p).compContinuousLinearMap V = 0 := by
    ext w
    let u : E := w 0
    let v : E := w 1
    have hw : (![u,v] : Fin 2 → E) = w := by
      funext i; fin_cases i <;> rfl
    rw [← hw]
    let ap : E →L[ℝ] D := A.1 p
    let k (X : D) : E := ψ.fundamental X p
    have hvec : (fun i : Fin 2 => V (![u,v] i)) = ![k (ap u),k (ap v)] := by
      funext i; fin_cases i <;> rfl
    change exteriorDerivative A.1 p (fun i => V (![u,v] i)) = 0
    rw [hvec]
    exact (exteriorDerivative_fundamental_pair_eq_lieBracketAtUnit ψ A p (ap u) (ap v)).trans
      (lieBracketAtUnit_eq_zero_of_comm (G := G) _ _)
  change exteriorDerivative A.1 p =
    (exteriorDerivative A.1 p).compContinuousLinearMap V + curvatureMap ψ A p at hs
  rw [hV,zero_add] at hs
  exact hs.symm

section RealNormalized

variable {H B : Type*} [CommGroup H] [TopologicalSpace H] [ChartedSpace ℝ H]
  [LieGroup 𝓘(ℝ,ℝ) ∞ H] [FiniteDimensional ℝ E]
  [TopologicalSpace B] [ChartedSpace SurfaceModel B] [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B]

def realConnectionPairing : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)

omit [LieGroup 𝓘(ℝ,ℝ) ∞ H] in
theorem realConnectionPairing_AdInvariant : IsAdInvariant (G := H) realConnectionPairing := by
  intro g x y
  change realConnectionPairing (adjointCLM (D := ℝ) g x) (adjointCLM (D := ℝ) g y) = _
  rw [connectionAdjointCLM_eq_id_of_comm, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply]

def realNormalizedConstantGaugeParameter (ψ : SmoothAction ℝ H E M) :
    SmoothGaugeParameter ψ :=
  ⟨fun _ => 1, contMDiff_const,
   fun g _ => by rw [connectionAdjointCLM_eq_id_of_comm, ContinuousLinearMap.id_apply]⟩

def realNormalizedCircleCurvatureBase
    (ψ : SmoothAction ℝ H E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) : SmoothForms (E := SurfaceModel) (M := B) 2 :=
  let ξ := realNormalizedConstantGaugeParameter ψ
  pairedCurvatureBaseForm ψ π hπ A realConnectionPairing realConnectionPairing_AdInvariant
    ξ.1 ξ.2.1 ξ.2.2

theorem realNormalizedCircleCurvatureBase_pullback
    (ψ : SmoothAction ℝ H E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) :
    Form.pullback (E := E) π (realNormalizedCircleCurvatureBase ψ π hπ A).1 =
      (exteriorDerivative A.1 : Form E M 2) := by
  let ξ := realNormalizedConstantGaugeParameter ψ
  have h := (pairedCurvature_descends_native ψ π hπ A realConnectionPairing
    realConnectionPairing_AdInvariant ξ.1 ξ.2.1 ξ.2.2).exists.choose_spec.2
  change Form.pullback (E := E) π (realNormalizedCircleCurvatureBase ψ π hπ A).1 =
    pairedLieTwoForm realConnectionPairing ξ.1 (curvatureMap ψ A) at h
  rw [h,curvature_eq_exteriorDerivative_of_comm]
  funext p; ext w
  change (1 : ℝ) * (exteriorDerivative A.1 p w) = exteriorDerivative A.1 p w
  exact one_mul _

theorem realNormalizedCircleCurvatureBase_gauge_invariant
    (ψ : SmoothAction ℝ H E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (f : GaugeTransformations ψ π) (A : ConnectionForms ψ) :
    realNormalizedCircleCurvatureBase ψ π hπ (f • A) =
      realNormalizedCircleCurvatureBase ψ π hπ A := by
  let ξ := realNormalizedConstantGaugeParameter ψ
  have h := pairedCurvatureBaseForm_gaugeAction ψ π hπ f A realConnectionPairing
    realConnectionPairing_AdInvariant ξ
  dsimp only at h
  have he : gaugeParameterPullback ψ π f ξ = ξ := Subtype.ext rfl
  rw [he] at h
  exact h

#print axioms connectionAdjointCLM_eq_id_of_comm
#print axioms curvature_eq_exteriorDerivative_of_comm
#print axioms realNormalizedCircleCurvatureBase_pullback
#print axioms realNormalizedCircleCurvatureBase_gauge_invariant
end RealNormalized

/-- The equality also specializes to Mathlib's actual circle, not
just to an abstract one-dimensional abelian group. -/
theorem nativeCircle_curvature_eq_exteriorDerivative
    (ψ : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle E M) (A : ConnectionForms ψ) :
    curvatureMap ψ A = exteriorDerivative A.1 :=
  curvature_eq_exteriorDerivative_of_comm ψ A

#print axioms nativeCircle_curvature_eq_exteriorDerivative

section LiteralCircle
variable {B : Type*} [FiniteDimensional ℝ E]
  [TopologicalSpace B] [ChartedSpace SurfaceModel B] [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B]

local notation "T" => EuclideanSpace ℝ (Fin 1)

def nativeCircleScalarCoordinate : T →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0

def nativeCircleScalarPairing : T →L[ℝ] T →L[ℝ] ℝ :=
  nativeCircleScalarCoordinate.smulRight nativeCircleScalarCoordinate

theorem nativeCircleScalarPairing_AdInvariant :
    IsAdInvariant (G := Circle) nativeCircleScalarPairing := by
  intro g x y
  change nativeCircleScalarPairing (adjointCLM (D := T) g x) (adjointCLM (D := T) g y) = _
  rw [connectionAdjointCLM_eq_id_of_comm, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply]

def nativeCircleConstantParameter (ψ : SmoothAction T Circle E M) :
    SmoothGaugeParameter ψ :=
  ⟨fun _ => EuclideanSpace.single 0 1, contMDiff_const,
    fun g _ => by rw [connectionAdjointCLM_eq_id_of_comm, ContinuousLinearMap.id_apply]⟩

def nativeCircleCurvatureBase
    (ψ : SmoothAction T Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) : SmoothForms (E := SurfaceModel) (M := B) 2 :=
  let ξ := nativeCircleConstantParameter ψ
  pairedCurvatureBaseForm ψ π hπ A nativeCircleScalarPairing nativeCircleScalarPairing_AdInvariant
    ξ.1 ξ.2.1 ξ.2.2

theorem nativeCircleCurvatureBase_pullback
    (ψ : SmoothAction T Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (A : ConnectionForms ψ) :
    Form.pullback (E := E) π (nativeCircleCurvatureBase ψ π hπ A).1 =
      (fun p => nativeCircleScalarCoordinate.compContinuousAlternatingMap (exteriorDerivative A.1 p)) := by
  let ξ := nativeCircleConstantParameter ψ
  have h := (pairedCurvature_descends_native ψ π hπ A nativeCircleScalarPairing
    nativeCircleScalarPairing_AdInvariant ξ.1 ξ.2.1 ξ.2.2).exists.choose_spec.2
  change Form.pullback (E := E) π (nativeCircleCurvatureBase ψ π hπ A).1 =
    pairedLieTwoForm nativeCircleScalarPairing ξ.1 (curvatureMap ψ A) at h
  rw [h,nativeCircle_curvature_eq_exteriorDerivative]
  funext p; ext w
  change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 •
      nativeCircleScalarCoordinate (exteriorDerivative A.1 p w) =
    nativeCircleScalarCoordinate (exteriorDerivative A.1 p w)
  simp

theorem nativeCircleCurvatureBase_gauge_invariant
    (ψ : SmoothAction T Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := SurfaceModel) ψ π)
    (f : GaugeTransformations ψ π) (A : ConnectionForms ψ) :
    nativeCircleCurvatureBase ψ π hπ (f • A) = nativeCircleCurvatureBase ψ π hπ A := by
  let ξ := nativeCircleConstantParameter ψ
  have h := pairedCurvatureBaseForm_gaugeAction ψ π hπ f A nativeCircleScalarPairing
    nativeCircleScalarPairing_AdInvariant ξ
  dsimp only at h
  have he : gaugeParameterPullback ψ π f ξ = ξ := Subtype.ext rfl
  rw [he] at h
  exact h

#print axioms nativeCircleCurvatureBase_pullback
#print axioms nativeCircleCurvatureBase_gauge_invariant
end LiteralCircle
end CannasHarness.Smooth.Ch25Curvature
