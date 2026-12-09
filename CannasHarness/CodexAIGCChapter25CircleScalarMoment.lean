import CannasHarness.CodexAIGCChapter25CircleAnglePath

/-! §25.5, PDF169:b002–009: the actual radian-normalized scalar
circle curvature, its weighted integral, and its derivative paired
with the genuine circle gauge path. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open MeasureTheory
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25InvariantWedge Ch25IntegratedWedge Ch25BasicDescent
  Ch27CP1Moment Ch17EuclideanStokes Ch17HodgeOverlap Ch17TopFormLinearity
  Ch17TopFormPartition Ch17CompactTopIntegral

local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "J" => 𝓡 1
local notation "R" => 𝓘(ℝ,ℝ)
local notation "X" => SurfaceModel

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace X B] [IsManifold 𝓘(ℝ,X) ∞ B]

def circleRadianPairing : C →L[ℝ] C →L[ℝ] ℝ :=
  unitAngularCovector.smulRight unitAngularCovector

theorem circleRadianPairing_AdInvariant :
    IsAdInvariant (G := Circle) circleRadianPairing := by
  intro g x y
  change circleRadianPairing (adjointCLM (D := C) g x) (adjointCLM (D := C) g y) = _
  rw [connectionAdjointCLM_eq_id_of_comm, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply]

def circleRadianGaugeParameter (ψ : SmoothAction C Circle E M)
    (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,X) R ∞ θ) : GaugeParameterModule ψ := by
  let L : ℝ →L[ℝ] C := (ContinuousLinearMap.id ℝ ℝ).smulRight cp1CircleGenerator
  refine ⟨L ∘ θ ∘ π, L.contDiff.contMDiff.comp (hθ.comp hπ.projection_smooth), ?_⟩
  intro g p
  have hg : π (ψ.action g p) = π p := by
    have h : ψ.action g p ∈ ψ.orbit p := ⟨g,rfl⟩
    rw [← hπ.fibers] at h
    exact h
  change L (θ (π (ψ.action g p))) = adjointCLM (D := C) g (L (θ (π p)))
  rw [hg,connectionAdjointCLM_eq_id_of_comm,ContinuousLinearMap.id_apply]

def circleAngularCurvatureBase
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) : SmoothForms (E := X) (M := B) 2 :=
  smoothParameterCurvatureBaseLinear ψ π hπ A circleRadianPairing circleRadianPairing_AdInvariant
    (circleRadianGaugeParameter ψ π hπ (fun _ => 1) contMDiff_const)

theorem circleAngularCurvatureBase_pullback
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) :
    Form.pullback (E := E) π (circleAngularCurvatureBase ψ π hπ A).1 =
      (fun p => unitAngularCovector.compContinuousAlternatingMap (exteriorDerivative A.1 p)) := by
  let ξ := circleRadianGaugeParameter ψ π hπ (fun _ => 1) contMDiff_const
  have hp := (pairedCurvature_descends_native ψ π hπ A circleRadianPairing
    circleRadianPairing_AdInvariant ξ.1 ξ.2.1 ξ.2.2).exists.choose_spec.2
  change Form.pullback (E := E) π (circleAngularCurvatureBase ψ π hπ A).1 =
    pairedLieTwoForm circleRadianPairing ξ.1 (curvatureMap ψ A) at hp
  rw [hp,nativeCircle_curvature_eq_exteriorDerivative]
  funext p; ext w
  change unitAngularCovector ((1 : ℝ) • cp1CircleGenerator) •
      unitAngularCovector (exteriorDerivative A.1 p w) =
    unitAngularCovector (exteriorDerivative A.1 p w)
  rw [one_smul,unitAngularCovector_apply_generator,one_smul]

theorem circleRadianParameter_baseForm_eq_weight
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,X) R ∞ θ) :
    let ξ := circleRadianGaugeParameter ψ π hπ θ hθ
    (smoothParameterCurvatureBaseLinear ψ π hπ A circleRadianPairing circleRadianPairing_AdInvariant ξ).1 =
      weightForm θ (circleAngularCurvatureBase ψ π hπ A).1 := by
  let one := circleRadianGaugeParameter ψ π hπ (fun _ => 1) contMDiff_const
  let ξ := circleRadianGaugeParameter ψ π hπ θ hθ
  have he : weightedGaugeParameter ψ π hπ θ hθ one = ξ := by
    apply Subtype.ext
    funext p
    change θ (π p) • ((1 : ℝ) • cp1CircleGenerator) = θ (π p) • cp1CircleGenerator
    rw [one_smul]
  have h := smoothParameterCurvatureBaseLinear_weight ψ π hπ A circleRadianPairing
    circleRadianPairing_AdInvariant θ hθ one
  rw [he] at h
  exact h

variable [T2Space B] [CompactSpace B]

def circleScalarCurvatureMoment
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) (θ : B → ℝ) : ℝ :=
  compactTopIntegral (volume : Measure X) (l2Frame 1)
    (weightForm θ (circleAngularCurvatureBase ψ π hπ A).1)

theorem circleScalarCurvatureMoment_eq_algebraicEval
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,X) R ∞ θ) :
    circleScalarCurvatureMoment ψ π hπ A θ =
      gaugeCurvatureAlgebraicMoment ψ π hπ A circleRadianPairing circleRadianPairing_AdInvariant
        (circleRadianGaugeParameter ψ π hπ θ hθ) := by
  change compactTopIntegral (volume : Measure X) (l2Frame 1)
      (weightForm θ (circleAngularCurvatureBase ψ π hπ A).1) =
    compactTopIntegral (volume : Measure X) (l2Frame 1)
      (smoothParameterCurvatureBaseLinear ψ π hπ A circleRadianPairing circleRadianPairing_AdInvariant
        (circleRadianGaugeParameter ψ π hπ θ hθ)).1
  rw [circleRadianParameter_baseForm_eq_weight]

#print axioms circleAngularCurvatureBase_pullback
#print axioms circleRadianParameter_baseForm_eq_weight
#print axioms circleScalarCurvatureMoment_eq_algebraicEval

/-- Native infinitesimal generator of the actual radian circle path at A,
in the verified affine tangent model. -/
def circleRadianGaugeGenerator
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,X) R ∞ θ) :
    differenceForms ψ :=
  let ξ := circleRadianGaugeParameter ψ π hπ θ hθ
  Neg.neg (gaugeParameterCovariantDifferenceForm ψ A ξ.1 ξ.2.1 ξ.2.2)

omit [T2Space B] [CompactSpace B] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,X) ∞ B] in
theorem circleRadianGaugeGenerator_actual_path
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,X) R ∞ θ) (p : M) (v : E) :
    HasDerivAt (fun t : ℝ => ((circleRadianGaugePath ψ π hπ θ hθ t • A).1 p) v)
      ((circleRadianGaugeGenerator ψ π hπ A θ hθ).1 p v) 0 := by
  let ξ := circleRadianGaugeParameter ψ π hπ θ hθ
  let g := circleRadianGaugePath ψ π hπ θ hθ
  have h0 (q : M) : (g 0).1.symm q = q := by
    rw [circleRadianGaugePath_inverse_apply,zero_mul,neg_zero,Circle.exp_zero,ψ.one]
  exact gaugeInverse_pullback_hasDerivAt_zero ψ π g
    (circleRadianGaugePath_inverse_jointlySmooth ψ π hπ θ hθ) h0 A ξ.1 ξ.2.1
    (circleRadianGaugePath_inverse_velocity ψ π hπ θ hθ) p v

/-- The book's starred equality for the actual scalar curvature moment,
with the generator realized by circleRadianGaugeGenerator_actual_path. -/
theorem circleScalarCurvatureMoment_hasDerivAt_actual_generator
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,X) R ∞ θ) :
    let hd := hasPairedWedgeDescent_native ψ π hπ circleRadianPairing circleRadianPairing_AdInvariant
    HasDerivAt (fun t : ℝ => circleScalarCurvatureMoment ψ π hπ (curvatureConnectionLine ψ A a t) θ)
      (variationIntegral ho hd (circleRadianGaugeGenerator ψ π hπ A θ hθ) a) 0 := by
  let ξ := circleRadianGaugeParameter ψ π hπ θ hθ
  have h := gaugeCurvatureAlgebraicMoment_derivative_eval ho ψ π hπ A a
    circleRadianPairing circleRadianPairing_AdInvariant ξ
  have he : (fun t : ℝ => circleScalarCurvatureMoment ψ π hπ (curvatureConnectionLine ψ A a t) θ) =
      (fun t : ℝ => gaugeCurvatureAlgebraicMoment ψ π hπ (curvatureConnectionLine ψ A a t)
        circleRadianPairing circleRadianPairing_AdInvariant ξ) :=
    funext (fun t => circleScalarCurvatureMoment_eq_algebraicEval ψ π hπ
      (curvatureConnectionLine ψ A a t) θ hθ)
  rw [he]
  exact h

#print axioms circleRadianGaugeGenerator_actual_path
#print axioms circleScalarCurvatureMoment_hasDerivAt_actual_generator
end CannasHarness.Smooth.Ch25Curvature
