import CannasHarness.CodexAIGCChapter25CircleDescendedVariation
import CannasHarness.CodexAIGCUnnumbered25CircleGaugeLeibniz

/-! §25.5, PDF169:b013–016. Literal integration by parts on the
descended scalar tangent, for the same compact integral as the moment. -/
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
local notation "R" => 𝓘(ℝ,ℝ)
local notation "X" => SurfaceModel

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace X B] [IsManifold 𝓘(ℝ,X) ∞ B]

theorem circleRadianGaugeGenerator_descended
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,X) R ∞ θ) :
    (circleScalarTangentBase ψ π hπ (circleRadianGaugeGenerator ψ π hπ A θ hθ)).1 =
      -ch25Differential θ := by
  let δ := circleRadianGaugeGenerator ψ π hπ A θ hθ
  apply principalFormPullback_injective hπ 1
  rw [circleScalarTangentBase_pullback]
  funext p
  ext w
  let v : E := w 0
  let dθ : X →L[ℝ] ℝ := mfderiv 𝓘(ℝ,X) R θ (π p)
  let dπ : E →L[ℝ] X := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,X) π p
  change unitAngularCovector (δ.1 p v) = -dθ (dπ v)
  have h₁ := circleRadianGaugeGenerator_actual_path ψ π hπ A θ hθ p v
  have h₂ := circleRadianGaugePath_scalar_connection_hasDerivAt ψ π hπ θ hθ A p v
  have hd := unitAngularCovector.hasFDerivAt.comp_hasDerivAt 0 h₁
  exact hd.unique h₂

variable [T2Space B] [CompactSpace B]

/-- The exact two base integrals in the book, for the actual oriented
compact integral and actual smooth tangent. -/
theorem circleScalarTangentBase_integration_by_parts
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (a : differenceForms ψ) (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,X) R ∞ θ) :
    let α := (circleScalarTangentBase ψ π hπ a).1
    compactTopIntegral (volume : Measure X) (l2Frame 1) (ch25WedgeOne (-ch25Differential θ) α) =
      compactTopIntegral (volume : Measure X) (l2Frame 1) (weightForm θ (Form.exteriorDerivative α)) := by
  let α := circleScalarTangentBase ψ π hπ a
  let f := weightForm θ α.1
  let W := ch25WedgeOne (ch25Differential θ) α.1
  let Q := weightForm θ (Form.exteriorDerivative α.1)
  let I := compactTopIntegralLinear (M := B) (volume : Measure X) (l2Frame 1)
  have hf : f.IsSmooth := weightForm_isSmooth θ hθ _ α.2
  have hQ : Q.IsSmooth := weightForm_isSmooth θ hθ _ (realExteriorDerivative_isSmooth α.1 α.2)
  have hdf : (Form.exteriorDerivative f).IsSmooth := realExteriorDerivative_isSmooth f hf
  have hL : Form.exteriorDerivative f = W + Q :=
    ch25ExteriorDerivative_function_smul θ α.1 hθ α.2
  have hrepr : W = Form.exteriorDerivative f - Q := by rw [hL,add_sub_cancel_right]
  have hW : W.IsSmooth := by
    have hs : ((⟨Form.exteriorDerivative f,hdf⟩ : SmoothForms (E := X) (M := B) 2) -
        (⟨Q,hQ⟩ : SmoothForms (E := X) (M := B) 2)).1.IsSmooth := Subtype.property _
    rw [hrepr]
    exact hs
  let dF : SmoothForms (E := X) (M := B) 2 := ⟨Form.exteriorDerivative f,hdf⟩
  let WD : SmoothForms (E := X) (M := B) 2 := ⟨W,hW⟩
  let QD : SmoothForms (E := X) (M := B) 2 := ⟨Q,hQ⟩
  have hsum : dF = WD + QD := Subtype.ext hL
  have hz : I dF = 0 :=
    Ch17L2GlobalStokes.compactTopIntegral_exteriorDerivative_eq_zero ho f hf
  rw [hsum,map_add] at hz
  intro β
  rw [ch25WedgeOne_neg_left]
  change I (-WD) = I QD
  refine (map_neg I WD).trans ?_
  linarith

theorem circleGaugePairing_eq_integral_negative_dtheta_wedge
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,X) R ∞ θ) :
    let hd := hasPairedWedgeDescent_native ψ π hπ circleRadianPairing circleRadianPairing_AdInvariant
    variationIntegral ho hd (circleRadianGaugeGenerator ψ π hπ A θ hθ) a =
      compactTopIntegral (volume : Measure X) (l2Frame 1)
        (ch25WedgeOne (-ch25Differential θ) (circleScalarTangentBase ψ π hπ a).1) := by
  have h₁ := circleScalarCurvatureMoment_hasDerivAt_actual_generator ho ψ π hπ A a θ hθ
  have h₂ := circleScalarCurvatureMoment_hasDerivAt_descendedTangent ψ π hπ A a θ hθ
  exact (h₁.unique h₂).trans (circleScalarTangentBase_integration_by_parts ho ψ π hπ a θ hθ).symm

#print axioms circleRadianGaugeGenerator_descended
#print axioms circleScalarTangentBase_integration_by_parts
#print axioms circleGaugePairing_eq_integral_negative_dtheta_wedge
end CannasHarness.Smooth.Ch25Curvature
