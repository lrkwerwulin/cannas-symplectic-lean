import CannasHarness.CodexAIGCChapter25CircleScalarMoment

/-! §25.5, PDF169:b010–011: actual descended scalar tangent and actual
integral of θ times its exterior derivative. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set MeasureTheory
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

private theorem circleScalarTangent_descends_native
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (a : differenceForms ψ) :
    ∃! β : Form X B 1, β.IsSmooth ∧ Form.pullback (E := E) π β =
      gaugeParameterScalarForm circleRadianPairing (fun _ => cp1CircleGenerator) a.1 := by
  refine gaugeParameterScalarForm_existsUnique_smoothDescent ψ π hπ circleRadianPairing
    circleRadianPairing_AdInvariant _ contMDiff_const ?_ a
  intro g p
  change cp1CircleGenerator = adjointCLM (D := C) g cp1CircleGenerator
  rw [connectionAdjointCLM_eq_id_of_comm, ContinuousLinearMap.id_apply]

def circleScalarTangentBase
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (a : differenceForms ψ) : SmoothForms (E := X) (M := B) 1 :=
  ⟨(circleScalarTangent_descends_native ψ π hπ a).exists.choose,
    (circleScalarTangent_descends_native ψ π hπ a).exists.choose_spec.1⟩

theorem circleScalarTangentBase_pullback
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (a : differenceForms ψ) :
    Form.pullback (E := E) π (circleScalarTangentBase ψ π hπ a).1 =
      (fun p => ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (unitAngularCovector.comp (show E →L[ℝ] C from a.1 p))) := by
  have h := (circleScalarTangent_descends_native ψ π hπ a).exists.choose_spec.2
  change Form.pullback (E := E) π (circleScalarTangentBase ψ π hπ a).1 =
    gaugeParameterScalarForm circleRadianPairing (fun _ => cp1CircleGenerator) a.1 at h
  rw [h]
  funext p
  ext v
  change unitAngularCovector cp1CircleGenerator • unitAngularCovector (a.1 p (v 0)) =
    unitAngularCovector (a.1 p (v 0))
  rw [unitAngularCovector_apply_generator,one_smul]

theorem circleScalarTangentBase_exteriorDerivative_pullback
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (a : differenceForms ψ) :
    Form.pullback (E := E) π (Form.exteriorDerivative (circleScalarTangentBase ψ π hπ a).1) =
      (fun p => unitAngularCovector.compContinuousAlternatingMap (exteriorDerivative a.1 p)) := by
  let β := circleScalarTangentBase ψ π hπ a
  let ξ : M → C := fun _ => cp1CircleGenerator
  have hbase : Form.pullback (E := E) π β.1 = gaugeParameterScalarForm circleRadianPairing ξ a.1 :=
    (circleScalarTangent_descends_native ψ π hπ a).exists.choose_spec.2
  rw [gaugeParameterScalarForm_descent_exteriorDerivative_pullback ψ π hπ
    circleRadianPairing ξ a β.1 β.2 hbase]
  funext p; ext w
  let u : E := w 0
  let v : E := w 1
  have hw : (![u,v] : Fin 2 → E) = w := by funext i; fin_cases i <;> rfl
  rw [← hw]
  have h := gaugeParameterScalarForm_exteriorDerivative_eval ψ circleRadianPairing ξ contMDiff_const a p u v
  let dξ : E →L[ℝ] C := mfderiv 𝓘(ℝ,E) J ξ p
  have hd : dξ = 0 := mfderiv_const
  change _ = (circleRadianPairing (dξ u) (a.1 p v) -
    circleRadianPairing (dξ v) (a.1 p u)) + circleRadianPairing (ξ p) (exteriorDerivative a.1 p ![u,v]) at h
  rw [hd,zero_apply,zero_apply,
    map_zero,zero_apply,zero_apply,sub_zero,zero_add] at h
  change _ = unitAngularCovector (exteriorDerivative a.1 p ![u,v])
  refine h.trans ?_
  change unitAngularCovector cp1CircleGenerator • unitAngularCovector (exteriorDerivative a.1 p ![u,v]) = _
  rw [unitAngularCovector_apply_generator,one_smul]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem circleNativeExteriorDerivative_add_smul
    (ψ : SmoothAction C Circle E M) (A : ConnectionForms ψ) (a : differenceForms ψ) (s : ℝ) (p : M) :
    exteriorDerivative (A.val + s • a.val) p =
      exteriorDerivative A.val p + s • exteriorDerivative a.val p := by
  let e := chartAt E p
  let y := e p
  let U := e.target
  let de : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  let T := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := C) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let C₁ : E → E [⋀^Fin 1]→L[ℝ] C := T ∘ A.val.inChart p
  let C₂ : E → E [⋀^Fin 1]→L[ℝ] C := T ∘ a.val.inChart p
  let Ct : E → E [⋀^Fin 1]→L[ℝ] C := T ∘ (A.val + s • a.val).inChart p
  have hy : y ∈ U := e.map_source (mem_chart_source E p)
  have hu : UniqueDiffWithinAt ℝ U y := e.open_target.uniqueDiffOn y hy
  have h1 : DifferentiableWithinAt ℝ C₁ U y :=
    ((T.contDiff.comp_contDiffOn (A.property.smooth p)) y hy).differentiableWithinAt (by simp)
  have h2 : DifferentiableWithinAt ℝ C₂ U y :=
    ((T.contDiff.comp_contDiffOn (a.property.smooth p)) y hy).differentiableWithinAt (by simp)
  have hC : Ct = C₁ + s • C₂ := by
    funext t
    change T ((A.val + s • a.val).inChart p t) = T (A.val.inChart p t) + s • T (a.val.inChart p t)
    rw [inChart_add, inChart_smul]
    change T (A.val.inChart p t + s • a.val.inChart p t) = _
    rw [map_add, map_smul]
  let L : (E [⋀^Fin 2]→L[ℝ] C) →L[ℝ] E [⋀^Fin 2]→L[ℝ] C :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM de
  change L (extDerivWithin Ct U y) = L (extDerivWithin C₁ U y) + s • L (extDerivWithin C₂ U y)
  rw [hC, extDerivWithin_add hu h1 (h2.const_smul s), extDerivWithin_smul _ _ hu,
    map_add, map_smul]


theorem circleAngularCurvatureBase_affineLine
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ) (t : ℝ) :
    (circleAngularCurvatureBase ψ π hπ (curvatureConnectionLine ψ A a t)).1 =
      (circleAngularCurvatureBase ψ π hπ A).1 +
        t • Form.exteriorDerivative (circleScalarTangentBase ψ π hπ a).1 := by
  let β := (circleAngularCurvatureBase ψ π hπ A).1
  let α := (circleScalarTangentBase ψ π hπ a).1
  apply principalFormPullback_injective hπ 2
  have he : Form.pullback (E := E) π (β + t • Form.exteriorDerivative α) =
      Form.pullback (E := E) π β + t • Form.pullback (E := E) π (Form.exteriorDerivative α) := rfl
  rw [he,circleAngularCurvatureBase_pullback,circleAngularCurvatureBase_pullback,
    circleScalarTangentBase_exteriorDerivative_pullback]
  funext p; ext v
  change unitAngularCovector (exteriorDerivative (A.1+t • a.1) p v) =
    unitAngularCovector (exteriorDerivative A.1 p v) + t • unitAngularCovector (exteriorDerivative a.1 p v)
  rw [circleNativeExteriorDerivative_add_smul ψ A a t p]
  change unitAngularCovector (exteriorDerivative A.1 p v + t • exteriorDerivative a.1 p v) = _
  rw [map_add,map_smul]

#print axioms circleScalarTangentBase_pullback
#print axioms circleScalarTangentBase_exteriorDerivative_pullback
#print axioms circleAngularCurvatureBase_affineLine

variable [T2Space B] [CompactSpace B]

/-- The printed base integral ∫ θ da, with a the actual descended
normalized affine tangent and with the same native oriented integral. -/
theorem circleScalarCurvatureMoment_hasDerivAt_descendedTangent
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (A : ConnectionForms ψ) (a : differenceForms ψ)
    (θ : B → ℝ) (hθ : ContMDiff 𝓘(ℝ,X) R ∞ θ) :
    HasDerivAt (fun t : ℝ => circleScalarCurvatureMoment ψ π hπ (curvatureConnectionLine ψ A a t) θ)
      (compactTopIntegral (volume : Measure X) (l2Frame 1)
        (weightForm θ (Form.exteriorDerivative (circleScalarTangentBase ψ π hπ a).1))) 0 := by
  let I := compactTopIntegralLinear (M := B) (volume : Measure X) (l2Frame 1)
  let β (t : ℝ) := circleAngularCurvatureBase ψ π hπ (curvatureConnectionLine ψ A a t)
  let α := circleScalarTangentBase ψ π hπ a
  let Z : SmoothForms (E := X) (M := B) 2 :=
    ⟨Form.exteriorDerivative α.1, realExteriorDerivative_isSmooth α.1 α.2⟩
  let Q : SmoothForms (E := X) (M := B) 2 :=
    ⟨weightForm θ Z.1, weightForm_isSmooth θ hθ Z.1 Z.2⟩
  let P : SmoothForms (E := X) (M := B) 2 :=
    ⟨weightForm θ (circleAngularCurvatureBase ψ π hπ A).1,
      weightForm_isSmooth θ hθ _ (circleAngularCurvatureBase ψ π hπ A).2⟩
  let Pₜ (t : ℝ) : SmoothForms (E := X) (M := B) 2 :=
    ⟨weightForm θ (β t).1, weightForm_isSmooth θ hθ _ (β t).2⟩
  have he (t : ℝ) : Pₜ t = P + t • Q := by
    apply Subtype.ext
    change weightForm θ (β t).1 = _
    rw [circleAngularCurvatureBase_affineLine ψ π hπ A a t]
    funext p
    change θ p • ((circleAngularCurvatureBase ψ π hπ A).1 p + t • Z.1 p) =
      θ p • (circleAngularCurvatureBase ψ π hπ A).1 p + t • (θ p • Z.1 p)
    rw [smul_add,smul_comm (θ p) t]
  have hL : (fun t : ℝ => circleScalarCurvatureMoment ψ π hπ (curvatureConnectionLine ψ A a t) θ) =
      (fun t : ℝ => I P + t * I Q) := by
    funext t
    change I (Pₜ t) = _
    rw [he,map_add,map_smul]
    rfl
  rw [hL]
  exact ((hasDerivAt_id (0 : ℝ)).mul_const (I Q)).const_add (I P) |>.congr_deriv (by rw [one_mul]; rfl)

#print axioms circleScalarCurvatureMoment_hasDerivAt_descendedTangent
end CannasHarness.Smooth.Ch25Curvature
