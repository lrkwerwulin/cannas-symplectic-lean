import CannasHarness.CodexAIGCChapter25CircleTangentEquivalence
import CannasHarness.CodexAIGCChapter25WeakNondegeneracy

/-! §25.5, PDF167:b011: the native Atiyah–Bott pairing in the entire
scalar base one-form affine model is the integral of the scalar wedge. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open MeasureTheory
namespace CannasHarness.Smooth.Ch25Curvature
open Ch25ConnectionAffine Ch25IntegratedWedge Ch25BasicDescent Ch25InvariantWedge
  Ch27CP1Moment Ch17TopFormLinearity Ch17EuclideanStokes Ch17HodgeOverlap Ch17CompactTopIntegral

local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "X" => SurfaceModel

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace X B] [IsManifold 𝓘(ℝ,X) ∞ B]

theorem circleRadianPairing_leftNondegenerate (x : C)
    (hx : ∀ y, circleRadianPairing x y = 0) : x = 0 := by
  have hz := hx cp1CircleGenerator
  change unitAngularCovector x • unitAngularCovector cp1CircleGenerator = 0 at hz
  rw [unitAngularCovector_apply_generator,smul_eq_mul,mul_one] at hz
  have hs : Function.Surjective unitAngularCovector := by
    intro r
    refine ⟨r • cp1CircleGenerator, ?_⟩
    rw [map_smul,unitAngularCovector_apply_generator,smul_eq_mul,mul_one]
  have hi : Function.Injective unitAngularCovector :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_euclideanSpace_fin,Module.finrank_self])).2 hs
  apply hi
  rw [hz,map_zero]

theorem circleScalarWedge_eq_descendedWedge
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (α β : SmoothForms (E := X) (M := B) 1) :
    let hd := hasPairedWedgeDescent_native ψ π hπ circleRadianPairing circleRadianPairing_AdInvariant
    (descendedWedge hd (circleScalarTangentLinearEquiv ψ π hπ α)
      (circleScalarTangentLinearEquiv ψ π hπ β)).1 = ch25WedgeOne α.1 β.1 := by
  let hd := hasPairedWedgeDescent_native ψ π hπ circleRadianPairing circleRadianPairing_AdInvariant
  let a := circleScalarTangentLinearEquiv ψ π hπ α
  let b := circleScalarTangentLinearEquiv ψ π hπ β
  change (descendedWedge hd a b).1 = ch25WedgeOne α.1 β.1
  apply principalFormPullback_injective hπ 2
  rw [descendedWedge_pullback]
  funext p; ext w
  let u : E := w 0
  let v : E := w 1
  let dp : E →L[ℝ] X := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,X) π p
  have hw : (![u,v] : Fin 2 → E) = w := by
    funext i; fin_cases i <;> rfl
  have hv : (fun i : Fin 2 => dp (w i)) = ![dp u,dp v] := by
    funext i; fin_cases i <;> rfl
  change pairedWedge circleRadianPairing a.1 b.1 p w =
    ch25WedgeOne α.1 β.1 (π p) (fun i => dp (w i))
  rw [hv,← hw]
  change Form.eval₂ (pairedWedge circleRadianPairing a.1 b.1) p u v =
    Form.eval₂ (ch25WedgeOne α.1 β.1) (π p) (dp u) (dp v)
  rw [pairedWedge_eval, ch25WedgeOne_eval]
  have ha (z : E) : unitAngularCovector (a.1 p z) = Form.eval₁ α.1 (π p) (dp z) := by
    change unitAngularCovector (circleLiftScalarTangent π α.1 p z) = _
    rw [circleLiftScalarTangent_eval,map_smul,unitAngularCovector_apply_generator]
    simp only [smul_eq_mul,mul_one]
    rfl
  have hb (z : E) : unitAngularCovector (b.1 p z) = Form.eval₁ β.1 (π p) (dp z) := by
    change unitAngularCovector (circleLiftScalarTangent π β.1 p z) = _
    rw [circleLiftScalarTangent_eval,map_smul,unitAngularCovector_apply_generator]
    simp only [smul_eq_mul,mul_one]
    rfl
  change unitAngularCovector (a.1 p u) * unitAngularCovector (b.1 p v) -
    unitAngularCovector (a.1 p v) * unitAngularCovector (b.1 p u) = _
  rw [ha,ha,hb,hb]

variable [T2Space B] [CompactSpace B]

theorem circleVariationIntegral_eq_base_wedge
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (α β : SmoothForms (E := X) (M := B) 1) :
    let hd := hasPairedWedgeDescent_native ψ π hπ circleRadianPairing circleRadianPairing_AdInvariant
    variationIntegral ho hd (circleScalarTangentLinearEquiv ψ π hπ α)
      (circleScalarTangentLinearEquiv ψ π hπ β) =
      compactTopIntegral (volume : Measure X) (l2Frame 1) (ch25WedgeOne α.1 β.1) := by
  intro hd
  unfold variationIntegral
  rw [circleScalarWedge_eq_descendedWedge]

theorem circleBaseWedgeIntegral_weakNondegenerate
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (α : SmoothForms (E := X) (M := B) 1)
    (ha : ∀ β : SmoothForms (E := X) (M := B) 1,
      compactTopIntegral (volume : Measure X) (l2Frame 1) (ch25WedgeOne α.1 β.1) = 0) :
    α = 0 := by
  let e := circleScalarTangentLinearEquiv ψ π hπ
  apply e.injective
  rw [map_zero]
  apply variationIntegral_weakNondegenerate_native ψ π hπ circleRadianPairing
    circleRadianPairing_AdInvariant circleRadianPairing_leftNondegenerate ho
  intro b
  obtain ⟨β,hβ⟩ := e.surjective b
  rw [← hβ]
  exact (circleVariationIntegral_eq_base_wedge ho ψ π hπ α β).trans (ha β)

#print axioms circleRadianPairing_leftNondegenerate
#print axioms circleScalarWedge_eq_descendedWedge
#print axioms circleVariationIntegral_eq_base_wedge
#print axioms circleBaseWedgeIntegral_weakNondegenerate

theorem circleBaseWedgeIntegral_skew
    (ho : PositiveAtlas (l2Frame 1) B)
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := X) ψ π)
    (α β : SmoothForms (E := X) (M := B) 1) :
    compactTopIntegral (volume : Measure X) (l2Frame 1) (ch25WedgeOne β.1 α.1) =
      -compactTopIntegral (volume : Measure X) (l2Frame 1) (ch25WedgeOne α.1 β.1) := by
  rw [← circleVariationIntegral_eq_base_wedge ho ψ π hπ β α,
    ← circleVariationIntegral_eq_base_wedge ho ψ π hπ α β]
  apply variationIntegral_skew
  intro x y
  change unitAngularCovector x * unitAngularCovector y =
    unitAngularCovector y * unitAngularCovector x
  exact mul_comm _ _

#print axioms circleBaseWedgeIntegral_skew
end CannasHarness.Smooth.Ch25Curvature
