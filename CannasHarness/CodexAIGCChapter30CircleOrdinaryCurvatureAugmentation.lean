import CannasHarness.CodexAIGCChapter30CircleOrdinaryDeRhamAugmentation
import CannasHarness.CodexAIGCChapter30CircleCurvatureLocalSmoothness

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]

/-- An actual global de Rham class represented by a smooth closed two-form. -/
def ordinaryClosedTwoFormClass (a : Form E B 2)
    (hs : a.IsSmooth) (hc : a.exteriorDerivative = 0) :
    DeRhamCohomology E B (univ : Set B) 2 :=
  deRhamClass ⟨a,(mem_globalDeRhamCocycles_iff a).mpr ⟨hs,hc⟩⟩

theorem deRhamH2ToGlobalTotal_closedTwoForm (a : Form E B 2)
    (hs : a.IsSmooth) (hc : a.exteriorDerivative = 0) :
    deRhamH2ToGlobalTotal (ordinaryClosedTwoFormClass a hs hc) = globalCurvatureTotal a hs hc := rfl

section Connection
variable {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
  [FiniteDimensional ℝ E]
  {act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle F P} {π : P → B}
  {C : B → PrincipalChart (F := E) act π}

/-- Real integral Chern and the augmentation of the ordinary de Rham
class of negative curvature are equal in the genuine global total quotient.
No bijectivity of the augmentation is asserted. -/
theorem principalConnection_globalIntegralToTotal_eq_deRham_augmentation
    (h : IsPrincipalBundle (F := E) act π) (f : RealTransitionLifts C)
    (hC : ∀ x, x ∈ (C x).patch)
    (α : Form F P 1) (hα : α.IsSmooth)
    (hi : ∀ g : Circle, Form.pullback (act.action g) α = α)
    (hn : ∀ p : P, Form.eval₁ α p
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F)
        (fun t : ℝ => act.action (Circle.exp (2*Real.pi*t)) p) 0 (1 : ℝ)) = 1)
    (β : Form E B 2) (hβ : α.exteriorDerivative = Form.pullback π β) :
    let hc := principalConnection_curvature_closed_of_cover h C (fun x => ⟨x,hC x⟩) α hα β hβ
    let hs := principalConnection_curvature_smooth_of_cover h C (fun x => ⟨x,hC x⟩) α hα β hβ
    let ht := oppositeForm_smooth_closed β hs hc
    globalIntegralToTotal (E := E) (principalGlobalCechClass h C hC f) =
      deRhamH2ToGlobalTotal (ordinaryClosedTwoFormClass (-β) ht.1 ht.2) := by
  let hc := principalConnection_curvature_closed_of_cover h C (fun x => ⟨x,hC x⟩) α hα β hβ
  let hs := principalConnection_curvature_smooth_of_cover h C (fun x => ⟨x,hC x⟩) α hα β hβ
  let ht := oppositeForm_smooth_closed β hs hc
  exact (principalConnection_globalIntegralToTotal_eq_of_descent h f hC α hα hi hn β hβ).trans
    (deRhamH2ToGlobalTotal_closedTwoForm (-β) ht.1 ht.2).symm
end Connection

#print axioms deRhamH2ToGlobalTotal_closedTwoForm
#print axioms principalConnection_globalIntegralToTotal_eq_deRham_augmentation
end CannasHarness.Smooth.Ch30Chern

