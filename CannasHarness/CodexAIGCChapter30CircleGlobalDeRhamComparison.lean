import CannasHarness.CodexAIGCChapter30CircleGlobalDeRhamSurjectivity
import CannasHarness.CodexAIGCChapter30CircleGlobalDeRhamInjectivity
import CannasHarness.CodexAIGCChapter30CircleOrdinaryCurvatureAugmentation

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] [ChartedSpace E B]
  [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [SigmaCompactSpace B]

/-- The ordinary degree-two de Rham quotient and the genuine global total
degree-two quotient are equivalent by the actual augmentation. -/
def deRhamH2EquivGlobalTotalH2 :
    DeRhamCohomology E B (univ : Set B) 2 ≃ GlobalTotalH2 (E := E) (B := B) :=
  Equiv.ofBijective deRhamH2ToGlobalTotal
    ⟨deRhamH2ToGlobalTotal_injective, deRhamH2ToGlobalTotal_surjective⟩

@[simp]
theorem deRhamH2EquivGlobalTotalH2_apply
    (q : DeRhamCohomology E B (univ : Set B) 2) :
    deRhamH2EquivGlobalTotalH2 q = deRhamH2ToGlobalTotal q := rfl

section Connection
variable {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
  {act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle F P} {π : P → B}
  {C : B → PrincipalChart (F := E) act π}

/-- Under inverse comparison, the real integral Chern image is the ordinary
de Rham class of negative curvature, with the locked connection convention. -/
theorem principalConnection_globalIntegralToTotal_compare_deRham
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
    (deRhamH2EquivGlobalTotalH2 (E := E) (B := B)).symm
      (globalIntegralToTotal (E := E) (principalGlobalCechClass h C hC f)) =
      ordinaryClosedTwoFormClass (-β) ht.1 ht.2 := by
  dsimp only
  apply (deRhamH2EquivGlobalTotalH2 (E := E) (B := B)).symm_apply_eq.mpr
  simpa only [deRhamH2EquivGlobalTotalH2_apply] using
    (principalConnection_globalIntegralToTotal_eq_deRham_augmentation h f hC α hα hi hn β hβ)
end Connection

#print axioms deRhamH2EquivGlobalTotalH2
#print axioms deRhamH2EquivGlobalTotalH2_apply
#print axioms principalConnection_globalIntegralToTotal_compare_deRham
end CannasHarness.Smooth.Ch30Chern
