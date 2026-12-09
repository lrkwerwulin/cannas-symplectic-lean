import CannasHarness.CodexAIGCChapter30CircleIntegralToTotalAdditive
import CannasHarness.CodexAIGCChapter30CircleGlobalDeRhamAdditiveComparison

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] [ChartedSpace E B]
  [IsManifold 𝓘(ℝ,E) ∞ B] [T2Space B] [SigmaCompactSpace B]

/-- From actual integral Čech H² to the ordinary real de Rham quotient. -/
def globalIntegralToOrdinaryDeRham :
    GlobalCechTwo B →+ DeRhamCohomology E B (univ : Set B) 2 :=
  (deRhamH2AddEquivGlobalTotalH2 (E := E) (B := B)).symm.toAddMonoidHom.comp
    globalIntegralToTotalAddHom

theorem globalIntegralToOrdinaryDeRham_apply (a : GlobalCechTwo B) :
    globalIntegralToOrdinaryDeRham (E := E) a =
      (deRhamH2EquivGlobalTotalH2 (E := E) (B := B)).symm (globalIntegralToTotal a) :=
  rfl

section Connection
variable {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
  {act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle F P} {π : P → B}
  {C : B → PrincipalChart (F := E) act π}

/-- The additive bridge sends the genuine integral Čech Chern class to the
ordinary de Rham class of negative curvature in the locked convention. -/
theorem principalConnection_globalIntegralToOrdinaryDeRham_eq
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
    globalIntegralToOrdinaryDeRham (E := E) (principalGlobalCechClass h C hC f) =
      ordinaryClosedTwoFormClass (-β) ht.1 ht.2 := by
  dsimp only
  rw [globalIntegralToOrdinaryDeRham_apply]
  exact principalConnection_globalIntegralToTotal_compare_deRham h f hC α hα hi hn β hβ
end Connection

#print axioms globalIntegralToOrdinaryDeRham
#print axioms globalIntegralToOrdinaryDeRham_apply
#print axioms principalConnection_globalIntegralToOrdinaryDeRham_eq
end CannasHarness.Smooth.Ch30Chern
