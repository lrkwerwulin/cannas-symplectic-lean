import CannasHarness.CodexAIGCChapter30CircleIntegralToTotal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth.Ch30Chern
variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ,E) ∞ B]

/-- The global total class of a genuine global closed two-form, represented
on the universal point cover. -/
def globalCurvatureTotal (β : Form E B 2) (hs : β.IsSmooth)
    (hc : β.exteriorDerivative = 0) : GlobalTotalH2 (E := E) (B := B) :=
  let O : PointOpenCover B := ⟨fun _ => univ,fun _ => isOpen_univ,fun _ => mem_univ _⟩
  globalTotalH2OfCover O (Quotient.mk (totalTwoSetoid O.isOpen_opens)
    (curvatureTotal O.isOpen_opens β hs hc))

theorem globalCurvatureTotal_ofCover (O : PointOpenCover B) (β : Form E B 2)
    (hs : β.IsSmooth) (hc : β.exteriorDerivative = 0) :
    globalTotalH2OfCover O (Quotient.mk (totalTwoSetoid O.isOpen_opens)
      (curvatureTotal O.isOpen_opens β hs hc)) = globalCurvatureTotal β hs hc := by
  let A : PointOpenCover B := ⟨fun _ => univ,fun _ => isOpen_univ,fun _ => mem_univ _⟩
  let r : CechRefinement A.opens O.opens := ⟨id, fun _ => subset_univ _⟩
  have h := globalTotalH2OfCover_refine r (Quotient.mk (totalTwoSetoid A.isOpen_opens)
    (curvatureTotal A.isOpen_opens β hs hc))
  exact h

section Connection
variable {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
  [FiniteDimensional ℝ E]
  {act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle F P} {π : P → B}
  {C : B → PrincipalChart (F := E) act π}

/-- The global total class equality for the actual integral Chern class
represented on a supplied lifted principal cover. This is not a de Rham
isomorphism or a comparison with singular cohomology. -/
theorem principalConnection_globalIntegralToTotal_eq
    (h : IsPrincipalBundle (F := E) act π) (f : RealTransitionLifts C)
    (hC : ∀ x, x ∈ (C x).patch)
    (α : Form F P 1) (hα : α.IsSmooth)
    (hi : ∀ g : Circle, Form.pullback (act.action g) α = α)
    (hn : ∀ p : P, Form.eval₁ α p
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F)
        (fun t : ℝ => act.action (Circle.exp (2*Real.pi*t)) p) 0 (1 : ℝ)) = 1)
    (β : Form E B 2) (hβ : α.exteriorDerivative = Form.pullback π β)
    (hβs : β.IsSmooth) :
    let hc := principalConnection_curvature_closed_of_cover h C (fun x => ⟨x,hC x⟩) α hα β hβ
    let hs := oppositeForm_smooth_closed β hβs hc
    globalIntegralToTotal (E := E) (principalGlobalCechClass h C hC f) =
      globalCurvatureTotal (-β) hs.1 hs.2 := by
  let O := principalPointOpenCover C hC
  let hf := principalConnection_fixedCoverTotalH2_eq_of_cover h f (fun x => ⟨x,hC x⟩)
    α hα hi hn β hβ hβs
  let hc := principalConnection_curvature_closed_of_cover h C (fun x => ⟨x,hC x⟩) α hα β hβ
  let hs := oppositeForm_smooth_closed β hβs hc
  exact (congrArg (globalTotalH2OfCover O) hf).trans (globalCurvatureTotal_ofCover O (-β) hs.1 hs.2)

#print axioms globalCurvatureTotal_ofCover
#print axioms principalConnection_globalIntegralToTotal_eq
end Connection

end CannasHarness.Smooth.Ch30Chern

