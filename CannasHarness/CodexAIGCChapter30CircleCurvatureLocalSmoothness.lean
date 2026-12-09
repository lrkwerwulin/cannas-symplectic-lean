import CannasHarness.CodexAIGCChapter30CircleGlobalSignedTotalClass

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
namespace CannasHarness.Smooth.Ch30Chern

variable {E F P B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace B] [ChartedSpace E B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
  [IsManifold 𝓘(ℝ,E) ∞ B] [IsManifold 𝓘(ℝ,F) ∞ P]

omit [IsManifold 𝓘(ℝ,E) ∞ B] in
/-- Smoothness of genuine forms is local on an open cover. -/
theorem form_isSmooth_of_open_germ {k : ℕ} (β : Form E B k)
    (h : ∀ x : B, ∃ (U : Set B) (A : Form E B k),
      IsOpen U ∧ x ∈ U ∧ A.IsSmoothOn U ∧ ∀ y ∈ U, β y = A y) : β.IsSmooth := by
  intro p z hz
  let e := chartAt E p
  obtain ⟨U,A,hU,hx,hs,he⟩ := h (e.symm z)
  have hmem : z ∈ formChartDomain (E := E) U p := ⟨hz,hx⟩
  have hO : IsOpen (formChartDomain (E := E) U p) := formChartDomain_open hU p
  have heq : EqOn (Form.inChart β p) (Form.inChart A p) (formChartDomain (E := E) U p) := by
    intro y hy
    unfold Form.inChart Form.pullback
    rw [he _ hy.2]
  have hlocal : ContDiffOn ℝ ∞ (Form.inChart β p) (formChartDomain (E := E) U p) :=
    (hs p).congr (fun _ hy => heq hy)
  exact ((hlocal z hmem).contDiffAt (hO.mem_nhds hmem)).contDiffWithinAt

theorem principalConnection_curvature_smooth_of_cover
    {D G ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Group G] [TopologicalSpace G] [ChartedSpace D G]
    {act : SmoothAction D G F P} {π : P → B}
    (h : IsPrincipalBundle (F := E) act π) (C : ι → PrincipalChart (F := E) act π)
    (hcover : ∀ x : B, ∃ i, x ∈ (C i).patch)
    (α : Form F P 1) (hα : α.IsSmooth) (β : Form E B 2)
    (hβ : α.exteriorDerivative = Form.pullback π β) : β.IsSmooth := by
  apply form_isSmooth_of_open_germ β
  intro x
  obtain ⟨i,hx⟩ := hcover x
  let c := C i
  let a := Form.pullback (E := E) c.section α
  have ha : a.IsSmoothOn c.patch := principalChart_pullback_smoothOn c hα
  refine ⟨c.patch,a.exteriorDerivative,c.open_patch,hx,
    exteriorDerivative_smoothOn a c.open_patch ha,?_⟩
  exact fun y hy => (principalConnection_localCurvature h c α hα β hβ y hy).symm

section Connection
variable [FiniteDimensional ℝ E]
  {act : SmoothAction (EuclideanSpace ℝ (Fin 1)) Circle F P} {π : P → B}
  {C : B → PrincipalChart (F := E) act π}

/-- Signed equality in global total cohomology. Smoothness and closedness of
the descended curvature are consequences, not additional assumptions. -/
theorem principalConnection_globalIntegralToTotal_eq_of_descent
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
      globalCurvatureTotal (-β) ht.1 ht.2 :=
  principalConnection_globalIntegralToTotal_eq h f hC α hα hi hn β hβ
    (principalConnection_curvature_smooth_of_cover h C (fun x => ⟨x,hC x⟩) α hα β hβ)
end Connection

#print axioms form_isSmooth_of_open_germ
#print axioms principalConnection_curvature_smooth_of_cover
#print axioms principalConnection_globalIntegralToTotal_eq_of_descent
end CannasHarness.Smooth.Ch30Chern

