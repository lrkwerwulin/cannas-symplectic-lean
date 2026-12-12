import CannasHarness.Chapter06DeRhamRetraction
import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06DeRhamDegreeZero
open Ch06DeRhamPullback Ch06DeRhamFunctor Ch06DeRhamRetraction
open Ch06LocalFormTransport Ch06NativeHomotopyCharts Ch06NativeHomotopyAssembly Ch06RelativeHomotopy
open Ch16LocalExteriorCalculus Ch06NativeCartan
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IMR" => ModelWithCorners.prod IE IR

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem pullback_zero_eval (f : M → N) (A : Form F N 0) (p : M) :
    (Form.pullback (E := E) (F := F) f A p) ![]=A (f p) ![] := by
  change A (f p) ((show E →L[ℝ] F from mfderiv IE IF f p) ∘ (![] : Fin 0 → E))=
    A (f p) (![] : Fin 0 → F)
  exact congrArg (A (f p)) (Subsingleton.elim _ _)

/-- A native closed0-form is constant along the actual M-valued homotopy.
This is proved by the real derivative and mean-value theorem, not a
negative-degree primitive or a cohomological assertion. -/
theorem zeroForm_homotopy_endpoints (H : M×ℝ → M) {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn IMR IE ∞ H (U ×ˢ univ))
    (hStay : ∀ x∈U, ∀ t : ℝ, H (x,t)∈U)
    (A : Form E M 0) (hA : Form.IsSmoothOn A U)
    (hc : ∀ p∈U, A.exteriorDerivative p=0) (p : M) (hp : p∈U) :
    A (H (p,1)) ![]=A (H (p,0)) ![] := by
  let y := chartAt E p p
  let Γ := chartHomotopy (E := E) H p
  let B : ℝ×E → (ℝ×E) [⋀^Fin 0]→L[ℝ] ℝ := Form.pullback Γ A
  have hy : y∈chartPatch (E := E) p U := chartPatch_base p hp
  have hB := model_pullback_smoothOn Γ (isOpen_univ.prod (chartPatch_open p hU))
    (chartHomotopy_smoothOn H p hH) A hU hA (chartHomotopy_image H p hStay)
  have hBD (t : ℝ) : DifferentiableAt ℝ B (t,y) :=
    ((hB (t,y) ⟨mem_univ _,hy⟩).contDiffAt
      ((isOpen_univ.prod (chartPatch_open p hU)).mem_nhds ⟨mem_univ _,hy⟩)).differentiableAt (by simp)
  have hClosed (t : ℝ) : extDeriv B (t,y)=0 := by
    have h := exterior_pullback_local Γ (isOpen_univ.prod (chartPatch_open p hU))
      (chartHomotopy_smoothOn H p hH) A hU hA (chartHomotopy_image H p hStay) (t,y)
      ⟨mem_univ _,hy⟩
    rw [exteriorDerivative_model,hc _ (chartHomotopy_image H p hStay ⟨mem_univ _,hy⟩)] at h
    exact h.trans (by ext vs; rfl)
  let g : ℝ → ℝ := fun t => Ch06CylinderCalculus.cylinderHorizontal B t y ![]
  have hDiff : Differentiable ℝ g := by
    intro t
    have hj : DifferentiableAt ℝ (fun s : ℝ => (s,y)) t :=
      differentiableAt_id.prodMk (differentiableAt_const y)
    exact (ContinuousAlternatingMap.apply ℝ (ℝ×E) ℝ
      (ContinuousLinearMap.inr ℝ ℝ E ∘ (![] : Fin 0 → E))).differentiableAt.comp t ((hBD t).comp t hj)
  have hDeriv (t : ℝ) : deriv g t=0 := by
    have h := cylinder_degree_zero B t y (hBD t)
    rw [hClosed t] at h
    exact h.symm
  have hValue (t : ℝ) : g t=A (H (p,t)) ![] := by
    change A (H ((chartAt E p).symm y,t))
      (fun i : Fin 0 => (show (ℝ×E) →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ×E) IE Γ (t,y)) (0,(![] : Fin 0 → E) i))=
      A (H (p,t)) (![] : Fin 0 → E)
    rw [(chartAt E p).left_inv (mem_chart_source E p)]
    exact congrArg (A (H (p,t))) (Subsingleton.elim _ _)
  have h := is_const_of_deriv_eq_zero hDiff hDeriv 1 0
  rwa [hValue 1,hValue 0] at h

/-- Degree0 homotopy difference is literally zero on U and therefore
lies in the archived degree0 boundary submodule. -/
theorem homotopy_difference_boundary_zero (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) (C : OpenTimeContraction S U)
    (A : Form E M 0) (hA : A∈deRhamCocycles E M U 0) :
    A-Form.pullback (E := E) (F := F) C.retraction
      (Form.pullback (E := F) (F := E) S.inclusion A)∈deRhamBoundaries E M U 0 := by
  obtain ⟨hs,hc⟩ := cocycle_properties hR.1 A hA
  apply Submodule.subset_span
  intro p hp
  have h := zeroForm_homotopy_endpoints C.homotopy hR.1 C.homotopy_smooth C.stays A hs hc p hp
  rw [C.at_one p hp,C.at_zero p hp] at h
  apply ContinuousAlternatingMap.ext
  intro vs
  have hv : vs=(![] : Fin 0 → E) := Subsingleton.elim _ _
  rw [hv]
  change A p ![]-(Form.pullback (E := E) (F := F) C.retraction
    (Form.pullback (E := F) (F := E) S.inclusion A) p) ![]=0
  rw [pullback_zero_eval,pullback_zero_eval]
  exact sub_eq_zero.mpr h

#print axioms zeroForm_homotopy_endpoints
#print axioms homotopy_difference_boundary_zero
end CannasHarness.Smooth.Ch06DeRhamDegreeZero
