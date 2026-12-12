import CannasHarness.Chapter10ActualContactReebFlowbox
import CannasHarness.Chapter06AlternatingPullbackSmooth

/-! The exact literal Pfaff tensor on the genuine Reeb flowbox, and
the actual zero mixed exterior coefficients, computed from the Reeb
ODE and naturality of the exterior derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ActualFlowboxExteriorData
open Ch10ActualOriginalContactReebChart Ch10ActualContactReebFlow Ch10ActualContactReebFlowbox
open Ch06AlternatingPullbackSmooth
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

def actualReebFlowboxPfaff {H : ContactStructure E M} {p : M}
    {A : ActualOriginalContactReebChart H p} (P : ActualContactReebFlowGerm A)
    (z : ActualReebPlaque A×ℝ) : (ActualReebPlaque A×ℝ) [⋀^Fin 1]→L[ℝ]ℝ :=
  (A.definingForm.inChart p (actualModelReebPlaqueFlow P z)).compContinuousLinearMap
    (fderiv ℝ (actualModelReebPlaqueFlow P) z)

omit [FiniteDimensional ℝ E] in
theorem actual_reeb_flowbox_contains_original_rectangle
    {H : ContactStructure E M} {p : M}
    {A : ActualOriginalContactReebChart H p} {P : ActualContactReebFlowGerm A}
    (Q : ActualOriginalReebFlowbox P) :
    ∃ d>(0:ℝ),ball (0:ActualReebPlaque A) d×ˢIoo (-d) d⊆Q.chart.source := by
  obtain ⟨d,hd,hB⟩ := Metric.isOpen_iff.mp Q.chart.open_source 0 Q.source_center
  refine ⟨d,hd,?_⟩
  intro z hz
  apply hB
  change dist z (0:ActualReebPlaque A×ℝ)<d
  have hx : dist z.1 0<d := hz.1
  have ht : dist z.2 0<d := by
    rw [Real.dist_eq,sub_zero]
    exact abs_lt.mpr hz.2
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨hx,ht⟩

theorem actual_reeb_flowbox_pfaff_smooth
    {H : ContactStructure E M} {p : M}
    {A : ActualOriginalContactReebChart H p} {P : ActualContactReebFlowGerm A}
    (Q : ActualOriginalReebFlowbox P) :
    ContDiffOn ℝ ∞ (actualReebFlowboxPfaff P) Q.chart.source := by
  let F := actualModelReebPlaqueFlow P
  have hF := actual_model_reeb_plaque_flow_smooth P
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ F) Q.chart.source := (hF.fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞)).contDiffOn
  have hM : MapsTo F Q.chart.source A.modelDomain := by
    change MapsTo (actualModelReebPlaqueFlow P) Q.chart.source A.modelDomain
    rw [←Q.forward_eq]
    exact fun z hz=>Q.target_actual (Q.chart.map_source hz)
  have hA := ((A.defining.1 p).mono A.model_in_domain).comp hF.contDiffOn hM
  exact tensor_pullback_smoothOn 1 _ _ hA hD

omit [FiniteDimensional ℝ E] in
theorem actual_reeb_flowbox_time_derivative
    {H : ContactStructure E M} {p : M}
    {A : ActualOriginalContactReebChart H p} {P : ActualContactReebFlowGerm A}
    (z : ActualReebPlaque A×ℝ) :
    fderiv ℝ (actualModelReebPlaqueFlow P) z (0,1)=
      deriv (fun r=>P.flow.eval (chartAt E p p+(z.1:E),r)) z.2 := by
  let K := ActualReebPlaque A
  let F := actualModelReebPlaqueFlow P
  let J : ℝ→K×ℝ := fun r=>(z.1,r)
  let D : (K×ℝ)→L[ℝ]E := fderiv ℝ F z
  have hj : HasFDerivAt J (ContinuousLinearMap.inr ℝ K ℝ) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have he : J z.2=z := Prod.eta z
  have hF : HasFDerivAt F D (J z.2) := by
    rw [he]
    exact ((actual_model_reeb_plaque_flow_smooth P).differentiable (by simp) z).hasFDerivAt
  have h := (hF.comp z.2 hj).hasDerivAt.deriv
  exact h.symm

omit [FiniteDimensional ℝ E] in
theorem actual_reeb_flowbox_pfaff_time_exterior
    {H : ContactStructure E M} {p : M}
    {A : ActualOriginalContactReebChart H p} {P : ActualContactReebFlowGerm A}
    (Q : ActualOriginalReebFlowbox P) {z : ActualReebPlaque A×ℝ} (hz : z∈Q.chart.source) :
    actualReebFlowboxPfaff P z ![(0,1)]=1 ∧
      ∀ v : ActualReebPlaque A×ℝ,extDeriv (actualReebFlowboxPfaff P) z ![(0,1),v]=0 := by
  let K := ActualReebPlaque A
  let F := actualModelReebPlaqueFlow P
  let c := chartAt E p p
  let α := A.definingForm.inChart p
  let D : (K×ℝ)→L[ℝ]E := fderiv ℝ F z
  have hF := actual_model_reeb_plaque_flow_smooth P
  have hS := Q.source_within_time hz
  have hB : c+(z.1:E)∈ball c P.radii := by
    change dist (c+(z.1:E)) c<P.radii
    rw [dist_eq_norm,add_sub_cancel_left]
    have h₀ : z.1∈ball (0:K) P.radii := hS.1
    simpa only [mem_ball,dist_zero_right,Submodule.norm_coe] using h₀
  have hn := actual_contact_reeb_flow_normalized_time P hB hS.2
  have hD := actual_reeb_flowbox_time_derivative (P:=P) z
  have hαz : F z∈A.modelDomain := by
    change actualModelReebPlaqueFlow P z∈A.modelDomain
    rw [←Q.forward_eq]
    exact Q.target_actual (Q.chart.map_source hz)
  have hα : DifferentiableAt ℝ α (F z) :=
    (((A.defining.1 p).mono A.model_in_domain).contDiffAt
      (A.model_open.mem_nhds hαz)).differentiableAt (by simp)
  have hF₂ : ContDiffAt ℝ 2 F z := hF.contDiffAt.of_le (by
    change ((2:ℕ∞):ℕ∞ω)≤((⊤:ℕ∞):ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top)
  have hExt : extDeriv (actualReebFlowboxPfaff P) z =
      (extDeriv α (F z)).compContinuousLinearMap D := extDeriv_pullback hα hF₂ (by simp)
  constructor
  · change α (F z) (fun i=>D (![ (0,1) ] i))=1
    have he : (fun i : Fin 1=>D (![ (0,1) ] i))=![D (0,1)] := by funext i; fin_cases i; rfl
    rw [he,hD]
    exact hn.1
  · intro v
    rw [hExt]
    change extDeriv α (F z) (fun i=>D (![(0,1),v] i))=0
    have he : (fun i : Fin 2=>D (![(0,1),v] i))=![D (0,1),D v] := by funext i; fin_cases i <;> rfl
    rw [he,hD]
    exact hn.2 (D v)

#print axioms actual_reeb_flowbox_contains_original_rectangle
#print axioms actual_reeb_flowbox_pfaff_smooth
#print axioms actual_reeb_flowbox_time_derivative
#print axioms actual_reeb_flowbox_pfaff_time_exterior
end CannasHarness.Smooth.Ch10ActualFlowboxExteriorData

