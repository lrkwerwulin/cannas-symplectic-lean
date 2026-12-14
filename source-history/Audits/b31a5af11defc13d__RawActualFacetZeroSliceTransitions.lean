import CannasHarness.Chapter29ActualFacetAllZeroSliceCharts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Topology
open scoped ContDiff
namespace RawActualFacetZeroSliceTransitions
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualFacetRegularSliceForm
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts
open CannasHarness.Chapter29ActualFacetZeroSliceChart
open CannasHarness.Chapter29ActualFacetZeroSliceTransition
open CannasHarness.Chapter29ActualFacetAllZeroSliceCharts

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P) (hV : FacetVertexActiveIndependent A)

local notation "Zc" => facetAllZeroSliceChart A hP hV
local notation "Nc" => facetAllNativeZeroRegularChart A hP hV
local notation "Zt(" x "," y ")" => facetZeroSliceTransition A (Nc x) (Nc y)

theorem raw_inherited_open_cover :
    (∀ x : facetLevel A, IsOpen ((Subtype.val : facetLevel A → (↥A.indices → ℂ)) ⁻¹'
        (Nc x).coordinates.source)) ∧ (⋃ x : facetLevel A, (Zc x).source) = univ :=
  ⟨fun x ↦ (Zc x).open_source,facetAllZeroSliceChart_sources_cover A hP hV⟩

theorem raw_actual_source (x y p : facetLevel A) :
    p ∈ (Zc x).source ∩ (Zc y).source ↔
      p.val ∈ (Nc x).coordinates.source ∧ p.val ∈ (Nc y).coordinates.source := Iff.rfl

theorem raw_overlap_source_image (x y : facetLevel A) :
    (Zt(x,y)).source = (Zc x) '' ((Zc x).source ∩ (Zc y).source) :=
  facetZeroSliceTransition_source_image A (Nc x) (Nc y)

theorem raw_actual_target (x : facetLevel A) (u : facetLevelTangentKernel A x.val) :
    u ∈ (Zc x).target ↔ (0,u) ∈ (Nc x).coordinates.target := Iff.rfl

theorem raw_actual_transition_formula (x y : facetLevel A) (u : facetLevelTangentKernel A x.val)
    (hu : u ∈ (Zt(x,y)).source) :
    Zt(x,y) u = ((Nc y).coordinates ((Nc x).coordinates.symm (0,u))).2 :=
  facetZeroSliceTransition_apply A (Nc x) (Nc y) u hu

theorem raw_actual_transition_back_window (x y : facetLevel A) (v : facetLevelTangentKernel A y.val) :
    v ∈ (Zt(x,y)).target ↔ (0,v) ∈ (Nc y).coordinates.target ∧
      (Nc y).coordinates.symm (0,v) ∈ (Nc x).coordinates.source :=
  facetZeroSliceTransition_target_iff A (Nc x) (Nc y) v

theorem raw_smooth_inverse_on_actual_windows (x y : facetLevel A) :
    IsOpen (Zt(x,y)).source ∧ IsOpen (Zt(x,y)).target ∧
      ContDiffOn ℝ ∞ (Zt(x,y)) (Zt(x,y)).source ∧
      ContDiffOn ℝ ∞ (Zt(y,x)) (Zt(x,y)).target := by
  refine ⟨(Zt(x,y)).open_source,(Zt(x,y)).open_target,?_⟩
  refine ⟨facetZeroSliceTransition_contDiffOn A (Nc x) (Nc y),?_⟩
  rw [← facetZeroSliceTransition_symm A (Nc x) (Nc y)]
  exact facetZeroSliceTransition_symm_contDiffOn A (Nc x) (Nc y)

theorem raw_actual_two_sided_inverse (x y : facetLevel A)
    (u : facetLevelTangentKernel A x.val) (v : facetLevelTangentKernel A y.val)
    (hu : u ∈ (Zt(x,y)).source) (hv : v ∈ (Zt(x,y)).target) :
    Zt(x,y) u ∈ (Zt(x,y)).target ∧ Zt(y,x) v ∈ (Zt(x,y)).source ∧
      Zt(y,x) (Zt(x,y) u) = u ∧ Zt(x,y) (Zt(y,x) v) = v := by
  rw [← facetZeroSliceTransition_symm A (Nc x) (Nc y)]
  exact ⟨(Zt(x,y)).map_source hu,(Zt(x,y)).map_target hv,
    (Zt(x,y)).left_inv hu,(Zt(x,y)).right_inv hv⟩

theorem raw_actual_three_original_overlap (x y w p : facetLevel A) (hx : p ∈ (Zc x).source)
    (hy : p ∈ (Zc y).source) (hw : p ∈ (Zc w).source) :
    Zt(x,y) (Zc x p) ∈ (Zt(y,w)).source ∧ Zt(y,w) (Zt(x,y) (Zc x p)) = Zt(x,w) (Zc x p) :=
  facetZeroSliceTransition_at_original_triple A (Nc x) (Nc y) (Nc w) p hx hy hw

theorem raw_unchanged_center_inclusion_jet (x : facetLevel A) :
    HasFDerivAt (fun u ↦ ((Zc x).symm u).val) (facetLevelTangentKernel A x.val).subtypeL 0 :=
  facetAllZeroSliceChart_ambientInclusion_jet A hP hV x

#print axioms raw_inherited_open_cover
#print axioms raw_actual_source
#print axioms raw_overlap_source_image
#print axioms raw_actual_target
#print axioms raw_actual_transition_formula
#print axioms raw_actual_transition_back_window
#print axioms raw_smooth_inverse_on_actual_windows
#print axioms raw_actual_two_sided_inverse
#print axioms raw_actual_three_original_overlap
#print axioms raw_unchanged_center_inclusion_jet
end RawActualFacetZeroSliceTransitions
