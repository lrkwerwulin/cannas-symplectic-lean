import CannasHarness.Chapter16ActualProjectiveHypersurfaceParameterOverlap

/-! The actual two local inverse projections at precisely their shared
original zeros, and their literal native differential compatibility. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter TopologicalSpace Topology
open scoped Manifold ContDiff Topology
open CannasHarness.Ch16RegularProjectiveHypersurface
  CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
  CannasHarness.Chapter24ActualOrdinaryProjectivePivots
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
@[reducible] local instance instRawHypersurfaceParameterOverlapAtlas (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d

theorem raw_actual_hypersurface_overlap_same_original_zero
    {n k : ℕ} {P : ActualHomogeneousPolynomial (n+2) k} {p q z : Q (n+1)}
    (A : NativeRegularProjectiveZeroWindow P p) (B : NativeRegularProjectiveZeroWindow P q)
    (hz : z ∈ actualHomogeneousProjectiveZero P)
    (ha : z ∈ A.chart.source) (ha' : A.chart z ∈ A.inverse_window)
    (hb : z ∈ B.chart.source) (hb' : B.chart z ∈ B.inverse_window) :
    let T := A.localParamBiholomorphicOverlap B
    (A.chart z).1 ∈ T.source ∧ T (A.chart z).1 = (B.chart z).1 ∧
      T.symm (B.chart z).1 = (A.chart z).1 ∧
      ContDiffOn ℂ ω (T : V n → V n) T.source ∧
      ContDiffOn ℂ ω (T.symm : V n → V n) T.target := by
  have hA : z ∈ Set.range A.localParamOnOpens := by
    rw [A.localParamOnOpens_range]
    exact ⟨ha,ha',hz⟩
  have hB : z ∈ Set.range B.localParamOnOpens := by
    rw [B.localParamOnOpens_range]
    exact ⟨hb,hb',hz⟩
  have he := A.localParamBiholomorphicOverlap_on_common_zero B hA hB
  have hr := (A.localParamBiholomorphicOverlap B).left_inv he.1
  rw [he.2] at hr
  exact ⟨he.1,he.2,hr,(A.localParamBiholomorphicOverlap_analytic B).1,
    (A.localParamBiholomorphicOverlap_analytic B).2⟩

theorem raw_actual_hypersurface_overlap_native_complex_transport
    {n k : ℕ} {P : ActualHomogeneousPolynomial (n+2) k} {p q : Q (n+1)}
    (A : NativeRegularProjectiveZeroWindow P p) (B : NativeRegularProjectiveZeroWindow P q)
    (x : V n) (hx : x ∈ A.localParamOverlap B) :
    let T := A.localParamBiholomorphicOverlap B
    let u : A.localParamOpens := ⟨x,hx.1⟩
    let v : B.localParamOpens := ⟨T x,(T.map_source hx).1⟩
    (mfderiv (𝓘(ℂ,V n)) 𝓘(ℂ,V (n+1)) A.localParamOnOpens u : V n →L[ℂ] V (n+1)) =
      (mfderiv (𝓘(ℂ,V n)) 𝓘(ℂ,V (n+1)) B.localParamOnOpens v).comp
        (fderiv ℂ (T : V n → V n) x) :=
  A.localParamBiholomorphicOverlap_native_open_jets B hx

#print axioms raw_actual_hypersurface_overlap_same_original_zero
#print axioms raw_actual_hypersurface_overlap_native_complex_transport
