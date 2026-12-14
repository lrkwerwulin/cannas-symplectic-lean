import CannasHarness.Chapter16ActualProjectiveHypersurfaceOpenImmersion

/-! Genuine Opens and the same underlying graph, not a globally claimed
projective hypersurface atlas. The derivative is the native complex one. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function TopologicalSpace Topology
open scoped ContDiff Topology Manifold
open CannasHarness.Ch16RegularProjectiveHypersurface
  CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
  CannasHarness.Chapter24ActualOrdinaryProjectivePivots
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance (d : ℕ) : ChartedSpace (V d) (Q d) :=
  actualOrdinaryProjectiveChartedSpace d

theorem raw_actual_projective_hypersurface_open_analytic_embedding
    {d k : ℕ} {P : ActualHomogeneousPolynomial (d+2) k} {p : Q (d+1)}
    (A : NativeRegularProjectiveZeroWindow P p) :
    ContMDiff (𝓘(ℂ,V d)) (𝓘(ℂ,V (d+1))) ω A.localParamOnOpens ∧
      IsEmbedding A.localParamOnOpens ∧
      ∀ x : A.localParamOpens, Injective (mfderiv (𝓘(ℂ,V d)) (𝓘(ℂ,V (d+1))) A.localParamOnOpens x) :=
  ⟨A.localParamOnOpens_analytic,A.localParamOnOpens_isEmbedding,A.localParamOnOpens_mfderiv_injective⟩

theorem raw_actual_projective_hypersurface_open_parameter_same_jet_and_common_kernel
    {d k : ℕ} (P : ActualHomogeneousPolynomial (d+2) k) (p : Q (d+1))
    (i : Fin (d+2)) (j : Fin (d+1)) (hp : p ∈ (C i).source)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) (Pi.single j (1 : ℂ)) ≠ 0)
    (x : (actualNativeRegularProjectiveZeroWindow P p i j hp h).localParamOpens)
    (l : Fin (d+2))
    (hl : (actualNativeRegularProjectiveZeroWindow P p i j hp h).localParamOnOpens x ∈ (C l).source) :
    let A := actualNativeRegularProjectiveZeroWindow P p i j hp h
    (mfderiv (𝓘(ℂ,V d)) (𝓘(ℂ,V (d+1))) A.localParamOnOpens x : V d →L[ℂ] V (d+1)) =
      mfderiv (𝓘(ℂ,V d)) (𝓘(ℂ,V (d+1))) A.localParam x.val ∧
    LinearMap.range (mfderiv (𝓘(ℂ,V d)) (𝓘(ℂ,V (d+1))) A.localParamOnOpens x).toLinearMap =
      LinearMap.ker (mfderiv (𝓘(ℂ,V (d+1))) 𝓘(ℂ,ℂ)
        (actualHomogeneousDehomogenize P l ∘ (C l : Q (d+1) → V (d+1)))
        (A.localParamOnOpens x)).toLinearMap :=
  ⟨NativeRegularProjectiveZeroWindow.localParamOnOpens_mfderiv _ x,
    actualNativeRegularProjectiveZeroWindow_opens_mfderiv_common_native_kernel
      P p i j hp h x l hl⟩

#print axioms raw_actual_projective_hypersurface_open_analytic_embedding
#print axioms raw_actual_projective_hypersurface_open_parameter_same_jet_and_common_kernel
