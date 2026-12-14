import CannasHarness.Chapter16ActualProjectiveHypersurfaceLocalFSTensor

/-! Literal original CP normalization, actual Opens parameter, inherited
closed positive tensor on the verified relative zero slice only. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function TopologicalSpace Topology
open scoped Manifold ContDiff Topology
open CannasHarness.Ch16RegularProjectiveHypersurface
  CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
  CannasHarness.Chapter24ActualOrdinaryProjectivePivots
  CannasHarness.Ch16HW12Log CannasHarness.Ch17ActualKahlerProduct
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance instRawLocalProjectiveHypersurfaceFSAtlas (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d

theorem raw_actual_regular_projective_slice_closed_positive
    {d k : ℕ} {P : ActualHomogeneousPolynomial (d+2) k} {p : Q (d+1)}
    (A : NativeRegularProjectiveZeroWindow P p) :
    let K : NativeKahlerTensor (V d) A.localParamOpens := A.localParamNormalizedFSTensor
    NativeChartSmooth K.omega ∧ NativeChartClosed K.omega ∧
      NativeChartSmooth K.gram ∧
      (∀ (x : A.localParamOpens) (u : V d), u ≠ 0 → 0 < K.gram x u u) ∧
      (∀ (x : A.localParamOpens) (u : V d), (∀ v : V d, K.omega x u v = 0) → u = 0) := by
  let K := A.localParamNormalizedFSTensor
  exact ⟨K.smooth,K.closed,K.gram_smooth,K.gram_positive,K.nondegenerate⟩

theorem raw_actual_regular_projective_slice_exact_normalized_form
    {d k : ℕ} {P : ActualHomogeneousPolynomial (d+2) k} {p : Q (d+1)}
    (A : NativeRegularProjectiveZeroWindow P p) (x : A.localParamOpens) (u v : V d) :
    let D : V d →L[ℂ] V (d+1) := mfderiv (𝓘(ℂ,V d)) 𝓘(ℂ,V (d+1)) A.localParam x.val
    A.localParamNormalizedFSTensor.omega x u v =
      hw12ActualProjectiveGlobalPointwiseFS d (A.localParam x.val) ![D u,D v] :=
  A.localParamNormalizedFSTensor_omega_original_jet x u v

theorem raw_actual_regular_projective_zero_local_same_tensor
    {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k) (p : Q (n+1))
    (i : Fin (n+2)) (j : Fin (n+1)) (hp : p ∈ (C i).source)
    (hP : p ∈ actualHomogeneousProjectiveZero P)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) (Pi.single j (1 : ℂ)) ≠ 0) :
    let A := actualNativeRegularProjectiveZeroWindow P p i j hp h
    ∃ (x : A.localParamOpens) (K : NativeKahlerTensor (V n) A.localParamOpens),
      A.localParamOnOpens x = p ∧ IsEmbedding A.localParamOnOpens ∧
      Set.range A.localParamOnOpens =
        {q | q ∈ A.chart.source ∧ A.chart q ∈ A.inverse_window ∧
          q ∈ actualHomogeneousProjectiveZero P} ∧
        (∀ (y : A.localParamOpens) (u v : V n),
          let D : V n →L[ℝ] V (n+1) := mfderiv (𝓘(ℝ,V n)) 𝓘(ℝ,V (n+1)) A.localParamOnOpens y
          K.omega y u v = hw12ActualProjectiveGlobalPointwiseFS n (A.localParamOnOpens y) ![D u,D v]) := by
  let A := actualNativeRegularProjectiveZeroWindow P p i j hp h
  obtain ⟨x,K,hx,he,hK⟩ := actualRegularProjectiveZero_local_normalizedFS P p i j hp hP h
  exact ⟨x,K,hx,he,A.localParamOnOpens_range,hK⟩

#print axioms raw_actual_regular_projective_slice_closed_positive
#print axioms raw_actual_regular_projective_slice_exact_normalized_form
#print axioms raw_actual_regular_projective_zero_local_same_tensor
