import CannasHarness.Chapter16ActualNativeRegularProjectiveHypersurface

/-! Literal quotient, true nonzero affine partial, and genuine native
analytic zero-slice and analytic inverse on the specified open chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold Topology
open CannasHarness.Ch16RegularProjectiveHypersurface
  CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
  CannasHarness.Chapter24ActualOrdinaryProjectivePivots

@[reducible] local instance (d : ℕ) :
    ChartedSpace (OrdinaryProjectiveModel d) (ActualOrdinaryProjective d) :=
  actualOrdinaryProjectiveChartedSpace d

theorem raw_actual_finite_homogeneous_zero_closed {d k : ℕ}
    (P : ActualHomogeneousPolynomial (d+1) k) :
    IsClosed (actualHomogeneousProjectiveZero P) :=
  actualHomogeneousProjectiveZero_closed P

theorem raw_actual_relative_projective_zero_slice {d k : ℕ}
    (P : ActualHomogeneousPolynomial (d+2) k) (q : ActualOrdinaryProjective (d+1))
    (i : Fin (d+2)) (j : Fin (d+1)) (hq : q ∈ (ordinaryStdChart i).source)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (ordinaryStdChart i q)
      (Pi.single j (1 : ℂ)) ≠ 0) :
    ∃ (e : OpenPartialHomeomorph (ActualOrdinaryProjective (d+1))
        (OrdinaryProjectiveModel d × ℂ)) (s : Set (OrdinaryProjectiveModel d × ℂ)),
      q ∈ e.source ∧ IsOpen s ∧ e q ∈ s ∧ s ⊆ e.target ∧
      ContMDiffOn 𝓘(ℂ,OrdinaryProjectiveModel (d+1)) 𝓘(ℂ,OrdinaryProjectiveModel d × ℂ)
        ω e e.source ∧
      ContMDiffOn 𝓘(ℂ,OrdinaryProjectiveModel d × ℂ) 𝓘(ℂ,OrdinaryProjectiveModel (d+1))
        ω e.symm s ∧
      ∀ p ∈ e.source, p ∈ actualHomogeneousProjectiveZero P ↔ (e p).2 = 0 := by
  let A := actualNativeRegularProjectiveZeroWindow P q i j hq h
  exact ⟨A.chart,A.inverse_window,A.center_source,A.inverse_open,A.center_target,
    A.inverse_sub,A.forward_analytic,A.inverse_analytic,A.zero_iff⟩

theorem raw_actual_local_analytic_hypersurface_parameters {d k : ℕ}
    (P : ActualHomogeneousPolynomial (d+2) k) (q : ActualOrdinaryProjective (d+1))
    (i : Fin (d+2)) (j : Fin (d+1)) (hq : q ∈ (ordinaryStdChart i).source)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (ordinaryStdChart i q)
      (Pi.single j (1 : ℂ)) ≠ 0) :
    let A := actualNativeRegularProjectiveZeroWindow P q i j hq h
    IsOpen A.slice ∧
      ContMDiffOn 𝓘(ℂ,OrdinaryProjectiveModel d) 𝓘(ℂ,OrdinaryProjectiveModel (d+1))
        ω A.localParam A.slice ∧
      ∀ p ∈ A.chart.source, A.chart p ∈ A.inverse_window →
        (p ∈ actualHomogeneousProjectiveZero P ↔ ∃ x ∈ A.slice, A.localParam x = p) :=
  ⟨NativeRegularProjectiveZeroWindow.slice_open _,NativeRegularProjectiveZeroWindow.localParam_analytic _,
    fun _ hs ht => NativeRegularProjectiveZeroWindow.actual_local_zero_param_iff _ hs ht⟩

#print axioms raw_actual_finite_homogeneous_zero_closed
#print axioms raw_actual_relative_projective_zero_slice
#print axioms raw_actual_local_analytic_hypersurface_parameters
