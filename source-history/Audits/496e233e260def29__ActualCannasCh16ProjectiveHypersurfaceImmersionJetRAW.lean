import CannasHarness.Chapter16ActualProjectiveHypersurfaceNativeKernel

/-! The same actual parameter and original dehomogenized equation.
Both derivatives below are native over ℂ, not replaced by model jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Topology Manifold
open CannasHarness.Ch16RegularProjectiveHypersurface
  CannasHarness.Chapter24ActualOrdinaryProjectiveAtlas
  CannasHarness.Chapter24ActualOrdinaryProjectivePivots
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart

@[reducible] local instance (d : ℕ) : ChartedSpace (V d) (Q d) :=
  actualOrdinaryProjectiveChartedSpace d

theorem raw_actual_same_projective_hypersurface_parameter_immersion
    {d k : ℕ} (P : ActualHomogeneousPolynomial (d+2) k) (p : Q (d+1))
    (i : Fin (d+2)) (j : Fin (d+1)) (hp : p ∈ (C i).source)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) (Pi.single j (1 : ℂ)) ≠ 0)
    (x : V d) (hx : x ∈ (actualNativeRegularProjectiveZeroWindow P p i j hp h).slice) :
    Injective (mfderiv (𝓘(ℂ,V d)) (𝓘(ℂ,V (d+1)))
      (actualNativeRegularProjectiveZeroWindow P p i j hp h).localParam x) :=
  NativeRegularProjectiveZeroWindow.localParam_mfderiv_injective _ hx

theorem raw_actual_same_projective_hypersurface_immersion_image_native_kernel
    {d k : ℕ} (P : ActualHomogeneousPolynomial (d+2) k) (p : Q (d+1))
    (i : Fin (d+2)) (j : Fin (d+1)) (hp : p ∈ (C i).source)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) (Pi.single j (1 : ℂ)) ≠ 0)
    (x : V d) (hx : x ∈ (actualNativeRegularProjectiveZeroWindow P p i j hp h).slice) :
    let A := actualNativeRegularProjectiveZeroWindow P p i j hp h
    LinearMap.range (mfderiv (𝓘(ℂ,V d)) (𝓘(ℂ,V (d+1))) A.localParam x).toLinearMap =
      LinearMap.ker (mfderiv (𝓘(ℂ,V (d+1))) 𝓘(ℂ,ℂ)
        (actualHomogeneousDehomogenize P i ∘ (C i : Q (d+1) → V (d+1)))
        (A.localParam x)).toLinearMap :=
  actualNativeRegularProjectiveZeroWindow_param_mfderiv_range_eq_kernel P p i j hp h x hx

#print axioms raw_actual_same_projective_hypersurface_parameter_immersion
#print axioms raw_actual_same_projective_hypersurface_immersion_image_native_kernel
