import CannasHarness.Chapter16ActualProjectiveHypersurfaceRealImmersionKernel

/-! The same actual IFT parameter and the actual real model,
with genuinely equal underlying ℝ-linear map and exact ℝ-submodule. -/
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

theorem raw_actual_hypersurface_same_native_real_mfderiv_restriction
    {d k : ℕ} (P : ActualHomogeneousPolynomial (d+2) k) (p : Q (d+1))
    (i : Fin (d+2)) (j : Fin (d+1)) (hp : p ∈ (C i).source)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) (Pi.single j (1 : ℂ)) ≠ 0)
    (x : V d) (hx : x ∈ (actualNativeRegularProjectiveZeroWindow P p i j hp h).slice) :
    let A := actualNativeRegularProjectiveZeroWindow P p i j hp h
    let Dr : V d →L[ℝ] V (d+1) := mfderiv (𝓘(ℝ,V d)) (𝓘(ℝ,V (d+1))) A.localParam x
    let Dc : V d →L[ℂ] V (d+1) := mfderiv (𝓘(ℂ,V d)) (𝓘(ℂ,V (d+1))) A.localParam x
    Dr = Dc.restrictScalars ℝ :=
  NativeRegularProjectiveZeroWindow.localParam_real_mfderiv_eq_complex_restrict _ hx

theorem raw_actual_hypersurface_real_immersion_common_native_kernel
    {d k : ℕ} (P : ActualHomogeneousPolynomial (d+2) k) (p : Q (d+1))
    (i : Fin (d+2)) (j : Fin (d+1)) (hp : p ∈ (C i).source)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) (Pi.single j (1 : ℂ)) ≠ 0)
    (x : V d) (hx : x ∈ (actualNativeRegularProjectiveZeroWindow P p i j hp h).slice)
    (l : Fin (d+2)) (hl : (actualNativeRegularProjectiveZeroWindow P p i j hp h).localParam x ∈
      (C l).source) :
    let A := actualNativeRegularProjectiveZeroWindow P p i j hp h
    Injective (mfderiv (𝓘(ℝ,V d)) (𝓘(ℝ,V (d+1))) A.localParam x) ∧
      LinearMap.range (mfderiv (𝓘(ℝ,V d)) (𝓘(ℝ,V (d+1))) A.localParam x).toLinearMap =
        LinearMap.ker (mfderiv (𝓘(ℝ,V (d+1))) 𝓘(ℝ,ℂ)
          (actualHomogeneousDehomogenize P l ∘ (C l : Q (d+1) → V (d+1)))
          (A.localParam x)).toLinearMap :=
  ⟨NativeRegularProjectiveZeroWindow.localParam_real_mfderiv_injective _ hx,
    actualNativeRegularProjectiveZeroWindow_param_real_mfderiv_common_native_kernel
      P p i j hp h x hx l hl⟩

#print axioms raw_actual_hypersurface_same_native_real_mfderiv_restriction
#print axioms raw_actual_hypersurface_real_immersion_common_native_kernel
