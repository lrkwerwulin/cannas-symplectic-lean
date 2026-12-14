import CannasHarness.Chapter16ActualSameSelfModelScalarRestriction
import CannasHarness.Chapter16ActualProjectiveHypersurfaceCommonNativeKernel

/-! The actual real manifold derivative of the very same verified
implicit projective parameter, obtained by restriction of its native
complex derivative on one atlas. No alternate real charts or FS form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
noncomputable section
open Set Function
open scoped Manifold Topology ContDiff
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots
  Ch16SameSelfModelScalarRestriction Ch16HW12Log
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance instProjectiveHypersurfaceRealJetAtlas (d : ℕ) : ChartedSpace (V d) (Q d) :=
  actualOrdinaryProjectiveChartedSpace d
local instance instProjectiveHypersurfaceRealJetComplexManifold (d : ℕ) :
    IsManifold 𝓘(ℂ,V d) ω (Q d) := actualOrdinaryProjective_isManifold d
local instance instProjectiveHypersurfaceRealJetRealManifold (d : ℕ) :
    IsManifold 𝓘(ℝ,V (d+1)) ∞ (Q (d+1)) := hw12Projective_same_atlas_isManifold_real d

namespace NativeRegularProjectiveZeroWindow

variable {n k : ℕ} {P : ActualHomogeneousPolynomial (n+2) k} {p : Q (n+1)}
  (A : NativeRegularProjectiveZeroWindow P p)
local notation "IC" => 𝓘(ℂ,V (n+1))
local notation "HC" => 𝓘(ℂ,V n)
local notation "IR" => 𝓘(ℝ,V (n+1))
local notation "HR" => 𝓘(ℝ,V n)

/-- Not a chosen real replacement of the parameter: exact equality with
scalar restriction of the same complex manifold derivative. -/
theorem localParam_real_mfderiv_eq_complex_restrict {x : V n} (hx : x ∈ A.slice) :
    let Dr : V n →L[ℝ] V (n+1) := mfderiv HR IR A.localParam x
    let Dc : V n →L[ℂ] V (n+1) := mfderiv HC IC A.localParam x
    Dr = Dc.restrictScalars ℝ :=
  sameSelfModel_mfderiv_real_eq_complex_restrict
    (A.localParam_hasMFDerivAt hx).mdifferentiableAt

theorem localParam_real_mfderiv_injective {x : V n} (hx : x ∈ A.slice) :
    Injective (mfderiv HR IR A.localParam x) := by
  let Dr : V n →L[ℝ] V (n+1) := mfderiv HR IR A.localParam x
  let Dc : V n →L[ℂ] V (n+1) := mfderiv HC IC A.localParam x
  change Injective Dr
  have hD : Dr = Dc.restrictScalars ℝ := A.localParam_real_mfderiv_eq_complex_restrict hx
  rw [hD]
  exact A.localParam_mfderiv_injective hx

end NativeRegularProjectiveZeroWindow

theorem actualProjectiveDehom_real_mfderiv_eq_complex_restrict
    {d k : ℕ} (P : ActualHomogeneousPolynomial (d+1) k)
    (i : Fin (d+1)) (q : Q d) (hq : q ∈ (C i).source) :
    let f := actualHomogeneousDehomogenize P i ∘ (C i : Q d → V d)
    let Dr : V d →L[ℝ] ℂ := mfderiv (𝓘(ℝ,V d)) 𝓘(ℝ,ℂ) f q
    let Dc : V d →L[ℂ] ℂ := mfderiv (𝓘(ℂ,V d)) 𝓘(ℂ,ℂ) f q
    Dr = Dc.restrictScalars ℝ := by
  let f := actualHomogeneousDehomogenize P i
  have hf : DifferentiableAt ℂ f (C i q) :=
    (actualHomogeneousDehomogenize_analytic P i).differentiable (by simp) (C i q)
  have hc := ((actualNativeProjectivePivot_complex_mdifferentiable i).1 q hq).mdifferentiableAt
    ((C i).open_source.mem_nhds hq)
  exact sameSelfModel_mfderiv_real_eq_complex_restrict
    (hf.hasFDerivAt.hasMFDerivAt.comp q hc.hasMFDerivAt).mdifferentiableAt

/-- Equality of actual real submodules, using both exact real native
derivatives. No change of the defining equation, local map, or pivot. -/
theorem actualNativeRegularProjectiveZeroWindow_param_real_mfderiv_common_native_kernel
    {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k) (p : Q (n+1))
    (i : Fin (n+2)) (j : Fin (n+1)) (hp : p ∈ (C i).source)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) (Pi.single j (1 : ℂ)) ≠ 0)
    (x : V n) (hx : x ∈ (actualNativeRegularProjectiveZeroWindow P p i j hp h).slice)
    (l : Fin (n+2)) (hl : (actualNativeRegularProjectiveZeroWindow P p i j hp h).localParam x ∈
      (C l).source) :
    let A := actualNativeRegularProjectiveZeroWindow P p i j hp h
    LinearMap.range (mfderiv (𝓘(ℝ,V n)) (𝓘(ℝ,V (n+1))) A.localParam x).toLinearMap =
      LinearMap.ker (mfderiv (𝓘(ℝ,V (n+1))) 𝓘(ℝ,ℂ)
        (actualHomogeneousDehomogenize P l ∘ (C l : Q (n+1) → V (n+1)))
        (A.localParam x)).toLinearMap := by
  let A := actualNativeRegularProjectiveZeroWindow P p i j hp h
  let q := A.localParam x
  let f := actualHomogeneousDehomogenize P l ∘ (C l : Q (n+1) → V (n+1))
  let Dr : V n →L[ℝ] V (n+1) := mfderiv (𝓘(ℝ,V n)) (𝓘(ℝ,V (n+1))) A.localParam x
  let Er : V (n+1) →L[ℝ] ℂ := mfderiv (𝓘(ℝ,V (n+1))) 𝓘(ℝ,ℂ) f q
  have hD := A.localParam_real_mfderiv_eq_complex_restrict hx
  have hE := actualProjectiveDehom_real_mfderiv_eq_complex_restrict P l q hl
  show LinearMap.range Dr.toLinearMap = LinearMap.ker Er.toLinearMap
  apply SetLike.ext
  intro u
  change u ∈ Set.range Dr ↔ Er u = 0
  change Dr = _ at hD
  change Er = _ at hE
  rw [hD,hE]
  have hc := actualNativeRegularProjectiveZeroWindow_param_mfderiv_common_native_kernel
    P p i j hp h x hx l hl
  exact Iff.of_eq (congrArg (fun S : Submodule ℂ (V (n+1)) => u ∈ S) hc)

#print axioms NativeRegularProjectiveZeroWindow.localParam_real_mfderiv_eq_complex_restrict
#print axioms NativeRegularProjectiveZeroWindow.localParam_real_mfderiv_injective
#print axioms actualProjectiveDehom_real_mfderiv_eq_complex_restrict
#print axioms actualNativeRegularProjectiveZeroWindow_param_real_mfderiv_common_native_kernel
end CannasHarness.Ch16RegularProjectiveHypersurface
