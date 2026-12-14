import CannasHarness.Chapter16ActualProjectiveHypersurfaceOpenImmersion
import CannasHarness.Chapter16ActualNativeProjectiveFSTensor
import CannasHarness.Chapter17ActualComplexSubmanifoldKahler

/-! §16.8 on the original projective hypersurface local model. No new
ambient normalization or global complex structure on the zero locus. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function TopologicalSpace Topology
open scoped Manifold ContDiff Topology
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots
  Ch16HW12Log Ch17ActualKahlerProduct Ch17ActualAnalyticPullback

local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart

@[reducible] local instance instActualHypersurfaceLocalFSAtlas (d : ℕ) :
    ChartedSpace (V d) (Q d) := actualOrdinaryProjectiveChartedSpace d

namespace NativeRegularProjectiveZeroWindow

variable {n k : ℕ} {P : ActualHomogeneousPolynomial (n+2) k} {p : Q (n+1)}
  (A : NativeRegularProjectiveZeroWindow P p)

local notation "HC" => 𝓘(ℂ,V n)
local notation "IC" => 𝓘(ℂ,V (n+1))
local notation "HR" => 𝓘(ℝ,V n)
local notation "IR" => 𝓘(ℝ,V (n+1))

/-- The same previously normalized Fubini–Study tensor restricted along
the literal analytic open-parameter immersion of the given zero window. -/
def localParamNormalizedFSTensor : NativeKahlerTensor (V n) A.localParamOpens :=
  letI := A.localParamOpens_isManifold
  nativeKahlerAnalyticPullback (hw12ActualNativeProjectiveFSTensor n)
    A.localParamOnOpens A.localParamOnOpens_analytic A.localParamOnOpens_mfderiv_injective

theorem localParamNormalizedFSTensor_omega (x : A.localParamOpens) (u v : V n) :
    let D : V n →L[ℝ] V (n+1) := mfderiv HR IR A.localParamOnOpens x
    (A.localParamNormalizedFSTensor).omega x u v =
      (hw12ActualNativeProjectiveFSTensor n).omega (A.localParamOnOpens x) (D u) (D v) := by
  letI := A.localParamOpens_isManifold
  exact nativeKahlerAnalyticPullback_omega (hw12ActualNativeProjectiveFSTensor n)
    A.localParamOnOpens A.localParamOnOpens_analytic A.localParamOnOpens_mfderiv_injective x u v

theorem localParamNormalizedFSTensor_hermitian (x : A.localParamOpens) (u v : V n) :
    let D : V n →L[ℝ] V (n+1) := mfderiv HR IR A.localParamOnOpens x
    (A.localParamNormalizedFSTensor).hermitian x u v =
      (hw12ActualNativeProjectiveFSTensor n).hermitian (A.localParamOnOpens x) (D u) (D v) := by
  letI := A.localParamOpens_isManifold
  exact nativeKahlerAnalyticPullback_hermitian (hw12ActualNativeProjectiveFSTensor n)
    A.localParamOnOpens A.localParamOnOpens_analytic A.localParamOnOpens_mfderiv_injective x u v

/-- The local tensor reads out the original globally descended alternating
form on the original implicit graph jet, not the form of another chart. -/
theorem localParamNormalizedFSTensor_omega_original_jet (x : A.localParamOpens) (u v : V n) :
    let D : V n →L[ℂ] V (n+1) := mfderiv HC IC A.localParam x.val
    (A.localParamNormalizedFSTensor).omega x u v =
      hw12ActualProjectiveGlobalPointwiseFS n (A.localParamOnOpens x) ![D u,D v] := by
  let D : V n →L[ℂ] V (n+1) := mfderiv HC IC A.localParam x.val
  let R : V n →L[ℝ] V (n+1) := mfderiv HR IR A.localParamOnOpens x
  let D' : V n →L[ℂ] V (n+1) := mfderiv HC IC A.localParamOnOpens x
  have hD' : D' = D := A.localParamOnOpens_mfderiv x
  have hR (w : V n) : R w = D w := by
    have h : R w = D' w := analyticMap_native_mfderiv_real_exact A.localParamOnOpens_analytic x w
    exact h.trans (DFunLike.congr_fun hD' w)
  change (A.localParamNormalizedFSTensor).omega x u v =
    hw12ActualProjectiveGlobalPointwiseFS n (A.localParamOnOpens x) ![D u,D v]
  calc
    _ = (hw12ActualNativeProjectiveFSTensor n).omega (A.localParamOnOpens x) (R u) (R v) :=
      A.localParamNormalizedFSTensor_omega x u v
    _ = hw12ActualProjectiveGlobalPointwiseFS n (A.localParamOnOpens x) ![R u,R v] :=
      hw12ActualNativeProjectiveFSTensor_omega_eval (A.localParamOnOpens x) (R u) (R v)
    _ = _ := by rw [hR,hR]

end NativeRegularProjectiveZeroWindow

/-- At any actual regular zero, the exact zero-slice embedding contains
that point and carries the ambient normalized form. This is just one
local window, not an atlas assembled on the entire projective zero set. -/
theorem actualRegularProjectiveZero_local_normalizedFS
    {n k : ℕ} (P : ActualHomogeneousPolynomial (n+2) k) (p : Q (n+1))
    (i : Fin (n+2)) (j : Fin (n+1)) (hp : p ∈ (C i).source)
    (hP : p ∈ actualHomogeneousProjectiveZero P)
    (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) (Pi.single j (1 : ℂ)) ≠ 0) :
    let A := actualNativeRegularProjectiveZeroWindow P p i j hp h
    ∃ (x : A.localParamOpens) (K : NativeKahlerTensor (V n) A.localParamOpens),
      A.localParamOnOpens x = p ∧ IsEmbedding A.localParamOnOpens ∧
        (∀ (y : A.localParamOpens) (u v : V n),
          let D : V n →L[ℝ] V (n+1) := mfderiv (𝓘(ℝ,V n)) 𝓘(ℝ,V (n+1)) A.localParamOnOpens y
          K.omega y u v = hw12ActualProjectiveGlobalPointwiseFS n (A.localParamOnOpens y) ![D u,D v]) := by
  let A := actualNativeRegularProjectiveZeroWindow P p i j hp h
  have hmem : p ∈ Set.range A.localParamOnOpens := by
    rw [A.localParamOnOpens_range]
    exact ⟨A.center_source,A.center_target,hP⟩
  obtain ⟨x,hx⟩ := hmem
  refine ⟨x,A.localParamNormalizedFSTensor,hx,A.localParamOnOpens_isEmbedding,?_⟩
  intro y u v
  let D : V n →L[ℝ] V (n+1) := mfderiv (𝓘(ℝ,V n)) 𝓘(ℝ,V (n+1)) A.localParamOnOpens y
  exact (A.localParamNormalizedFSTensor_omega y u v).trans
    (hw12ActualNativeProjectiveFSTensor_omega_eval (A.localParamOnOpens y) (D u) (D v))

#print axioms NativeRegularProjectiveZeroWindow.localParamNormalizedFSTensor
#print axioms NativeRegularProjectiveZeroWindow.localParamNormalizedFSTensor_omega
#print axioms NativeRegularProjectiveZeroWindow.localParamNormalizedFSTensor_hermitian
#print axioms NativeRegularProjectiveZeroWindow.localParamNormalizedFSTensor_omega_original_jet
#print axioms actualRegularProjectiveZero_local_normalizedFS
end CannasHarness.Ch16RegularProjectiveHypersurface
