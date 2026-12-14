import CannasHarness.Chapter16ActualProjectiveHypersurfaceNativeKernel
import CannasHarness.Chapter16ActualNativeProjectiveHypersurfacePivotRegularity

/-! The actual complex local immersion has image equal to the native
equation kernel in every genuine projective pivot containing this point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
noncomputable section
open Set Function
open scoped Manifold Topology ContDiff
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance instCommonKernelAtlas (d : ℕ) : ChartedSpace (V d) (Q d) :=
  actualOrdinaryProjectiveChartedSpace d

variable {n k : ℕ}
local notation "I" => 𝓘(ℂ,V (n+1))
local notation "H" => 𝓘(ℂ,V n)

section Canonical

variable (P : ActualHomogeneousPolynomial (n+2) k) (p : Q (n+1))
  (i : Fin (n+2)) (j : Fin (n+1)) (hp : p ∈ (C i).source)
  (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p)
      (Pi.single j (1 : ℂ)) ≠ 0)

local notation "A" => actualNativeRegularProjectiveZeroWindow P p i j hp h

theorem actualNativeRegularProjectiveZeroWindow_chart_source_subset_pivot :
    (A).chart.source ⊆ (C i).source := by
  intro q hq
  dsimp only [actualNativeRegularProjectiveZeroWindow] at hq
  rw [OpenPartialHomeomorph.trans_source] at hq
  exact hq.1

theorem actualNativeRegularProjectiveZeroWindow_param_mfderiv_common_native_kernel
    (x : V n) (hx : x ∈ (A).slice) (l : Fin (n+2))
    (hl : (A).localParam x ∈ (C l).source) :
    LinearMap.range (mfderiv H I (A).localParam x).toLinearMap =
      LinearMap.ker (mfderiv I 𝓘(ℂ,ℂ)
        (actualHomogeneousDehomogenize P l ∘ (C l : Q (n+1) → V (n+1)))
        ((A).localParam x)).toLinearMap := by
  let q := (A).localParam x
  have hq := (A).localParam_exact hx
  have hi : q ∈ (C i).source :=
    actualNativeRegularProjectiveZeroWindow_chart_source_subset_pivot P p i j hp h hq.1
  have hz : q ∈ actualHomogeneousProjectiveZero P := hq.2.2
  rw [actualNativeRegularProjectiveZeroWindow_param_mfderiv_range_eq_kernel P p i j hp h x hx,
    actualNativeProjectiveDehomCovector_mfderiv P i q hi,
    actualNativeProjectiveDehomCovector_mfderiv P l q hl]
  apply SetLike.ext
  intro u
  exact (actualNativeProjectiveDehomCovector_same_kernel P i l q hi hl hz u).symm

end Canonical

#print axioms actualNativeRegularProjectiveZeroWindow_chart_source_subset_pivot
#print axioms actualNativeRegularProjectiveZeroWindow_param_mfderiv_common_native_kernel
end CannasHarness.Ch16RegularProjectiveHypersurface
