import CannasHarness.Chapter16ActualRegularHypersurfaceParamJet

/-! The image of the genuine local projective parameter derivative
is exactly the kernel of the native derivative of the original
dehomogenized equation, on the same actual complex tangent fiber. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
noncomputable section
open Set Function ContinuousLinearMap
open scoped Manifold Topology ContDiff
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "W" => fun n : ℕ => V n × ℂ
local notation "C" => ordinaryStdChart
@[reducible] local instance instHypersurfaceEquationJetAtlas (d : ℕ) : ChartedSpace (V d) (Q d) :=
  actualOrdinaryProjectiveChartedSpace d
local instance instHypersurfaceEquationJetManifold (d : ℕ) : IsManifold 𝓘(ℂ,V d) ω (Q d) :=
  actualOrdinaryProjective_isManifold d

variable {n k : ℕ}
local notation "I" => 𝓘(ℂ,V (n+1))
local notation "J" => 𝓘(ℂ,W n)
local notation "H" => 𝓘(ℂ,V n)

section Canonical

variable (P : ActualHomogeneousPolynomial (n+2) k) (p : Q (n+1))
  (i : Fin (n+2)) (j : Fin (n+1)) (hp : p ∈ (C i).source)
  (h : fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p)
      (Pi.single j (1 : ℂ)) ≠ 0)

local notation "A" => actualNativeRegularProjectiveZeroWindow P p i j hp h

/-- Actual equation, not just equality of two zero sets. The second
coordinate of the original verified IFT chart is the scalar polynomial. -/
theorem actualNativeRegularProjectiveZeroWindow_chart_snd (q : Q (n+1)) :
    ((A).chart q).2 = actualHomogeneousDehomogenize P i (C i q) := by
  let S := actualAffineNormalSplit j
  change actualHomogeneousDehomogenize P i (S.symm (S (C i q))) =
    actualHomogeneousDehomogenize P i (C i q)
  rw [S.symm_apply_apply]

theorem actualNativeRegularProjectiveZeroWindow_chart_snd_mfderiv (q : Q (n+1))
    (hq : q ∈ (A).chart.source) :
    mfderiv I 𝓘(ℂ,ℂ) (actualHomogeneousDehomogenize P i ∘ (C i : Q (n+1) → V (n+1))) q =
      (ContinuousLinearMap.snd ℂ (V n) ℂ).comp (mfderiv I J (A).chart q) := by
  let R := ContinuousLinearMap.snd ℂ (V n) ℂ
  have hR : HasMFDerivAt J 𝓘(ℂ,ℂ) (Prod.snd : W n → ℂ) ((A).chart q) R :=
    R.hasFDerivAt.hasMFDerivAt
  have hd := (hR.comp q ((A).forward_mdifferentiableAt hq).hasMFDerivAt).mfderiv
  have he : (Prod.snd : W n → ℂ) ∘ ((A).chart : Q (n+1) → W n) =
      actualHomogeneousDehomogenize P i ∘ (C i : Q (n+1) → V (n+1)) :=
    funext (actualNativeRegularProjectiveZeroWindow_chart_snd P p i j hp h)
  rw [← he]
  exact hd

/-- Actual image is the native kernel of the original defining equation.
The domain is the true open slice of the same IFT window, not an arbitrary graph. -/
theorem actualNativeRegularProjectiveZeroWindow_param_mfderiv_range_eq_kernel
    (x : V n) (hx : x ∈ (A).slice) :
    LinearMap.range (mfderiv H I (A).localParam x).toLinearMap =
      LinearMap.ker
        (mfderiv I 𝓘(ℂ,ℂ) (actualHomogeneousDehomogenize P i ∘ (C i : Q (n+1) → V (n+1)))
          ((A).localParam x)).toLinearMap := by
  ext u
  change u ∈ Set.range (mfderiv H I (A).localParam x) ↔
    (show ℂ from
      mfderiv I 𝓘(ℂ,ℂ) (actualHomogeneousDehomogenize P i ∘ (C i : Q (n+1) → V (n+1)))
        ((A).localParam x) u) = 0
  rw [actualNativeRegularProjectiveZeroWindow_chart_snd_mfderiv P p i j hp h
    ((A).localParam x) ((A).localParam_exact hx).1]
  exact (A).localParam_mfderiv_range_iff_chart_snd hx u

end Canonical

#print axioms actualNativeRegularProjectiveZeroWindow_chart_snd
#print axioms actualNativeRegularProjectiveZeroWindow_chart_snd_mfderiv
#print axioms actualNativeRegularProjectiveZeroWindow_param_mfderiv_range_eq_kernel
end CannasHarness.Ch16RegularProjectiveHypersurface
