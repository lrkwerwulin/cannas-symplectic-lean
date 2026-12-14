import CannasHarness.Chapter23ActualCircleBundleFullOverlap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Literal radian circle, genuine quotient charted space and exact
forward and reverse open overlap cylinders. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set IsManifold
open scoped Topology ContDiff Manifold

namespace CannasHarness.Ch23CircleBundleFullOverlapRAW
open Ch23CircleAdaptedLocalIFT Ch23CircleAdaptedQuotientEta Ch23CircleBundleCocycle
  Ch23CircleBundleProductTransition Ch23CircleBundleFullOverlap Smooth.Chapter23NativeAddCircleAtlas

local notation "P" => (2 * Real.pi)
local notation "C" => (AddCircle (2 * Real.pi))
local notation "G" => (Multiplicative (AddCircle (2 * Real.pi)))
local notation "E" => (Fin 2 → ℝ)
private theorem positive_radian_period : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos

abbrev ActualRadianQuotient (μ : (Fin 4 → ℝ) → ℝ) [MulAction G {x : Fin 4 → ℝ // μ x = 0}] :=
  Quotient (MulAction.orbitRel G {x : Fin 4 → ℝ // μ x = 0})

theorem literal_radian_entire_two_way_bundle_overlap
    (μ : (Fin 4 → ℝ) → ℝ) [MulAction G (Fin 4 → ℝ)] [MulAction G {x : Fin 4 → ℝ // μ x = 0}]
    [ChartedSpace E (ActualRadianQuotient μ)] [IsManifold 𝓘(ℝ,E) ∞ (ActualRadianQuotient μ)]
    (A B : RestrictedSection P μ)
    (hA : A.chart ∈ atlas E (ActualRadianQuotient μ))
    (hB : B.chart ∈ atlas E (ActualRadianQuotient μ))
    (sA : SweepCover A) (sB : SweepCover B)
    (hAct : letI := actualAddCircleChartedSpace P positive_radian_period
      ContMDiff (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,Fin 4 → ℝ)) 𝓘(ℝ,Fin 4 → ℝ) ∞
        (fun z : C × (Fin 4 → ℝ) ↦ (Multiplicative.ofAdd z.1 : G) • z.2))
    (hRest : ∀ (g : G) (x : {x : Fin 4 → ℝ // μ x = 0}), (g • x).val = g • x.val)
    (hFree : ∀ (x : {x : Fin 4 → ℝ // μ x = 0}) (g : G), g • x = x → g = 1) :
    letI := actualAddCircleChartedSpace P positive_radian_period
    let I := ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
    let U (X Y : RestrictedSection P μ) : Set (C × E) := {z |
      z.2 ∈ (X.chart.symm.trans Y.chart).source ∧
        z.2 ∈ X.domain ∧ Y.chart (X.chart.symm z.2) ∈ Y.domain}
    ∃ e : OpenPartialHomeomorph (C × E) (C × E),
      e.source = U A B ∧ e.target = U B A ∧
      (e : C × E → C × E) = (fun z ↦ (z.1 - phase A B z.2,B.chart (A.chart.symm z.2))) ∧
      (e.symm : C × E → C × E) = (fun z ↦ (z.1 - phase B A z.2,A.chart (B.chart.symm z.2))) ∧
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target :=
  actual_overlap_smooth_partial_inverse A B hA hB sA sB positive_radian_period hAct hRest hFree

#print axioms literal_radian_entire_two_way_bundle_overlap
end CannasHarness.Ch23CircleBundleFullOverlapRAW
