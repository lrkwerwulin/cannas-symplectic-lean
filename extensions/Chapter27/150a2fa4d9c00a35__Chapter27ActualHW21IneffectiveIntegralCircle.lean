import CannasHarness.Chapter27ActualHW21OriginalRealMomentFlow
import CannasHarness.Chapter27ActualCirclePeriodizationSubgroup

/-! A missing real moment direction on the actual original manifold
produces an actual nontrivial integral circle acting globally trivially.
No rational null direction is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HW21Ineffective
open Ch27HW21ArbitraryFixed Ch27HW21RealHessian Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance : ChartedSpace D T := standardCircleProductChartedSpace K

/-- Entire true period-one integral circle in the closure of the genuine
one-parameter group for an arbitrary nonzero real direction. -/
theorem hw21RealClosure_contains_integralCircle (x : K → ℝ) (hx : x ≠ 0) :
    ∃ k : K → ℤ, k ≠ 0 ∧ ∀ z : Circle, (fun i => z ^ (k i)) ∈ hw21RealClosureGroup x := by
  let H := hw21RealClosureGroup x
  let A := actualTorusClosedLift H
  have hH : IsClosed (H : Set T) := (hw21RealLineGroup x).isClosed_topologicalClosure
  have hA : IsClosed (A : Set (K → ℝ)) := actual_torus_lift_closed H hH
  have hZ (k : K → ℤ) : realIntegerLatticePoint k ∈ A := by
    change actualTorusPeriodization (realIntegerLatticePoint k) ∈ H
    rw [actualTorusPeriodization_integer]
    exact H.one_mem
  have hX : x ∈ fullRealLineSpace A := by
    intro t
    change hw21RealLine x t ∈ H
    exact hw21RealLine_mem_closure x t
  obtain ⟨k,hk,hkL⟩ := actual_closed_lift_real_line_has_integer_line A hA hZ ⟨x,hx,hX⟩
  refine ⟨k,hk,?_⟩
  intro z
  obtain ⟨t,ht⟩ := periodOneCircle_surjective_open.1 z
  have hv : actualTorusPeriodization (t • realIntegerLatticePoint k) ∈ H := hkL t
  have he : actualTorusPeriodization (t • realIntegerLatticePoint k) = fun i => z ^ (k i) := by
    funext i
    change Circle.exp (2 * Real.pi * (t * (k i : ℝ))) = z ^ (k i)
    change Circle.exp (2 * Real.pi * t) = z at ht
    rw [← ht,← Circle.exp_intCast_mul]
    congr 1
    ring
  exact he ▸ hv

/-- A zero original moment differential in one nonzero Lie direction
forces a nonzero integral circle to fix every original point. -/
theorem hw21ActualIneffectiveMoment_integralCircle
    (ψ : SmoothAction D T E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (X : D) (hX : X ≠ 0)
    (hzero : ∀ p : M, (mfderiv IM IR (fun q : M => μ q X) p : E →L[ℝ] ℝ) = 0) :
    ∃ k : K → ℤ, k ≠ 0 ∧ ∀ (z : Circle) (p : M), ψ.action (fun i => z ^ (k i)) p = p := by
  obtain ⟨x,rfl⟩ := (actualStockPeriodExponentialJet_bijective (K := K)).2 X
  have hx : x ≠ 0 := by
    intro he
    apply hX
    rw [he,map_zero]
  obtain ⟨k,hk,h⟩ := hw21RealClosure_contains_integralCircle x hx
  refine ⟨k,hk,?_⟩
  intro z p
  have hp := (hw21RealMomentCritical_actual ψ w μ hμ x p).mp (hzero p)
  exact hp ⟨_,h z⟩

#print axioms hw21RealClosure_contains_integralCircle
#print axioms hw21ActualIneffectiveMoment_integralCircle
end CannasHarness.Smooth.Ch27HW21Ineffective
