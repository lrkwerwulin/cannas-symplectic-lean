import CannasHarness.HW23ActualFixedPointExcision
import CannasHarness.HW23ActualInnerBoundaryOrientation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
noncomputable section
open Set Filter Topology ChartedSpace Metric
open scoped Manifold
open CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualFixedPointTangent

theorem audit_actualFixedExcisionAndNativeBoundaryLoops
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [AddAction RadianCircle M]
    (e : E ≃ₗᵢ[ℝ] ℂ)
    (hFinite : ({q : M | ∀ g : RadianCircle, g +ᵥ q = q} : Set M).Finite) :
    let F : Set M := {q : M | ∀ g : RadianCircle, g +ᵥ q = q}
    let c := fun p : M => extChartAt 𝓘(ℝ,E) p
    let C := fun (r : ℝ) (p : M) => (c p).symm '' closedBall (c p p) r
    let A := fun r : ℝ => (⋃ p ∈ F, (c p).symm '' ball (c p p) r)ᶜ
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ R →
      F.PairwiseDisjoint (C r) ∧
      (∀ p ∈ F, IsCompact (C r p) ∧ C r p ∩ F = {p}) ∧
      IsClosed (A r) ∧ Disjoint (A r) F ∧
      frontier (A r) = ⋃ p ∈ F, range (actualClockwiseNativeCircle p e r) := by
  letI : ProperSpace E := e.symm.antilipschitz.properSpace e.symm.continuous e.symm.surjective
  have hF : (actualSurfaceFixedSet M).Finite := hFinite
  obtain ⟨d,hd,hD⟩ := actualFiniteFixedDisks_commonRadius (E := E) hF
  obtain ⟨a,ha,hA⟩ := actualFiniteFixedExcision_frontier (E := E) hF
  refine ⟨min d a,lt_min hd ha,?_⟩
  intro r hr hrd
  obtain ⟨hDis,hGood⟩ := hD r hr (hrd.trans (min_le_left _ _))
  obtain ⟨hClosed,hFar,hFr⟩ := hA r hr (hrd.trans (min_le_right _ _))
  refine ⟨hDis,(fun p hp => ⟨(hGood p hp).2.1,(hGood p hp).2.2.1⟩),
    hClosed,hFar,?_⟩
  change frontier (actualFiniteFixedExcision (E := E) r : Set M) =
    ⋃ p ∈ actualSurfaceFixedSet M, range (actualClockwiseNativeCircle p e r)
  rw [hFr]
  apply iUnion_congr
  intro p
  apply iUnion_congr
  intro _
  exact actualFixedChartSphere_eq_clockwiseRange p e r hr

#print axioms audit_actualFixedExcisionAndNativeBoundaryLoops
