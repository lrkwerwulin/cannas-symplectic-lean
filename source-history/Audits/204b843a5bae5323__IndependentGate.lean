import CannasHarness.Chapter30ActualSmoothCompleteAutonomousFlow

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

noncomputable section
open Set Function Topology Metric Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ModelWithCorners.prod IE IR

theorem raw_actual_signed_native_smooth_germ_without_complete_ambient
    (V : SmoothVectorField E M) (p : M) :
    ∃ W : Set M, IsOpen W ∧ p∈W ∧ ∃ d > (0:ℝ), ∃ Φ : M×ℝ → M,
      ContMDiffOn IP IE ∞ Φ (W ×ˢ Ioo (-d) d) ∧
      (∀ x∈W, Φ (x,0)=x) ∧
      ∀ x∈W, IsMIntegralCurveOn (I:=IE) (fun t => Φ (x,t)) V.atPoint (Ioo (-d) d) :=
  exists_actual_native_smooth_autonomous_germ V p

variable [T2Space M]

/-- No compactness of the ambient M, no smooth-flow premise, and both
joint smoothness and correct original all-time trajectory required. -/
theorem raw_actual_compact_support_joint_smooth_flow_and_law
    (V : SmoothVectorField E M) (hK : IsCompact (closure {p | V.atPoint p≠0})) :
    ∃ P : M×ℝ → M, ContMDiff IP IE ∞ P ∧
      (∀ p, P (p,0)=p) ∧
      (∀ p, IsMIntegralCurve (I:=IE) (fun t => P (p,t)) V.atPoint) ∧
      ∀ p s t, P (p,s+t)=P (P (p,t),s) := by
  obtain ⟨P,hP⟩ := actual_native_smooth_compactly_supported_complete_flow V hK
  exact ⟨P.eval,hP,P.zero,P.derivative,P.time_add⟩

/-- Smooth time-t and inverse-time evaluation for each fixed actual
time, without dropping the true inverse identities or all-time scope. -/
theorem raw_actual_compact_support_two_smooth_inverse_times
    (V : SmoothVectorField E M) (hK : IsCompact (closure {p | V.atPoint p≠0})) (t : ℝ) :
    ∃ F G : M → M, ContMDiff IE IE ∞ F ∧ ContMDiff IE IE ∞ G ∧
      LeftInverse G F ∧ RightInverse G F := by
  obtain ⟨P,hP⟩ := actual_native_smooth_compactly_supported_complete_flow V hK
  let A := P.timeHomeomorph t
  exact ⟨A,A.symm,hP.comp (contMDiff_id.prodMk contMDiff_const),
    hP.comp (contMDiff_id.prodMk contMDiff_const),A.left_inv,A.right_inv⟩

#print axioms raw_actual_signed_native_smooth_germ_without_complete_ambient
#print axioms raw_actual_compact_support_joint_smooth_flow_and_law
#print axioms raw_actual_compact_support_two_smooth_inverse_times
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
