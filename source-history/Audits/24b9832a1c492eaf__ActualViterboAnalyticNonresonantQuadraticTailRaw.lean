import CannasHarness.Chapter11ViterboActualNonresonantHamiltonianCutoff

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff NNReal ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth
open Ch11ViterboActualNonresonantHamiltonianCutoff
open CannasHarness.Chapter07ActualCompactSpatialCutoff Ch11ViterboActualQuadraticTailGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem ActualViterboAnalyticNonresonantQuadraticTailRaw
    {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K⊆W)
    (g : E→ℝ) (hG : ContDiffOn ℝ ∞ g W) (T : ℝ) (hT : 0<T) :
    ∃ (U : Set E) (H : E→ℝ) (p : E→E) (ell L k : ℝ≥0) (B : ℝ),
      IsOpen U ∧ K⊆U ∧ EqOn H g U ∧ ContDiff ℝ ∞ H ∧
      (∀ x,HasFDerivAt H (innerSL ℝ (p x)) x) ∧ LipschitzWith L p ∧ L<k ∧
      (0:ℝ)<ell ∧ (k:ℝ)+(ell:ℝ)≠0 ∧ (∀ x,‖p x-(ell:ℝ)•x‖≤B) ∧
      (∀ m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T) ∧
      (∀ m : ℤ,(m:ℝ)*(2*Real.pi)≠(ell:ℝ)*T) ∧
      ∃ C : Set E,IsCompact C ∧ C⊆W ∧
        ∀ x∉C, H x=((ell:ℝ)/2)*‖x‖^2 ∧ p x=(ell:ℝ)•x :=
  actual_viterbo_analytic_hamiltonian_initialization hK hW hKW g hG T hT

#print axioms ActualViterboAnalyticNonresonantQuadraticTailRaw
end CannasHarness.Smooth
