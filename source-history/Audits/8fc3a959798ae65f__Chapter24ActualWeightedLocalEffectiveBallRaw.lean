import CannasHarness.Chapter24ActualWeightedLocalEffectiveBall

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Function Topology

namespace CannasHarness.RawChapter24ActualWeightedLocalEffectiveBall

open Chapter24EffectiveWeightedProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedLocalEffectivization Chapter24ActualWeightedLocalEffectiveBall

/-- Same actual pivot-one ball: divide out the common root of unity
kernel at the literal point stabilizer and get the exact same native
orbit topology on the same affine representatives. -/
theorem raw_actual_weighted_same_ball_effectivization
    {n : ℕ} (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (i : Fin n)
    (v : Transverse i) (r : ℝ) :
    let φ := actualWeightedStabilizer_effectivePower w i v
    ∃ (eK : φ.ker ≃* rootsOfUnity (commonWeightGcd w) ℂ)
      (eG : actualWeightedAffineStabilizer w i v ⧸ φ.ker ≃*
        actualWeightedAffineStabilizer (effectiveWeights w) i v)
      (eB : ActualWeightedStabilizerBallQuotient w i (hw i) v r ≃ₜ
        ActualWeightedStabilizerBallQuotient (effectiveWeights w) i (effectiveWeights_pos w hw i) v r),
      (∀ k : φ.ker, (eK k).val = k.val.val.val) ∧
      Surjective φ ∧
      (∀ g : actualWeightedAffineStabilizer w i v,
        (eG (QuotientGroup.mk g)).val.val = g.val.val ^ commonWeightGcd w) ∧
      (ActualWeightedResidualBallSeparates w i v r ↔
        ActualWeightedResidualBallSeparates (effectiveWeights w) i v r) ∧
      ∀ a : ActualWeightedStabilizerBall i v r,
        eB (actualWeightedStabilizerBallMk w i (hw i) v r a) =
          actualWeightedStabilizerBallMk (effectiveWeights w) i (effectiveWeights_pos w hw i) v r a := by
  have hd := commonWeightGcd_pos w (Nat.zero_lt_of_lt i.isLt) hw
  refine ⟨actualWeightedStabilizerPower_kerEquiv w i v,actualWeightedStabilizerPower_quotientEquiv w i hd v,
    actualWeightedStabilizerBall_effectiveHomeo w i hw hd v r,actualWeightedStabilizerPower_kerEquiv_unit w i v,
    actualWeightedStabilizer_effectivePower_surjective w i hd v,?_,
    actualWeightedResidualBallSeparates_effective_iff w i hd v r,
    actualWeightedStabilizerBall_effectiveHomeo_mk w i hw hd v r⟩
  intro g
  rw [actualWeightedStabilizerPower_quotientEquiv_mk,actualWeightedStabilizer_effectivePower_unit]

#print axioms raw_actual_weighted_same_ball_effectivization

end CannasHarness.RawChapter24ActualWeightedLocalEffectiveBall
