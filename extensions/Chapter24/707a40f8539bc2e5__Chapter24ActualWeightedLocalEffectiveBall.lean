import CannasHarness.Chapter24ActualWeightedLocalEffectivization

/-! Cannas da Silva §24.5. The true affine ball is unchanged under
effectivization: the same radii separate, and its native stabilizer
quotient topology is identified by the literal identity on raw vectors. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 295000

noncomputable section
open Set Function Topology

namespace CannasHarness.Chapter24ActualWeightedLocalEffectiveBall

open Chapter24EffectiveWeightedProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart
  Chapter24ActualWeightedLocalEffectivization

variable {n : ℕ}

theorem actualWeightedResidualBallSeparates_effective_iff (w : Fin n → ℕ) (i : Fin n)
    (hd : 0 < commonWeightGcd w) (v : Transverse i) (r : ℝ) :
    ActualWeightedResidualBallSeparates w i v r ↔
      ActualWeightedResidualBallSeparates (effectiveWeights w) i v r := by
  constructor
  · intro h h' a ha hh'
    obtain ⟨g,hg⟩ := actualWeightedResidual_effectivePower_surjective w i hd h'
    have hga : residualScale w i g a ∈ Metric.ball v r := by
      rwa [← actualWeightedResidual_effectivePower_action w i g a,hg]
    have hfix : residualScale w i g v = v :=
      (actualWeightedAffineStabilizer_mem w i v g).1 (h g a ha hga)
    apply (actualWeightedAffineStabilizer_mem (effectiveWeights w) i v h').2
    rwa [← hg,actualWeightedResidual_effectivePower_action w i g v]
  · intro h g a ha hga
    let g' := actualWeightedResidual_effectivePower w i g
    have hg'a : residualScale (effectiveWeights w) i g' a ∈ Metric.ball v r :=
      (actualWeightedResidual_effectivePower_action w i g a).symm ▸ hga
    have hfix : residualScale (effectiveWeights w) i g' v = v :=
      (actualWeightedAffineStabilizer_mem (effectiveWeights w) i v g').1 (h g' a ha hg'a)
    exact (actualWeightedAffineStabilizer_mem w i v g).2
      ((actualWeightedResidual_effectivePower_action w i g v).symm.trans hfix)

private theorem actualWeightedBall_effectiveOrbit_iff (w : Fin n → ℕ) (i : Fin n)
    (hw : ∀ k, 0 < w k) (hd : 0 < commonWeightGcd w) (v : Transverse i) (r : ℝ)
    (a b : ActualWeightedStabilizerBall i v r) :
    (letI := actualWeightedStabilizerBallAction w i (hw i) v r
     MulAction.orbitRel (actualWeightedAffineStabilizer w i v) (ActualWeightedStabilizerBall i v r) a b) ↔
    (letI := actualWeightedStabilizerBallAction (effectiveWeights w) i (effectiveWeights_pos w hw i) v r
     MulAction.orbitRel (actualWeightedAffineStabilizer (effectiveWeights w) i v)
       (ActualWeightedStabilizerBall i v r) a b) := by
  letI := actualWeightedStabilizerBallAction w i (hw i) v r
  letI : SMul (actualWeightedAffineStabilizer w i v) (ActualWeightedStabilizerBall i v r) :=
    (actualWeightedStabilizerBallAction w i (hw i) v r).toSMul
  letI := actualWeightedStabilizerBallAction (effectiveWeights w) i (effectiveWeights_pos w hw i) v r
  letI : SMul (actualWeightedAffineStabilizer (effectiveWeights w) i v) (ActualWeightedStabilizerBall i v r) :=
    (actualWeightedStabilizerBallAction (effectiveWeights w) i (effectiveWeights_pos w hw i) v r).toSMul
  constructor
  · intro h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    refine MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
      ⟨actualWeightedStabilizer_effectivePower w i v g,Subtype.ext ?_⟩)
    exact (actualWeightedResidual_effectivePower_action w i g.val b.val).trans (congrArg Subtype.val hg)
  · intro h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    obtain ⟨h,hh⟩ := actualWeightedStabilizer_effectivePower_surjective w i hd v g
    refine MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨h,Subtype.ext ?_⟩)
    change residualScale w i h.val b.val = a.val
    rw [← actualWeightedResidual_effectivePower_action w i h.val b.val]
    have he : actualWeightedResidual_effectivePower w i h.val = g.val := congrArg Subtype.val hh
    rw [he]
    exact congrArg Subtype.val hg

/-- The actual two ball quotients by their point stabilizers carry
exactly the same orbit topology, via the unmodified affine vectors. -/
def actualWeightedStabilizerBall_effectiveHomeo (w : Fin n → ℕ) (i : Fin n)
    (hw : ∀ k, 0 < w k) (hd : 0 < commonWeightGcd w) (v : Transverse i) (r : ℝ) :
    ActualWeightedStabilizerBallQuotient w i (hw i) v r ≃ₜ
      ActualWeightedStabilizerBallQuotient (effectiveWeights w) i (effectiveWeights_pos w hw i) v r := by
  letI := actualWeightedStabilizerBallAction w i (hw i) v r
  letI := actualWeightedStabilizerBallAction (effectiveWeights w) i (effectiveWeights_pos w hw i) v r
  have hf := fun (a b : ActualWeightedStabilizerBall i v r) =>
    (actualWeightedBall_effectiveOrbit_iff w i hw hd v r a b).1
  have hg := fun (a b : ActualWeightedStabilizerBall i v r) =>
    (actualWeightedBall_effectiveOrbit_iff w i hw hd v r a b).2
  refine { toEquiv := {
            toFun := Quotient.map id hf
            invFun := Quotient.map id hg
            left_inv := ?_
            right_inv := ?_ }
           continuous_toFun := continuous_quot_map hf continuous_id
           continuous_invFun := continuous_quot_map hg continuous_id }
  · intro q
    exact Quotient.inductionOn q fun _ => rfl
  · intro q
    exact Quotient.inductionOn q fun _ => rfl

theorem actualWeightedStabilizerBall_effectiveHomeo_mk (w : Fin n → ℕ) (i : Fin n)
    (hw : ∀ k, 0 < w k) (hd : 0 < commonWeightGcd w) (v : Transverse i) (r : ℝ)
    (a : ActualWeightedStabilizerBall i v r) :
    actualWeightedStabilizerBall_effectiveHomeo w i hw hd v r
      (actualWeightedStabilizerBallMk w i (hw i) v r a) =
    actualWeightedStabilizerBallMk (effectiveWeights w) i (effectiveWeights_pos w hw i) v r a :=
  rfl

#print axioms actualWeightedResidualBallSeparates_effective_iff
#print axioms actualWeightedStabilizerBall_effectiveHomeo
#print axioms actualWeightedStabilizerBall_effectiveHomeo_mk

end CannasHarness.Chapter24ActualWeightedLocalEffectiveBall
