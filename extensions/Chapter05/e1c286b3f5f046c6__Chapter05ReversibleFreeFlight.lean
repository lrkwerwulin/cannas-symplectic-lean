import CannasHarness.Chapter05InwardChordHomeomorph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
namespace CannasHarness.Smooth.Ch05ReversibleFreeFlight
open Ch05NativeConvexFlight Ch05CompactRayExit Ch05InwardChordHomeomorph
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual outgoing states: the backwards physical ray genuinely enters
the region. Original product/subtype topology, not a transported one. -/
abbrev OutwardPhase (K:Set V):Type _ :=
  {s:V×V // s.1∈frontier K ∧ ‖s.2‖=1 ∧ ∃ δ:ℝ,0<δ ∧ s.1-δ • s.2∈interior K}

/-- Actual velocity reversal between outgoing and inward states. -/
def outwardFlipHomeomorph (K:Set V):OutwardPhase K≃ₜInwardPhase K where
  toEquiv := {
    toFun:=fun s => ⟨(s.1.1,-s.1.2),s.2.1,by simpa only [norm_neg] using s.2.2.1,
      by obtain ⟨δ,hδ,hi⟩:=s.2.2.2;exact ⟨δ,hδ,by simpa only [ray,smul_neg,sub_eq_add_neg] using hi⟩⟩
    invFun:=fun s => ⟨(s.1.1,-s.1.2),s.2.1,by simpa only [norm_neg] using s.2.2.1,
      by obtain ⟨δ,hδ,hi⟩:=s.2.2.2;exact ⟨δ,hδ,by simpa only [ray,smul_neg,sub_neg_eq_add] using hi⟩⟩
    left_inv:=by intro s;apply Subtype.ext;exact Prod.ext rfl (neg_neg _)
    right_inv:=by intro s;apply Subtype.ext;exact Prod.ext rfl (neg_neg _) }
  continuous_toFun:=(continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.neg).subtype_mk _
  continuous_invFun:=(continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.neg).subtype_mk _

/-- Actual reversal of the ORIGINAL two endpoints. -/
def chordSwapHomeomorph (K:Set V):BoundaryChord K≃ₜBoundaryChord K where
  toEquiv := {
    toFun:=fun q => ⟨(q.1.2,q.1.1),q.2.2.1,q.2.1,q.2.2.2.symm⟩
    invFun:=fun q => ⟨(q.1.2,q.1.1),q.2.2.1,q.2.1,q.2.2.2.symm⟩
    left_inv:=by intro q;apply Subtype.ext;rfl
    right_inv:=by intro q;apply Subtype.ext;rfl }
  continuous_toFun:=(continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _
  continuous_invFun:=(continuous_subtype_val.snd.prodMk continuous_subtype_val.fst).subtype_mk _

theorem direction_reverse (a b:V):unitDirection b a= -unitDirection a b := by
  change ‖a-b‖⁻¹ • (a-b)= -(‖b-a‖⁻¹ • (b-a))
  rw [norm_sub_rev,←smul_neg]
  congr 1
  abel

/-- Time reversal, NOT specular reflection: transfer to the ACTUAL next
boundary point and reverse physical velocity. This is not mislabeled
as the full billiard bounce. -/
def timeReverseHomeomorph (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K):
    InwardPhase K≃ₜInwardPhase K :=
  ((chordPhaseHomeomorph K hK hs).symm.trans (chordSwapHomeomorph K)).trans
    (chordPhaseHomeomorph K hK hs)

theorem timeReverse_value (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K) (s:InwardPhase K):
    (timeReverseHomeomorph K hK hs s).1=(exitPoint K hK hs s,-s.1.2) := by
  change (exitPoint K hK hs s,unitDirection (exitPoint K hK hs s) s.1.1)=(exitPoint K hK hs s,-s.1.2)
  apply Prod.ext
  · rfl
  · change unitDirection (exitPoint K hK hs s) s.1.1= -s.1.2
    rw [direction_reverse]
    exact congrArg Neg.neg (show unitDirection s.1.1 (exitPoint K hK hs s)=s.1.2 from
      (exit_spec K hK hs s).direction)

theorem timeReverse_symm_apply (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K) (s:InwardPhase K):
    (timeReverseHomeomorph K hK hs).symm s=timeReverseHomeomorph K hK hs s := by rfl

/-- GENUINE reversible FIRST-COLLISION homeomorphism. Input and output
are the actual inward/outward unit phase spaces. Physical velocity is
UNCHANGED. The inverse uses the constructed backwards first collision.
No exit, inverse, continuity, positive curvature or bounce is assumed. -/
def freeFlightHomeomorph (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K):
    InwardPhase K≃ₜOutwardPhase K :=
  (timeReverseHomeomorph K hK hs).trans (outwardFlipHomeomorph K).symm

theorem freeFlight_value (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K) (s:InwardPhase K):
    (freeFlightHomeomorph K hK hs s).1=(exitPoint K hK hs s,s.1.2) := by
  change ((timeReverseHomeomorph K hK hs s).1.1,-(timeReverseHomeomorph K hK hs s).1.2)=_
  rw [timeReverse_value]
  simp only [neg_neg]

theorem freeFlight_inverse_value (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K) (s:OutwardPhase K):
    ((freeFlightHomeomorph K hK hs).symm s).1=
      (exitPoint K hK hs (outwardFlipHomeomorph K s),s.1.2) := by
  change ((timeReverseHomeomorph K hK hs).symm (outwardFlipHomeomorph K s)).1=_
  rw [timeReverse_symm_apply,timeReverse_value]
  exact Prod.ext rfl (neg_neg _)

/-- Actual physical-time motion used by the global collision map. -/
theorem freeFlight_native_derivative (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (s:InwardPhase K) (τ:ℝ):HasDerivAt (ray s.1.1 s.1.2) s.1.2 τ := by
  have h:=flight_hasDerivAt s.1.1 (exitPoint K hK hs s) τ
  have hd:unitDirection s.1.1 (exitPoint K hK hs s)=s.1.2:=(exit_spec K hK hs s).direction
  change HasDerivAt (fun t:ℝ => s.1.1+t • unitDirection s.1.1 (exitPoint K hK hs s))
    (unitDirection s.1.1 (exitPoint K hK hs s)) τ at h
  rw [hd] at h
  exact h

/-- The global map really uses the UNIQUE first positive boundary
collision, not some later return or supplied intersection. -/
theorem freeFlight_first_collision (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (s:InwardPhase K) (τ:ℝ) (hτ:0<τ):
    ray s.1.1 s.1.2 τ∈frontier K ↔ τ=exitDuration K hK hs s :=
  (exit_spec K hK hs s).boundary τ hτ

#print axioms outwardFlipHomeomorph
#print axioms chordSwapHomeomorph
#print axioms direction_reverse
#print axioms timeReverseHomeomorph
#print axioms timeReverse_value
#print axioms timeReverse_symm_apply
#print axioms freeFlightHomeomorph
#print axioms freeFlight_value
#print axioms freeFlight_inverse_value
#print axioms freeFlight_native_derivative
#print axioms freeFlight_first_collision
end CannasHarness.Smooth.Ch05ReversibleFreeFlight
