import CannasHarness.Chapter05ReversibleFreeFlight
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
namespace CannasCollisionRaw
open CannasHarness.Smooth
open Ch05NativeConvexFlight Ch05CompactRayExit Ch05InwardChordHomeomorph Ch05ReversibleFreeFlight
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem raw_exists_actual_exit (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (p v:V) (hp:p∈frontier K) (hv:‖v‖=1)
    (hin:∃ δ:ℝ,0<δ ∧ ray p v δ∈interior K):
    ∃ L:ℝ,PositiveRayExit K p v L := exists_positive_ray_exit K hK hs p v hp hv hin

theorem raw_unique_boundary_time (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (p v:V) (hp:p∈frontier K) (hv:‖v‖=1)
    (hin:∃ δ:ℝ,0<δ ∧ ray p v δ∈interior K):
    ∃! L:ℝ,0<L ∧ ray p v L∈frontier K := by
  obtain ⟨L,hL⟩:=exists_positive_ray_exit K hK hs p v hp hv hin
  exact ⟨L,⟨hL.positive,hL.endpoint⟩,fun τ hτ => (hL.boundary τ hτ.1).1 hτ.2⟩

theorem raw_full_ray_occupancy (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (s:InwardPhase K) (τ:ℝ) (hτ:0≤τ):
    ray s.1.1 s.1.2 τ∈K ↔ τ≤exitDuration K hK hs s := (exit_spec K hK hs s).occupancy τ hτ

theorem raw_inside_until_first_exit (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (s:InwardPhase K) (τ:ℝ) (hτ:τ∈Ioo 0 (exitDuration K hK hs s)):
    ray s.1.1 s.1.2 τ∈interior K := (exit_spec K hK hs s).inside τ hτ

theorem raw_joint_time_continuity (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K):
    Continuous (exitDuration K hK hs) := continuous_exitDuration K hK hs

theorem raw_joint_point_continuity (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K):
    Continuous (exitPoint K hK hs) := continuous_exitPoint K hK hs

theorem raw_actual_chord_homeomorphism (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K):
    ∃ h:BoundaryChord K≃ₜInwardPhase K,
      ∀ q,(h q).1=(q.1.1,unitDirection q.1.1 q.1.2) :=
  ⟨chordPhaseHomeomorph K hK hs,fun _ => rfl⟩

theorem raw_actual_collision_homeomorphism (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K):
    ∃ h:InwardPhase K≃ₜOutwardPhase K,
      ∀ s,(h s).1=(exitPoint K hK hs s,s.1.2) :=
  ⟨freeFlightHomeomorph K hK hs,fun s => freeFlight_value K hK hs s⟩

theorem raw_actual_inverse_formula (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (s:OutwardPhase K):
    ((freeFlightHomeomorph K hK hs).symm s).1=
      (exitPoint K hK hs (outwardFlipHomeomorph K s),s.1.2) :=
  freeFlight_inverse_value K hK hs s

theorem raw_inverse_identities (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K):
    (∀ s:InwardPhase K,(freeFlightHomeomorph K hK hs).symm (freeFlightHomeomorph K hK hs s)=s) ∧
      (∀ s:OutwardPhase K,freeFlightHomeomorph K hK hs ((freeFlightHomeomorph K hK hs).symm s)=s) :=
  ⟨(freeFlightHomeomorph K hK hs).symm_apply_apply,(freeFlightHomeomorph K hK hs).apply_symm_apply⟩

theorem raw_velocity_and_unit_speed (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (s:InwardPhase K):
    (freeFlightHomeomorph K hK hs s).1.2=s.1.2 ∧ ‖(freeFlightHomeomorph K hK hs s).1.2‖=1 :=
  by
    have hv:=congrArg (fun q:V×V => q.2) (freeFlight_value K hK hs s)
    exact ⟨hv,(freeFlightHomeomorph K hK hs s).2.2.1⟩

theorem raw_physical_derivative (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (s:InwardPhase K) (τ:ℝ):HasDerivAt (ray s.1.1 s.1.2) s.1.2 τ :=
  freeFlight_native_derivative K hK hs s τ

theorem raw_first_positive_collision (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (s:InwardPhase K) (τ:ℝ) (hτ:0<τ):
    ray s.1.1 s.1.2 τ∈frontier K ↔ τ=exitDuration K hK hs s :=
  freeFlight_first_collision K hK hs s τ hτ

theorem raw_exact_chord_endpoint (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (q:BoundaryChord K):exitPoint K hK hs (chordToInward K hK hs q)=q.1.2 :=
  chord_exitPoint K hK hs q

theorem raw_time_reversal_not_bounce (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (s:InwardPhase K):
    (timeReverseHomeomorph K hK hs s).1.2= -s.1.2 ∧ (freeFlightHomeomorph K hK hs s).1.2=s.1.2 :=
  by
    have hr:=congrArg (fun q:V×V => q.2) (timeReverse_value K hK hs s)
    have hf:=congrArg (fun q:V×V => q.2) (freeFlight_value K hK hs s)
    exact ⟨hr,hf⟩

theorem raw_empty_body:Nonempty (InwardPhase (∅:Set V)≃ₜOutwardPhase (∅:Set V)) :=
  ⟨freeFlightHomeomorph ∅ isCompact_empty strictConvex_empty⟩

#print axioms raw_exists_actual_exit
#print axioms raw_unique_boundary_time
#print axioms raw_full_ray_occupancy
#print axioms raw_inside_until_first_exit
#print axioms raw_joint_time_continuity
#print axioms raw_joint_point_continuity
#print axioms raw_actual_chord_homeomorphism
#print axioms raw_actual_collision_homeomorphism
#print axioms raw_actual_inverse_formula
#print axioms raw_inverse_identities
#print axioms raw_velocity_and_unit_speed
#print axioms raw_physical_derivative
#print axioms raw_first_positive_collision
#print axioms raw_exact_chord_endpoint
#print axioms raw_time_reversal_not_bounce
#print axioms raw_empty_body
end CannasCollisionRaw
