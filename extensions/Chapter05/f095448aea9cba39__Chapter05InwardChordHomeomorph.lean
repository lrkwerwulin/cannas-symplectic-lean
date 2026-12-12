import CannasHarness.Chapter05CompactRayExit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
namespace CannasHarness.Smooth.Ch05InwardChordHomeomorph
open Ch05NativeConvexFlight Ch05CompactRayExit
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual oriented noncolliding boundary chords, with the ORIGINAL
inherited product/subtype topology. -/
abbrev BoundaryChord (K:Set V):Type _ :=
  {q:V×V // q.1∈frontier K ∧ q.2∈frontier K ∧ q.1≠q.2}

/-- Actual unit inward boundary states, with inherited topology. Inward
means genuine interior entry, NOT an assumed exit/collision witness. -/
abbrev InwardPhase (K:Set V):Type _ :=
  {s:V×V // s.1∈frontier K ∧ ‖s.2‖=1 ∧ ∃ δ:ℝ,0<δ ∧ ray s.1 s.2 δ∈interior K}

def exitDuration (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K) (s:InwardPhase K):ℝ :=
  Classical.choose (exists_positive_ray_exit K hK hs s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2)

theorem exit_spec (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K) (s:InwardPhase K):
    PositiveRayExit K s.1.1 s.1.2 (exitDuration K hK hs s) :=
  Classical.choose_spec (exists_positive_ray_exit K hK hs s.1.1 s.1.2 s.2.1 s.2.2.1 s.2.2.2)

def exitPoint (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K) (s:InwardPhase K):V :=
  ray s.1.1 s.1.2 (exitDuration K hK hs s)

theorem position_ne_exit (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K) (s:InwardPhase K):
    s.1.1≠exitPoint K hK hs s := by
  intro heq
  have hlen:‖exitPoint K hK hs s-s.1.1‖=exitDuration K hK hs s:=(exit_spec K hK hs s).length
  rw [←heq,sub_self,norm_zero] at hlen
  linarith [(exit_spec K hK hs s).positive]

/-- True joint continuity of the CONSTRUCTED first positive collision
time. Lower bounds follow interior entry at each earlier time; upper
bounds follow actual exterior membership at each later time. -/
theorem continuous_exitDuration (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K):
    Continuous (exitDuration K hK hs) := by
  have hRay (τ:ℝ):Continuous (fun s:InwardPhase K => ray s.1.1 s.1.2 τ) := by unfold ray;fun_prop
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases ha0:0<a
    · have hi:ray s.1.1 s.1.2 a∈interior K:=(exit_spec K hK hs s).inside a ⟨ha0,ha⟩
      have hn:{r:InwardPhase K | ray r.1.1 r.1.2 a∈interior K}∈𝓝 s :=
        (hRay a).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi)
      filter_upwards [hn] with r hr
      have hle:a≤exitDuration K hK hs r:=
        (exit_spec K hK hs r).maximum a ha0.le (interior_subset hr)
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hf:ray r.1.1 r.1.2 a∈frontier K := by rw [heq];exact (exit_spec K hK hs r).endpoint
      exact hf.2 hr
    · exact Filter.Eventually.of_forall (fun r => lt_of_le_of_lt (le_of_not_gt ha0) (exit_spec K hK hs r).positive)
  · intro b hb
    have hb0:0<b:=lt_trans (exit_spec K hK hs s).positive hb
    have ho:ray s.1.1 s.1.2 b∈Kᶜ := by
      intro h
      have hm:=(exit_spec K hK hs s).maximum b hb0.le h
      linarith
    have hn:{r:InwardPhase K | ray r.1.1 r.1.2 b∈Kᶜ}∈𝓝 s :=
      (hRay b).continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds ho)
    filter_upwards [hn] with r hr
    by_contra hnot
    exact hr (((exit_spec K hK hs r).occupancy b hb0.le).2 (le_of_not_gt hnot))

/-- The actual chosen collision POINT is jointly continuous as well. -/
theorem continuous_exitPoint (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K):
    Continuous (exitPoint K hK hs) := by
  unfold exitPoint ray
  exact continuous_subtype_val.fst.add ((continuous_exitDuration K hK hs).smul continuous_subtype_val.snd)

/-- The true chord-to-inward-state map; true interior entry is derived
from strict convexity rather than assumed. -/
def chordToInward (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (q:BoundaryChord K):InwardPhase K := by
  let L:=‖q.1.2-q.1.1‖
  have hL:0<L:=norm_pos_iff.mpr (sub_ne_zero.mpr q.2.2.2.symm)
  refine ⟨(q.1.1,unitDirection q.1.1 q.1.2),q.2.1,direction_norm_one _ _ q.2.2.2,?_⟩
  refine ⟨L/2,half_pos hL,?_⟩
  change unitFlight q.1.1 q.1.2 (L/2)∈interior K
  exact flight_interior K hK.isClosed hs _ _ q.2.1 q.2.2.1 q.2.2.2 _ ⟨half_pos hL,half_lt_self hL⟩

/-- The inverse is constructed by the ACTUAL first-collision theorem. -/
def inwardToChord (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (s:InwardPhase K):BoundaryChord K :=
  ⟨(s.1.1,exitPoint K hK hs s),s.2.1,(exit_spec K hK hs s).endpoint,position_ne_exit K hK hs s⟩

/-- Actual Euclidean unit-direction map is continuous OFF collisions. -/
theorem continuous_chord_direction (K:Set V):
    Continuous (fun q:BoundaryChord K => unitDirection q.1.1 q.1.2) := by
  have hd:Continuous (fun q:BoundaryChord K => q.1.2-q.1.1):=
    continuous_subtype_val.snd.sub continuous_subtype_val.fst
  change Continuous (fun q:BoundaryChord K => ‖q.1.2-q.1.1‖⁻¹ • (q.1.2-q.1.1))
  exact (hd.norm.inv₀ (fun q => norm_ne_zero_iff.mpr (sub_ne_zero.mpr q.2.2.2.symm))).smul hd

theorem continuous_chordToInward (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K):
    Continuous (chordToInward K hK hs) := by
  exact (continuous_subtype_val.fst.prodMk (continuous_chord_direction K)).subtype_mk _

theorem continuous_inwardToChord (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K):
    Continuous (inwardToChord K hK hs) := by
  exact (continuous_subtype_val.fst.prodMk (continuous_exitPoint K hK hs)).subtype_mk _

/-- A genuine chord's constructed exit is its actual second endpoint. -/
theorem chord_exitPoint (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K) (q:BoundaryChord K):
    exitPoint K hK hs (chordToInward K hK hs q)=q.1.2 := by
  let L:=‖q.1.2-q.1.1‖
  have hL:0<L:=norm_pos_iff.mpr (sub_ne_zero.mpr q.2.2.2.symm)
  have he:ray q.1.1 (unitDirection q.1.1 q.1.2) L=q.1.2:=flight_finish _ _ q.2.2.2
  have hb:ray (chordToInward K hK hs q).1.1 (chordToInward K hK hs q).1.2 L∈frontier K := by
    change ray q.1.1 (unitDirection q.1.1 q.1.2) L∈frontier K
    rw [he]
    exact q.2.2.1
  have htime:L=exitDuration K hK hs (chordToInward K hK hs q):=
    ((exit_spec K hK hs (chordToInward K hK hs q)).boundary L hL).1 hb
  unfold exitPoint
  rw [←htime]
  exact he

/-- Both inverse identities are actual endpoint/direction equalities,
not a supplied bijection or inverse-map witness. -/
theorem inwardToChord_chordToInward (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (q:BoundaryChord K):inwardToChord K hK hs (chordToInward K hK hs q)=q := by
  apply Subtype.ext
  exact Prod.ext rfl (chord_exitPoint K hK hs q)

theorem chordToInward_inwardToChord (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (s:InwardPhase K):chordToInward K hK hs (inwardToChord K hK hs s)=s := by
  apply Subtype.ext
  exact Prod.ext rfl (exit_spec K hK hs s).direction

/-- ACTUAL global homeomorphism, with the ORIGINAL native inherited
product/subtype topologies: noncolliding boundary chords iff inward unit
boundary states. Neither continuity nor inverse is an assumption. -/
def chordPhaseHomeomorph (K:Set V) (hK:IsCompact K) (hs:StrictConvex ℝ K):
    BoundaryChord K≃ₜInwardPhase K where
  toEquiv := {
    toFun:=chordToInward K hK hs
    invFun:=inwardToChord K hK hs
    left_inv:=inwardToChord_chordToInward K hK hs
    right_inv:=chordToInward_inwardToChord K hK hs }
  continuous_toFun:=continuous_chordToInward K hK hs
  continuous_invFun:=continuous_inwardToChord K hK hs

#print axioms exit_spec
#print axioms position_ne_exit
#print axioms continuous_exitDuration
#print axioms continuous_exitPoint
#print axioms continuous_chord_direction
#print axioms continuous_chordToInward
#print axioms continuous_inwardToChord
#print axioms chord_exitPoint
#print axioms inwardToChord_chordToInward
#print axioms chordToInward_inwardToChord
#print axioms chordPhaseHomeomorph
end CannasHarness.Smooth.Ch05InwardChordHomeomorph
