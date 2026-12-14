import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-! The one-proper-integral compactness criterion in §18.4. The original
joint fibers and their components stay on the actual source space. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

noncomputable section

open Set Function Filter
open scoped Topology

namespace CannasHarness.Ch18OriginalOneProperIntegral

variable {M : Type*} [TopologicalSpace M] {n : ℕ}

/-- The literal joint readout of the given real functions on the source. -/
abbrev jointIntegralReadout (f : Fin n → M → ℝ) (p : M) : Fin n → ℝ := fun i => f i p

abbrev actualIntegralFiber (f : Fin n → M → ℝ) (b : Fin n → ℝ) : Set M :=
  jointIntegralReadout f ⁻¹' {b}

/-- One proper original real integral suffices for genuine joint
properness, not just compactness at a preselected value. -/
theorem actual_jointIntegral_proper_of_one (f : Fin n → M → ℝ)
    (hF : ∀ i, Continuous (f i)) (i : Fin n) (hi : IsProperMap (f i)) :
    IsProperMap (jointIntegralReadout f) := by
  have h := continuous_pi hF
  have he : Continuous (fun y : Fin n → ℝ => y i) := continuous_apply i
  exact isProperMap_of_comp_of_t2 (f := jointIntegralReadout f) (g := fun y => y i) h he hi

theorem actual_integralFiber_compact_of_one (f : Fin n → M → ℝ)
    (hF : ∀ i, Continuous (f i)) (i : Fin n) (hi : IsProperMap (f i)) (b : Fin n → ℝ) :
    IsCompact (actualIntegralFiber f b) :=
  (actual_jointIntegral_proper_of_one f hF i hi).isCompact_preimage isCompact_singleton

/-- The actual connected component in the original common level, both
as an intrinsic subtype and as its image in the actual phase space. -/
theorem actual_integralFiber_component_compact_of_one (f : Fin n → M → ℝ)
    (hF : ∀ i, Continuous (f i)) (i : Fin n) (hi : IsProperMap (f i)) (b : Fin n → ℝ)
    (p : actualIntegralFiber f b) :
    IsCompact (connectedComponent p) ∧ IsCompact (connectedComponentIn (actualIntegralFiber f b) p.val) := by
  letI : CompactSpace (actualIntegralFiber f b) :=
    isCompact_iff_compactSpace.mp (actual_integralFiber_compact_of_one f hF i hi b)
  have h : IsCompact (connectedComponent p) := isClosed_connectedComponent.isCompact
  refine ⟨h,?_⟩
  rw [connectedComponentIn_eq_image p.property]
  exact h.image continuous_subtype_val

/-- Properness guarantees compact components when the original value
is realized; it does not guarantee the joint readout is surjective. -/
theorem actual_integralFiber_compact_component_exists_iff (f : Fin n → M → ℝ)
    (hF : ∀ i, Continuous (f i)) (i : Fin n) (hi : IsProperMap (f i)) (b : Fin n → ℝ) :
    (∃ p : M, (connectedComponentIn (actualIntegralFiber f b) p).Nonempty ∧
      IsCompact (connectedComponentIn (actualIntegralFiber f b) p)) ↔ b ∈ range (jointIntegralReadout f) := by
  constructor
  · rintro ⟨p,hp,_⟩
    have hpv : p ∈ actualIntegralFiber f b :=
      (connectedComponentIn_nonempty_iff (F := actualIntegralFiber f b) (x := p)).mp hp
    exact ⟨p,hpv⟩
  · rintro ⟨p,hp⟩
    let q : actualIntegralFiber f b := ⟨p,hp⟩
    exact ⟨p,⟨p,mem_connectedComponentIn q.property⟩,
      (actual_integralFiber_component_compact_of_one f hF i hi b q).2⟩

/-- The actual base values whose entire original fibers are contained
in a chosen set; this allows empty fibers without claiming existence. -/
def fullFiberValuesIn (f : Fin n → M → ℝ) (U : Set M) : Set (Fin n → ℝ) :=
  {b | actualIntegralFiber f b ⊆ U}

omit [TopologicalSpace M] in
theorem actual_fullFiberValues_eq (f : Fin n → M → ℝ) (U : Set M) :
    fullFiberValuesIn f U = (jointIntegralReadout f '' Uᶜ)ᶜ := by
  ext b
  constructor
  · intro h hb
    rcases hb with ⟨p,hp,hpb⟩
    exact hp (h hpb)
  · intro h p hp
    by_contra hNot
    exact h ⟨p,hNot,hp⟩

/-- With one proper coordinate a full original fiber cannot acquire
new points outside an open neighborhood as the value moves nearby. -/
theorem actual_fullFiberValues_open_of_one (f : Fin n → M → ℝ)
    (hF : ∀ i, Continuous (f i)) (i : Fin n) (hi : IsProperMap (f i))
    (U : Set M) (hU : IsOpen U) : IsOpen (fullFiberValuesIn f U) := by
  rw [actual_fullFiberValues_eq]
  exact ((actual_jointIntegral_proper_of_one f hF i hi).isClosedMap _ hU.isClosed_compl).isOpen_compl

/-- A genuine compact closed joint-value window around the original
fiber. No local trivialization or completeness of clocks is assumed here. -/
theorem actual_jointIntegral_full_compact_window_of_one (f : Fin n → M → ℝ)
    (hF : ∀ i, Continuous (f i)) (i : Fin n) (hi : IsProperMap (f i))
    (U : Set M) (hU : IsOpen U) (b : Fin n → ℝ) (hb : actualIntegralFiber f b ⊆ U) :
    ∃ ε > (0 : ℝ), IsCompact (jointIntegralReadout f ⁻¹' Metric.closedBall b ε) ∧
      jointIntegralReadout f ⁻¹' Metric.closedBall b ε ⊆ U := by
  have ho := actual_fullFiberValues_open_of_one f hF i hi U hU
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho b hb
  refine ⟨r/2,half_pos hr,(actual_jointIntegral_proper_of_one f hF i hi).isCompact_preimage
    (isCompact_closedBall b (r/2)),?_⟩
  intro p hp
  have hp' : jointIntegralReadout f p ∈ Metric.ball b r :=
    Metric.closedBall_subset_ball (half_lt_self hr) hp
  exact hball hp' (show p ∈ actualIntegralFiber f (jointIntegralReadout f p) from rfl)

#print axioms actual_jointIntegral_proper_of_one
#print axioms actual_integralFiber_compact_of_one
#print axioms actual_integralFiber_component_compact_of_one
#print axioms actual_integralFiber_compact_component_exists_iff
#print axioms actual_fullFiberValues_eq
#print axioms actual_fullFiberValues_open_of_one
#print axioms actual_jointIntegral_full_compact_window_of_one

end CannasHarness.Ch18OriginalOneProperIntegral
