import CannasHarness.Chapter17ActualFlatComplexTorusCompactTopology
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Genuine local period boxes are open and injective under the true
lattice quotient. Their inverses, in the original complex coordinates,
are actual atlas charts, not charts assigned to a proxy product. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualFlatComplexTorus

variable {n : ℕ}

def flatTorusBox (L : FlatTorusMark n) (a : FlatTorusComplexPlane n) :
    Set (FlatTorusComplexPlane n) :=
  L ⁻¹' Set.pi univ (fun j => Ioo (L a j-1/2) (L a j+1/2))

theorem flatTorusBox_membership (L : FlatTorusMark n) (a z : FlatTorusComplexPlane n) :
    z ∈ flatTorusBox L a ↔ ∀ j, L a j-1/2 < L z j ∧ L z j < L a j+1/2 := by
  simp [flatTorusBox,Set.mem_pi]

theorem flatTorusBox_open (L : FlatTorusMark n) (a : FlatTorusComplexPlane n) :
    IsOpen (flatTorusBox L a) :=
  (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).preimage L.continuous

theorem flatTorus_mem_own_box (L : FlatTorusMark n) (z : FlatTorusComplexPlane n) :
    z ∈ flatTorusBox L z := by
  apply (flatTorusBox_membership L z z).2
  intro j
  constructor <;> linarith

theorem flatTorusProjection_box_injective (L : FlatTorusMark n) (a : FlatTorusComplexPlane n) :
    InjOn (flatTorusProjection L) (flatTorusBox L a) := by
  intro x hx y hy hxy
  have hX := (flatTorusBox_membership L a x).1 hx
  have hY := (flatTorusBox_membership L a y).1 hy
  obtain ⟨k,hK⟩ := (flatTorusLattice_membership_iff L (x-y)).1 ((flatTorusProjection_eq_iff L x y).1 hxy)
  apply L.injective
  funext j
  have hz := hK j
  rw [map_sub,Pi.sub_apply] at hz
  have hl : (-1:ℝ) < (k j:ℝ) := by linarith only [(hX j).1,(hY j).2,hz]
  have hu : (k j:ℝ) < 1 := by linarith only [(hX j).2,(hY j).1,hz]
  have hl' : (-1:ℤ)<k j := by exact_mod_cast hl
  have hu' : k j<1 := by exact_mod_cast hu
  have hk : k j=0 := by omega
  rw [hk,Int.cast_zero] at hz
  exact sub_eq_zero.mp hz

theorem flatTorusProjection_period (L : FlatTorusMark n) (z v : FlatTorusComplexPlane n)
    (hv : v ∈ flatTorusLattice L) :
    flatTorusProjection L (z+v) = flatTorusProjection L z := by
  apply (flatTorusProjection_eq_iff L (z+v) z).2
  rwa [add_sub_cancel_left]

def flatTorusBoxBranch (L : FlatTorusMark n) (a : FlatTorusComplexPlane n) :
    OpenPartialHomeomorph (FlatTorusComplexPlane n) (ActualFlatComplexTorus L) :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((flatTorusProjection_box_injective L a).toPartialEquiv (flatTorusProjection L) (flatTorusBox L a))
    (flatTorusProjection_open_quotient L).continuous.continuousOn
    (flatTorusProjection_open_quotient L).isOpenMap (flatTorusBox_open L a)

def flatTorusBoxChart (L : FlatTorusMark n) (a : FlatTorusComplexPlane n) :
    OpenPartialHomeomorph (ActualFlatComplexTorus L) (FlatTorusComplexPlane n) :=
  (flatTorusBoxBranch L a).symm

theorem flatTorusBoxChart_source (L : FlatTorusMark n) (a : FlatTorusComplexPlane n) :
    (flatTorusBoxChart L a).source = flatTorusProjection L '' flatTorusBox L a := rfl

theorem flatTorusBoxChart_target (L : FlatTorusMark n) (a : FlatTorusComplexPlane n) :
    (flatTorusBoxChart L a).target = flatTorusBox L a := rfl

theorem flatTorusBoxChart_inverse_literal (L : FlatTorusMark n) (a z : FlatTorusComplexPlane n) :
    (flatTorusBoxChart L a).symm z = flatTorusProjection L z := rfl

theorem flatTorusBoxChart_projection (L : FlatTorusMark n) (a z : FlatTorusComplexPlane n)
    (hz : z ∈ flatTorusBox L a) :
    flatTorusBoxChart L a (flatTorusProjection L z) = z :=
  (flatTorusBoxBranch L a).left_inv hz

#print axioms flatTorusBox_membership
#print axioms flatTorusBox_open
#print axioms flatTorusProjection_box_injective
#print axioms flatTorusProjection_period
#print axioms flatTorusBoxChart_source
#print axioms flatTorusBoxChart_target
#print axioms flatTorusBoxChart_inverse_literal
#print axioms flatTorusBoxChart_projection

end CannasHarness.Ch17ActualFlatComplexTorus
