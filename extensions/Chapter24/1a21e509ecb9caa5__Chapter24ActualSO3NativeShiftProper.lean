import CannasHarness.Chapter24ActualSO3NativeShiftFree
import Mathlib.Topology.Maps.Proper.Basic

/-! Cannas da Silva §24.4 (printed p. 150; PDF p. 158:b002).
Actual shifted-zero properness with the stated exact compact-group input. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 78000

noncomputable section
open Set Function Filter Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace CannasHarness.Chapter24ActualSO3NativeShiftProper

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3ShiftedProduct Chapter24ActualSO3NativeShiftFree

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

private theorem proper_originalSO3_pair {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hGCompact : CompactSpace G) (a : G × Y → Y) (ha : Continuous a) :
    IsProperMap (fun p : G × Y => (a p,p.2)) := by
  letI : CompactSpace G := hGCompact
  let F : G × Y → Y × Y := fun p => (a p,p.2)
  change IsProperMap F
  rw [isProperMap_iff_ultrafilter_of_t2]
  refine ⟨ha.prodMk continuous_snd,?_⟩
  intro U p hp
  let V := U.map (Prod.fst : G × Y → G)
  have hG : Tendsto (Prod.fst : G × Y → G) U (𝓝 V.lim) := V.le_nhds_lim
  have hY : Tendsto (Prod.snd : G × Y → Y) U (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hp
  refine ⟨(V.lim,p.2),?_⟩
  rw [nhds_prod_eq,U.le_prod]
  exact ⟨hG,hY⟩


variable {x : Position} {hx : x ≠ 0}

private theorem actualNativeCotangent_t2 : T2Space NativeCotangent := by
  apply T2Space.of_injective_continuous (f := cotCoords)
  · have h : LeftInverse cotPack cotCoords := cotPack_coords
    exact h.injective
  · exact cotCoords_smooth.continuous

/-- This is the literal zero subtype with the topology inherited from the
original native shifted product, not from a separately imposed quotient. -/
theorem actualShiftedZero_native_closed (A : NativeSO3CoadjointSpherePatch x hx) :
    IsClosed {z : ActualShiftSpace x | actualNativeShiftMoment z = 0} := by
  letI := actualCoadjointRotatedChartedSpace A
  exact isClosed_eq (actualNativeShiftMoment_smooth A).continuous continuous_const

theorem actualShiftedZero_native_hausdorff : T2Space (ActualShiftedZero x) := by
  letI : T2Space NativeCotangent := actualNativeCotangent_t2
  unfold ActualShiftedZero ActualShiftSpace
  infer_instance

theorem actualShiftedZeroAction_joint_continuous (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualShiftedZeroMulAction x
    Continuous (fun s : G × ActualShiftedZero x => s.1 • s.2) := by
  letI := actualCoadjointRotatedChartedSpace A
  letI := actualShiftedZeroMulAction x
  let L : G × ActualShiftedZero x → G × ActualShiftSpace x :=
    fun s => (s.1,s.2.val)
  let f : G × ActualShiftSpace x → ActualShiftSpace x :=
    fun s => actualNativeShiftAction s.1 s.2
  have hL : Continuous L := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hf : Continuous f := (actualNativeShiftAction_smooth A).continuous
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  change Continuous (f ∘ L)
  exact hf.comp hL

/-- The defining map of the proper action on the original topological zero
carrier is proper. Its first component is the exact native diagonal action;
the second is the same input zero point. -/
theorem actualShiftedZeroAction_pair_proper (hGCompact : CompactSpace G)
    (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualShiftedZeroMulAction x
    IsProperMap (fun s : G × ActualShiftedZero x => (s.1 • s.2,s.2)) := by
  letI := actualShiftedZeroMulAction x
  letI : T2Space (ActualShiftedZero x) := actualShiftedZero_native_hausdorff
  exact proper_originalSO3_pair hGCompact (fun s : G × ActualShiftedZero x => s.1 • s.2)
    (actualShiftedZeroAction_joint_continuous A)

#print axioms actualShiftedZero_native_closed
#print axioms actualShiftedZero_native_hausdorff
#print axioms actualShiftedZeroAction_joint_continuous
#print axioms actualShiftedZeroAction_pair_proper

end CannasHarness.Chapter24ActualSO3NativeShiftProper
