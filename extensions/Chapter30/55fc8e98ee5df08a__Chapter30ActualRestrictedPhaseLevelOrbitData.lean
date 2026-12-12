import CannasHarness.Chapter30ActualLiteralImageLevelOpenCover
import CannasHarness.Chapter30ActualFixedLevelInheritedAction
import CannasHarness.Chapter30ActualFiniteDiagonalSliceCover

/-! The actual downstairs phase projection keeps the genuine
finite deck fibers on its literal moment restriction, and is
equivariant for the genuine original group action there. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualSliceLevelAtlas Ch30FiniteCoverVolume Ch30ActualFiniteLevelSliceAction

variable {G X Z V : Type*} [Group G]
  [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Z]
  (q : G×X→Z) (ν : Z→V) (m : X→V) (hFact : ν∘q=m∘(Prod.snd : G×X→X))

include hFact in
theorem actual_original_slice_moment_invariant_from_covering
    (H : Subgroup G) [MulAction H X] :
    letI := actualDiagonalSliceAction (S:=X) H
    IsQuotientCoveringMap q H → ∀ (a : H) (x : X),m (a•x)=m x := by
  letI dX := actualDiagonalSliceAction (S:=X) H
  letI : SMul H (G×X) := dX.toSMul
  change IsQuotientCoveringMap q H → ∀ (a : H) (x : X),m (a•x)=m x
  intro hC a x
  let t : G×X := (1,x)
  have h := congrArg ν (hC.map_smul a (e:=t))
  exact (congrFun hFact (a•t)).symm.trans (h.trans (congrFun hFact t))

theorem actual_restricted_phase_level_projection_deck_fibers
    (H : Subgroup G) [MulAction H X] (c : V) (hInv : ∀ (a : H) x,m (a•x)=m x) :
    letI := actualDiagonalSliceAction (S:=X) H
    letI := actualNativeFixedLevelMulAction m c hInv
    letI dL := actualDiagonalSliceAction (S:=ActualNativeFixedLevel m c) H
    letI : SMul H (G×ActualNativeFixedLevel m c) := dL.toSMul
    IsQuotientCoveringMap q H →
      ∀ p t : G×ActualNativeFixedLevel m c,
        actualPhaseMomentLevelProjection q ν m hFact c p=actualPhaseMomentLevelProjection q ν m hFact c t ↔
          p∈MulAction.orbit H t := by
  letI dX := actualDiagonalSliceAction (S:=X) H
  letI : SMul H (G×X) := dX.toSMul
  letI := actualNativeFixedLevelMulAction m c hInv
  letI dL := actualDiagonalSliceAction (S:=ActualNativeFixedLevel m c) H
  letI : SMul H (G×ActualNativeFixedLevel m c) := dL.toSMul
  let r := actualPhaseMomentLevelProjection q ν m hFact c
  change IsQuotientCoveringMap q H →
    ∀ p t : G×ActualNativeFixedLevel m c,r p=r t ↔ p∈MulAction.orbit H t
  intro hC p t
  constructor
  · intro h
    have hq : q (p.1,p.2.val)=q (t.1,t.2.val) := congrArg Subtype.val h
    obtain ⟨a,ha⟩ := hC.apply_eq_iff_mem_orbit.mp hq
    change (t.1*((a⁻¹:H):G),a•t.2.val)=(p.1,p.2.val) at ha
    refine ⟨a,?_⟩
    change (t.1*((a⁻¹:H):G),a•t.2)=p
    exact Prod.ext (congrArg (fun u : G×X=>u.1) ha) (Subtype.ext (congrArg (fun u : G×X=>u.2) ha))
  · intro h
    obtain ⟨a,ha⟩ := h
    change (t.1*((a⁻¹:H):G),a•t.2)=p at ha
    apply Subtype.ext
    apply hC.apply_eq_iff_mem_orbit.mpr
    refine ⟨a,?_⟩
    change (t.1*((a⁻¹:H):G),a•t.2.val)=(p.1,p.2.val)
    exact Prod.ext (congrArg (fun u : G×ActualNativeFixedLevel m c=>u.1) ha)
      (congrArg (fun u : G×ActualNativeFixedLevel m c=>u.2.val) ha)

section Left
variable [MulAction G Z]

omit [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Z] in
theorem actual_restricted_phase_level_projection_G_equivariant
    (hEq : ∀ (g : G) (p : G×X),q (g*p.1,p.2)=g•q p)
    (c : V) (hν : ∀ (g : G) z,ν (g•z)=ν z) (g : G) (p : G×ActualNativeFixedLevel m c) :
    letI := actualNativeFixedLevelMulAction ν c hν
    actualPhaseMomentLevelProjection q ν m hFact c (g*p.1,p.2)=
      g•actualPhaseMomentLevelProjection q ν m hFact c p :=
  Subtype.ext (hEq g (p.1,p.2.val))

end Left

#print axioms actual_original_slice_moment_invariant_from_covering
#print axioms actual_restricted_phase_level_projection_deck_fibers
#print axioms actual_restricted_phase_level_projection_G_equivariant
end CannasHarness.Smooth.Ch30ActualLiteralImageLevelOrbitQuotient
