import Mathlib.Topology.Covering.Quotient
import CannasHarness.Chapter30ActualPhaseFixedLevelUnitSection

/-! The actual finite product projection restricts to the literal
moment level in its original image. The map on G times the literal
slice level is the actual restriction of the given covering, with
the inherited subtype topologies. No regularity of the quotient
or even openness of the level itself is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Topology
namespace CannasHarness.Smooth.Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualSliceLevelAtlas Ch30ActualFreePhaseReduction

def actualPhaseMomentLevelProjection {G X Z V : Type*}
    (q : G×X→Z) (ν : Z→V) (m : X→V)
    (hFact : ν∘q=m∘(Prod.snd : G×X→X)) (c : V)
    (p : G×ActualNativeFixedLevel m c) : ActualNativeFixedLevel ν c :=
  ⟨q (p.1,p.2.val),(congrFun hFact (p.1,p.2.val)).trans p.2.property⟩

variable {G X Z V : Type*}
  [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Z]
  (q : G×X→Z) (ν : Z→V) (m : X→V)
  (hFact : ν∘q=m∘(Prod.snd : G×X→X)) (c : V)

omit [TopologicalSpace G] [TopologicalSpace X] [TopologicalSpace Z] in
theorem actual_phase_moment_level_projection_surjective (hq : Surjective q) :
    Surjective (actualPhaseMomentLevelProjection q ν m hFact c) := by
  intro y
  obtain ⟨⟨g,x⟩,hx⟩ := hq y.val
  have h : m x=c := (congrFun hFact (g,x)).symm.trans ((congrArg ν hx).trans y.property)
  exact ⟨(g,⟨x,h⟩),Subtype.ext hx⟩


/-- The actual restriction of the exact original covering. -/
theorem actual_phase_moment_level_projection_isCoveringMap (hq : IsCoveringMap q) :
    IsCoveringMap (actualPhaseMomentLevelProjection q ν m hFact c) := by
  let U : Set Z := ν ⁻¹' {c}
  let C : G×ActualNativeFixedLevel m c ≃ₜ q ⁻¹' U :=
    (actualPhaseMomentLevelHomeomorph (ν∘q) m hFact c).symm
  exact (hq.restrictPreimage U).comp_homeomorph C

theorem actual_phase_moment_level_projection_isOpenQuotientMap
    (hq : IsCoveringMap q) (hs : Surjective q) :
    IsOpenQuotientMap (actualPhaseMomentLevelProjection q ν m hFact c) :=
  ⟨actual_phase_moment_level_projection_surjective q ν m hFact c hs,
    (actual_phase_moment_level_projection_isCoveringMap q ν m hFact c hq).continuous,
    (actual_phase_moment_level_projection_isCoveringMap q ν m hFact c hq).isOpenMap⟩

#print axioms actual_phase_moment_level_projection_surjective
#print axioms actual_phase_moment_level_projection_isCoveringMap
#print axioms actual_phase_moment_level_projection_isOpenQuotientMap
end CannasHarness.Smooth.Ch30ActualLiteralImageLevelOrbitQuotient
