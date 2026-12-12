import CannasHarness.Chapter05PhaseProductHomeomorph
import Mathlib.Analysis.Convex.GaugeRescale
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology Complex ComplexConjugate Metric
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05ActualAnnulusPhase
open Ch05CompactRayExit Ch05InwardChordHomeomorph Ch05ActualSpecularReturn
open Ch05CanonicalTangentLine Ch05ContinuousSpecularReturn Ch05CanonicalInwardNormal
open Ch05ActualInwardHalfPlane Ch05PhaseProductHomeomorph

/-- The standard topological OPEN annulus: the actual Euclidean unit
circle with native topology times the actual open tangential interval. -/
abbrev OpenAnnulus:Type := Metric.sphere (0:ℂ) 1 × TangentialInterval

def interiorPoint (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1):ℂ :=
  Classical.choose (original_boundary_interior_nonempty K hK hs χ hb hu)

theorem interiorPoint_mem (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1):
    interiorPoint K hK hs χ hb hu∈interior K :=
  Classical.choose_spec (original_boundary_interior_nonempty K hK hs χ hb hu)

/-- The ambient homeomorphism comes from the PROVED actual convex-body
gauge construction. It is derived, not supplied as a boundary-circle
homeomorphism hypothesis. No positive curvature is needed. -/
def boundaryCircleAmbient (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1):ℂ≃ₜℂ :=
  Classical.choose (exists_homeomorph_image_interior_closure_frontier_eq_unitBall hs.convex
    (original_boundary_interior_nonempty K hK.isClosed hs χ hb hu) hK.isBounded)

theorem boundaryCircleAmbient_frontier (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1):
    boundaryCircleAmbient K hK hs χ hb hu '' frontier K=Metric.sphere (0:ℂ) 1 :=
  (Classical.choose_spec (exists_homeomorph_image_interior_closure_frontier_eq_unitBall hs.convex
    (original_boundary_interior_nonempty K hK.isClosed hs χ hb hu) hK.isBounded)).2.2

def frontierCircleHomeomorph (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1):
    frontier K≃ₜMetric.sphere (0:ℂ) 1 :=
  ((boundaryCircleAmbient K hK hs χ hb hu).image (frontier K)).trans
    (Homeomorph.setCongr (boundaryCircleAmbient_frontier K hK hs χ hb hu))

/-- Genuine physical inward phase IS an open annulus. Interior point,
normal, tangent, fibre inverse, circle topology, and both continuities
have all been derived. The circle chart is the actual convex gauge
chart, NOT yet the literal book χ(s mod 1) coordinate. -/
def actualAnnulusHomeomorph (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1):InwardPhase K≃ₜOpenAnnulus :=
  (phaseProductHomeomorph K hK.isClosed hs χ hχ hb hu hp
    (interiorPoint K hK.isClosed hs χ hb hu) (interiorPoint_mem K hK.isClosed hs χ hb hu)).trans
    ((frontierCircleHomeomorph K hK hs χ hb hu).prodCongr (Homeomorph.refl TangentialInterval))

theorem actualAnnulus_forward_coordinates (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (s:InwardPhase K):
    (actualAnnulusHomeomorph K hK hs χ hχ hb hu hp s).1=
      frontierCircleHomeomorph K hK hs χ hb hu ⟨s.1.1,s.2.1⟩ ∧
    (actualAnnulusHomeomorph K hK hs χ hχ hb hu hp s).2.1=
      tangentCoord (inwardNormal K χ hb (interiorPoint K hK.isClosed hs χ hb hu) ⟨s.1.1,s.2.1⟩) s.1.2:=
  ⟨rfl,rfl⟩

theorem actualAnnulus_inverse_coordinates (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (q:OpenAnnulus):
    ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q).1=
      (((frontierCircleHomeomorph K hK hs χ hb hu).symm q.1).1,
       coordinateVelocity K χ hb (interiorPoint K hK.isClosed hs χ hb hu)
         ((frontierCircleHomeomorph K hK hs χ hb hu).symm q.1) q.2.1) := rfl

def actualAnnulusReturnHomeomorph (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1):OpenAnnulus≃ₜOpenAnnulus :=
  ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm.trans
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp)).trans
    (actualAnnulusHomeomorph K hK hs χ hχ hb hu hp)

/-- The annulus map is exactly the physical specular first-collision
return in the proved coordinates, not a separately supplied annulus map. -/
theorem actualAnnulus_return_conjugacy (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (s:InwardPhase K):
    actualAnnulusHomeomorph K hK hs χ hχ hb hu hp (billiardReturnHomeomorph K hK hs χ hχ hb hu hp s)=
      actualAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp (actualAnnulusHomeomorph K hK hs χ hχ hb hu hp s) := by
  change _=actualAnnulusHomeomorph K hK hs χ hχ hb hu hp
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp
      ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm (actualAnnulusHomeomorph K hK hs χ hχ hb hu hp s)))
  rw [Homeomorph.symm_apply_apply]

theorem actualAnnulusReturn_position (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (q:OpenAnnulus):
    (actualAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp q).1.1=
      boundaryCircleAmbient K hK hs χ hb hu
        (exitPoint K hK hs ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q)) := by
  change boundaryCircleAmbient K hK hs χ hb hu
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q)).1.1=_
  exact congrArg (boundaryCircleAmbient K hK hs χ hb hu) (billiardReturn_position K hK hs χ hχ hb hu _)

theorem actualAnnulusReturn_tangential (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (q:OpenAnnulus):
    (actualAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp q).2.1=
      tangentCoord (inwardNormal K χ hb (interiorPoint K hK.isClosed hs χ hb hu)
        ⟨exitPoint K hK hs ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q),
          (exit_spec K hK hs ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q)).endpoint⟩)
        ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q).1.2 :=
  productReturn_tangential K hK hs χ hχ hb hu hp
    (interiorPoint K hK.isClosed hs χ hb hu) (interiorPoint_mem K hK.isClosed hs χ hb hu)
    ((frontierCircleHomeomorph K hK hs χ hb hu).symm q.1,q.2)

#print axioms interiorPoint_mem
#print axioms boundaryCircleAmbient_frontier
#print axioms frontierCircleHomeomorph
#print axioms actualAnnulusHomeomorph
#print axioms actualAnnulus_forward_coordinates
#print axioms actualAnnulus_inverse_coordinates
#print axioms actualAnnulusReturnHomeomorph
#print axioms actualAnnulus_return_conjugacy
#print axioms actualAnnulusReturn_position
#print axioms actualAnnulusReturn_tangential
end CannasHarness.Smooth.Ch05ActualAnnulusPhase
