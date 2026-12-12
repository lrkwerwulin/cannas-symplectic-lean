import CannasHarness.Chapter05NativeQuotientAnnulus
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
namespace CannasAnnulusRaw
open CannasHarness.Smooth
open Ch05NativePlaneReflection Ch05CompactRayExit Ch05InwardChordHomeomorph Ch05ReversibleFreeFlight
open Ch05ActualSpecularReturn Ch05ActualInwardCone Ch05CanonicalInwardNormal
open Ch05ActualInwardHalfPlane Ch05PhaseProductHomeomorph Ch05ActualAnnulusPhase Ch05NativeQuotientAnnulus
variable (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
variable (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
variable (hp:Function.Periodic χ 1)
local notation "c₀" => interiorPoint K hK.isClosed hs χ hb hu
local notation "hc₀" => interiorPoint_mem K hK.isClosed hs χ hb hu

theorem raw_derived_actual_interior_point:c₀∈interior K:=hc₀

include hχ in
theorem raw_constructed_unit_inward_normal (p:frontier K):
    ‖inwardNormal K χ hb c₀ p‖=1 ∧ inwardNormal K χ hb c₀ p∈Entry K p.1:=
  ⟨inwardNormal_norm K hK.isClosed hs χ hχ hb hu c₀ hc₀ p,
    inwardNormal_enters K hK.isClosed hs χ hχ hb hu c₀ hc₀ p⟩

include hχ hp in
theorem raw_constructed_normal_continuity:Continuous (inwardNormal K χ hb c₀):=
  continuous_inwardNormal K hK.isClosed hs χ hχ hb hu hp c₀ hc₀

include hχ hp in
theorem raw_actual_continuous_tangent_line (p:frontier K):
    Continuous (canonicalTangent K χ hb c₀) ∧
    (canonicalTangent K χ hb c₀ p=boundaryTangent K χ hb p ∨
     canonicalTangent K χ hb c₀ p= -boundaryTangent K χ hb p):=
  ⟨continuous_canonicalTangent K hK.isClosed hs χ hχ hb hu hp c₀ hc₀,
    canonicalTangent_original_line K hK.isClosed hs χ hχ hb hu c₀ hc₀ p⟩

include hχ in
theorem raw_actual_entry_halfplane_not_assumed (p:frontier K) (v:ℂ):
    (∃δ:ℝ,0<δ ∧ p.1+δ • v∈interior K) ↔ 0<normalCoord (inwardNormal K χ hb c₀ p) v:=
  entry_iff_normal_positive K hK.isClosed hs χ hχ hb hu c₀ hc₀ p v

include hχ in
theorem raw_true_unit_state_open_interval (s:InwardPhase K):
    tangentCoord (inwardNormal K χ hb c₀ ⟨s.1.1,s.2.1⟩) s.1.2∈Ioo (-1:ℝ) 1 ∧
    Real.sqrt (1-(tangentCoord (inwardNormal K χ hb c₀ ⟨s.1.1,s.2.1⟩) s.1.2)^2)=
      normalCoord (inwardNormal K χ hb c₀ ⟨s.1.1,s.2.1⟩) s.1.2:=
  unit_inward_coordinate_bounds K hK.isClosed hs χ hχ hb hu c₀ hc₀ _ _ s.2.2.1 s.2.2.2

include hχ in
theorem raw_every_open_coordinate_true_velocity (p:frontier K) (a:TangentialInterval):
    ‖coordinateVelocity K χ hb c₀ p a.1‖=1 ∧
    ∃δ:ℝ,0<δ ∧ p.1+δ • coordinateVelocity K χ hb c₀ p a.1∈interior K:=
  coordinateVelocity_unit_and_entry K hK.isClosed hs χ hχ hb hu c₀ hc₀ p a.1 a.2

include hχ in
theorem raw_actual_velocity_coordinate_recovery (p:frontier K) (a:TangentialInterval):
    tangentCoord (inwardNormal K χ hb c₀ p) (coordinateVelocity K χ hb c₀ p a.1)=a.1:=
  (coordinateVelocity_coordinates K hK.isClosed hs χ hχ hb hu c₀ hc₀ p a.1).2

include hχ hp in
theorem raw_actual_phase_product_constructed:
    ∃H:InwardPhase K≃ₜ(frontier K × TangentialInterval),∀s,
      (H s).1.1=s.1.1 ∧ (H s).2.1=tangentCoord (inwardNormal K χ hb c₀ ⟨s.1.1,s.2.1⟩) s.1.2:=
  ⟨phaseProductHomeomorph K hK.isClosed hs χ hχ hb hu hp c₀ hc₀,fun _ => ⟨rfl,rfl⟩⟩

theorem raw_product_both_native_inverses (s:InwardPhase K):
    (phaseProductHomeomorph K hK.isClosed hs χ hχ hb hu hp c₀ hc₀).symm
      (phaseProductHomeomorph K hK.isClosed hs χ hχ hb hu hp c₀ hc₀ s)=s ∧
    ∀q,phaseProductHomeomorph K hK.isClosed hs χ hχ hb hu hp c₀ hc₀
      ((phaseProductHomeomorph K hK.isClosed hs χ hχ hb hu hp c₀ hc₀).symm q)=q:=
  ⟨Homeomorph.symm_apply_apply _ _,fun _ => Homeomorph.apply_symm_apply _ _⟩

theorem raw_actual_boundary_circle_constructed:
    ∃H:frontier K≃ₜMetric.sphere (0:ℂ) 1,∀p,(H p).1=boundaryCircleAmbient K hK hs χ hb hu p.1:=
  ⟨frontierCircleHomeomorph K hK hs χ hb hu,fun _ => rfl⟩

include hχ hp in
theorem raw_actual_native_open_annulus_constructed:
    ∃H:InwardPhase K≃ₜOpenAnnulus,∀s,
      (H s).1=frontierCircleHomeomorph K hK hs χ hb hu ⟨s.1.1,s.2.1⟩ ∧
      (H s).2.1=tangentCoord (inwardNormal K χ hb c₀ ⟨s.1.1,s.2.1⟩) s.1.2:=
  ⟨actualAnnulusHomeomorph K hK hs χ hχ hb hu hp,actualAnnulus_forward_coordinates K hK hs χ hχ hb hu hp⟩

theorem raw_annulus_inverse_real_velocity (q:OpenAnnulus):
    ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q).1=
      (((frontierCircleHomeomorph K hK hs χ hb hu).symm q.1).1,
        coordinateVelocity K χ hb c₀ ((frontierCircleHomeomorph K hK hs χ hb hu).symm q.1) q.2.1):=
  actualAnnulus_inverse_coordinates K hK hs χ hχ hb hu hp q

theorem raw_annulus_native_inverse_identities (s:InwardPhase K) (q:OpenAnnulus):
    (actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm (actualAnnulusHomeomorph K hK hs χ hχ hb hu hp s)=s ∧
    actualAnnulusHomeomorph K hK hs χ hχ hb hu hp ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q)=q:=
  ⟨Homeomorph.symm_apply_apply _ _,Homeomorph.apply_symm_apply _ _⟩

theorem raw_actual_physical_annulus_conjugacy (s:InwardPhase K):
    actualAnnulusHomeomorph K hK hs χ hχ hb hu hp (Ch05ContinuousSpecularReturn.billiardReturnHomeomorph K hK hs χ hχ hb hu hp s)=
      actualAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp (actualAnnulusHomeomorph K hK hs χ hχ hb hu hp s):=
  actualAnnulus_return_conjugacy K hK hs χ hχ hb hu hp s

theorem raw_annulus_return_actual_collision (q:OpenAnnulus):
    (actualAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp q).1.1=
      boundaryCircleAmbient K hK hs χ hb hu
        (exitPoint K hK hs ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q)):=
  actualAnnulusReturn_position K hK hs χ hχ hb hu hp q

theorem raw_annulus_return_actual_tangential_velocity (q:OpenAnnulus):
    (actualAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp q).2.1=
      tangentCoord (inwardNormal K χ hb c₀
        ⟨exitPoint K hK hs ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q),
          (exit_spec K hK hs ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q)).endpoint⟩)
        ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q).1.2:=
  actualAnnulusReturn_tangential K hK hs χ hχ hb hu hp q

theorem raw_annulus_return_and_inverse_native_continuous:
    Continuous (actualAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp) ∧
    Continuous (actualAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp).symm:=
  ⟨(actualAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp).continuous_toFun,
    (actualAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp).continuous_invFun⟩

include hχ in
theorem raw_true_mirror_preserves_actual_tangent_coordinate (p:frontier K) (v:ℂ):
    tangentCoord (inwardNormal K χ hb c₀ p) (tangentReflection (boundaryTangent K χ hb p) v)=
      tangentCoord (inwardNormal K χ hb c₀ p) v:=
  tangentCoord_mirror K hK.isClosed hs χ hχ hb hu c₀ hc₀ p v

theorem raw_actual_unique_positive_collision_in_annulus (q:OpenAnnulus) (τ:ℝ) (hτ:0<τ):
    ray ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q).1.1
      ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q).1.2 τ∈frontier K ↔
      τ=exitDuration K hK hs ((actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm q):=
  freeFlight_first_collision K hK hs _ τ hτ

include hχ hp in
theorem raw_literal_native_RmodZ_annulus_constructed:
    ∃H:InwardPhase K≃ₜ(AddCircle (1:ℝ) × TangentialInterval),∀s,
      (H s).2.1=tangentCoord (inwardNormal K χ hb c₀ ⟨s.1.1,s.2.1⟩) s.1.2:=
  ⟨quotientAnnulusHomeomorph K hK hs χ hχ hb hu hp,
    quotientAnnulus_forward_tangential K hK hs χ hχ hb hu hp⟩

theorem raw_native_RmodZ_physical_return_conjugacy (s:InwardPhase K):
    quotientAnnulusHomeomorph K hK hs χ hχ hb hu hp
      (Ch05ContinuousSpecularReturn.billiardReturnHomeomorph K hK hs χ hχ hb hu hp s)=
    quotientAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp
      (quotientAnnulusHomeomorph K hK hs χ hχ hb hu hp s):=
  quotientAnnulus_return_conjugacy K hK hs χ hχ hb hu hp s

#print axioms raw_derived_actual_interior_point
#print axioms raw_constructed_unit_inward_normal
#print axioms raw_constructed_normal_continuity
#print axioms raw_actual_continuous_tangent_line
#print axioms raw_actual_entry_halfplane_not_assumed
#print axioms raw_true_unit_state_open_interval
#print axioms raw_every_open_coordinate_true_velocity
#print axioms raw_actual_velocity_coordinate_recovery
#print axioms raw_actual_phase_product_constructed
#print axioms raw_product_both_native_inverses
#print axioms raw_actual_boundary_circle_constructed
#print axioms raw_actual_native_open_annulus_constructed
#print axioms raw_annulus_inverse_real_velocity
#print axioms raw_annulus_native_inverse_identities
#print axioms raw_actual_physical_annulus_conjugacy
#print axioms raw_annulus_return_actual_collision
#print axioms raw_annulus_return_actual_tangential_velocity
#print axioms raw_annulus_return_and_inverse_native_continuous
#print axioms raw_true_mirror_preserves_actual_tangent_coordinate
#print axioms raw_actual_unique_positive_collision_in_annulus
#print axioms raw_literal_native_RmodZ_annulus_constructed
#print axioms raw_native_RmodZ_physical_return_conjugacy
end CannasAnnulusRaw
