import CannasHarness.Chapter05ContinuousSpecularReturn
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasReturnTopologyRaw
open CannasHarness.Smooth
open Ch05NativePlaneReflection Ch05CompactRayExit Ch05InwardChordHomeomorph
open Ch05ReversibleFreeFlight Ch05ActualSpecularReturn Ch05CanonicalTangentLine Ch05ContinuousSpecularReturn
variable (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
variable (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
variable (hp:Function.Periodic χ 1)

include hK hs hb hu in
theorem raw_no_added_nonempty_interior:(interior K).Nonempty:=
  original_boundary_interior_nonempty K hK.isClosed hs χ hb hu

include hK hs hχ hb hu in
theorem raw_actual_tangent_line_unique (a b:ℝ) (hab:χ a=χ b):
    deriv χ a=deriv χ b ∨ deriv χ a= -deriv χ b:=
  curve_tangent_line_unique K hs.convex (χ a) (hb ▸ mem_range_self a)
    (original_boundary_interior_nonempty K hK.isClosed hs χ hb hu) χ χ a b
    (deriv χ a) (deriv χ b)
    (fun s => hK.isClosed.frontier_subset (hb ▸ mem_range_self s))
    (fun s => hK.isClosed.frontier_subset (hb ▸ mem_range_self s)) rfl hab.symm
    (hχ.differentiable (by simp) _).hasDerivAt (hχ.differentiable (by simp) _).hasDerivAt (hu a) (hu b)

include hK hs hχ hb hu in
theorem raw_all_parameters_same_true_mirror (p:frontier K) (a b:ℝ)
    (ha:χ a=p.1) (hb':χ b=p.1) (v:ℂ):
    tangentReflection (deriv χ a) v=tangentReflection (deriv χ b) v:=
  (mirror_at_any_parameter K hK.isClosed hs χ hχ hb hu p a ha v).symm.trans
    (mirror_at_any_parameter K hK.isClosed hs χ hχ hb hu p b hb' v)

include hK hs hχ hu in
theorem raw_selected_square_equals_original (p:frontier K) (a:ℝ) (ha:χ a=p.1):
    (boundaryTangent K χ hb p)^2=(deriv χ a)^2:=
  boundaryTangent_square_at_parameter K hK.isClosed hs χ hχ hb hu p a ha

include hp in
theorem raw_actual_period_cover_surjective:
    Function.Surjective (boundaryCover K χ hb):=boundaryCover_surjective K χ hb hp

include hχ hp in
theorem raw_actual_quotient_not_supplied:
    IsQuotientMap (boundaryCover K χ hb):=boundaryCover_quotient K χ hχ.continuous hb hp

include hK hs hχ hu hp in
theorem raw_selected_square_native_continuity:
    Continuous (fun p:frontier K => (boundaryTangent K χ hb p)^2):=
  continuous_boundaryTangent_square K hK.isClosed hs χ hχ hb hu hp

include hp in
theorem raw_both_true_mirror_maps_continuous:
    Continuous (specularReflectionEquiv K hK hs χ hχ hb hu) ∧
    Continuous (specularReflectionEquiv K hK hs χ hχ hb hu).symm:=
  continuous_specularReflectionEquiv K hK hs χ hχ hb hu hp

include hK hs hχ hu hp in
theorem raw_actual_specular_homeomorphism:
    ∃ e:OutwardPhase K≃ₜInwardPhase K,∀s,
      (e s).1=(s.1.1,tangentReflection (boundaryTangent K χ hb ⟨s.1.1,s.2.1⟩) s.1.2):=
  ⟨specularReflectionHomeomorph K hK hs χ hχ hb hu hp,fun _ => rfl⟩

include hχ hb hu hp in
theorem raw_actual_return_homeomorphism:
    ∃ e:InwardPhase K≃ₜInwardPhase K,∀s,
      (e s).1.1=exitPoint K hK hs s ∧
      ∀a:ℝ,χ a=exitPoint K hK hs s → (e s).1.2=tangentReflection (deriv χ a) s.1.2:=
  ⟨billiardReturnHomeomorph K hK hs χ hχ hb hu hp,fun s =>
    ⟨billiardReturn_position K hK hs χ hχ hb hu s,
      fun a ha => billiardReturn_velocity_at_any_parameter K hK hs χ hχ hb hu hp s a ha⟩⟩

theorem raw_return_forward_continuous:
    Continuous (billiardReturnHomeomorph K hK hs χ hχ hb hu hp):=
  (billiardReturnHomeomorph K hK hs χ hχ hb hu hp).continuous_toFun

theorem raw_return_actual_inverse_continuous:
    Continuous (billiardReturnHomeomorph K hK hs χ hχ hb hu hp).symm:=
  (billiardReturnHomeomorph K hK hs χ hχ hb hu hp).continuous_invFun

theorem raw_exact_frozen_equivalence_unchanged:
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp).toEquiv=billiardReturnEquiv K hK hs χ hχ hb hu:=
  billiardReturnHomeomorph_toEquiv K hK hs χ hχ hb hu hp

theorem raw_native_inverse_identities (s:InwardPhase K):
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp).symm
      (billiardReturnHomeomorph K hK hs χ hχ hb hu hp s)=s ∧
    billiardReturnHomeomorph K hK hs χ hχ hb hu hp
      ((billiardReturnHomeomorph K hK hs χ hχ hb hu hp).symm s)=s:=
  ⟨Homeomorph.symm_apply_apply _ _,Homeomorph.apply_symm_apply _ _⟩

theorem raw_actual_first_collision_and_arbitrary_parameter (s:InwardPhase K)
    (a τ:ℝ) (ha:χ a=exitPoint K hK hs s) (hτ:0<τ):
    (ray s.1.1 s.1.2 τ∈frontier K ↔ τ=exitDuration K hK hs s) ∧
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp s).1.2=tangentReflection (deriv χ a) s.1.2:=
  ⟨freeFlight_first_collision K hK hs s τ hτ,
    billiardReturn_velocity_at_any_parameter K hK hs χ hχ hb hu hp s a ha⟩

theorem raw_actual_return_unit_and_interior_entry (s:InwardPhase K):
    ‖(billiardReturnHomeomorph K hK hs χ hχ hb hu hp s).1.2‖=1 ∧
    ∃δ:ℝ,0<δ ∧ ray (billiardReturnHomeomorph K hK hs χ hχ hb hu hp s).1.1
      (billiardReturnHomeomorph K hK hs χ hχ hb hu hp s).1.2 δ∈interior K:=
  ⟨(billiardReturnHomeomorph K hK hs χ hχ hb hu hp s).2.2.1,
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp s).2.2.2⟩

#print axioms raw_no_added_nonempty_interior
#print axioms raw_actual_tangent_line_unique
#print axioms raw_all_parameters_same_true_mirror
#print axioms raw_selected_square_equals_original
#print axioms raw_actual_period_cover_surjective
#print axioms raw_actual_quotient_not_supplied
#print axioms raw_selected_square_native_continuity
#print axioms raw_both_true_mirror_maps_continuous
#print axioms raw_actual_specular_homeomorphism
#print axioms raw_actual_return_homeomorphism
#print axioms raw_return_forward_continuous
#print axioms raw_return_actual_inverse_continuous
#print axioms raw_exact_frozen_equivalence_unchanged
#print axioms raw_native_inverse_identities
#print axioms raw_actual_first_collision_and_arbitrary_parameter
#print axioms raw_actual_return_unit_and_interior_entry
end CannasReturnTopologyRaw
