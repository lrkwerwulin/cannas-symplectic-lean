import CannasHarness.Chapter05ActualSpecularReturn
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasSpecularRaw
open CannasHarness.Smooth
open Ch05NativePlaneReflection Ch05NativeConvexFlight Ch05CompactRayExit
open Ch05InwardChordHomeomorph Ch05ReversibleFreeFlight
open Ch05ActualInwardCone Ch05ActualSpecularReturn
variable (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
variable (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)

-- No normal/halfspace or admission-conclusion assumption in this local test.
include hK hs hχ hb in
theorem raw_actual_reflection_admission (p v:ℂ) (a:ℝ) (hp:χ a=p)
    (hin:∃δ:ℝ,0<δ ∧ p-δ • v∈interior K):
    ∃δ:ℝ,0<δ ∧ p+δ • tangentReflection (deriv χ a) v∈interior K := by
  exact specular_enters K hs.convex p v χ a (deriv χ a)
    (fun z => hK.isClosed.frontier_subset (hb ▸ mem_range_self z)) hp
    (hχ.differentiable (by simp) _).hasDerivAt
    (by obtain ⟨δ,hδ,hi⟩:=hin;exact ⟨δ,hδ,by simpa only [smul_neg,sub_eq_add_neg] using hi⟩)

theorem raw_mirror_twice (t v:ℂ) (ht:‖t‖=1):
    tangentReflection t (tangentReflection t v)=v:=reflection_involution t v ht

theorem raw_chosen_actual_boundary (p:frontier K):
    χ (boundaryParameter K χ hb p)=p.1:=boundaryParameter_point K χ hb p

include hK hs hχ hu in
theorem raw_actual_mirror_equivalence:
    ∃ e:OutwardPhase K≃InwardPhase K,∀s,
      (e s).1=(s.1.1,tangentReflection (boundaryTangent K χ hb ⟨s.1.1,s.2.1⟩) s.1.2):=
  ⟨specularReflectionEquiv K hK hs χ hχ hb hu,fun _ => rfl⟩

theorem raw_mirrored_state_genuinely_enters (s:OutwardPhase K):
    ∃δ:ℝ,0<δ ∧ ray (specularReflectionEquiv K hK hs χ hχ hb hu s).1.1
      (specularReflectionEquiv K hK hs χ hχ hb hu s).1.2 δ∈interior K:=
  (specularReflectionEquiv K hK hs χ hχ hb hu s).2.2.2

theorem raw_inverse_mirror_genuinely_exits (s:InwardPhase K):
    ∃δ:ℝ,0<δ ∧ ((specularReflectionEquiv K hK hs χ hχ hb hu).symm s).1.1-
      δ • ((specularReflectionEquiv K hK hs χ hχ hb hu).symm s).1.2∈interior K:=
  ((specularReflectionEquiv K hK hs χ hχ hb hu).symm s).2.2.2

include hχ hu in
theorem raw_actual_return_exists:
    ∃ e:InwardPhase K≃InwardPhase K,∀s,
      (e s).1.1=exitPoint K hK hs s ∧
      (e s).1.2=tangentReflection
        (boundaryTangent K χ hb ⟨exitPoint K hK hs s,(exit_spec K hK hs s).endpoint⟩) s.1.2:=
  ⟨billiardReturnEquiv K hK hs χ hχ hb hu,fun s =>
    ⟨billiardReturn_position K hK hs χ hχ hb hu s,billiardReturn_velocity K hK hs χ hχ hb hu s⟩⟩

theorem raw_return_inverse_identities (s:InwardPhase K):
    (billiardReturnEquiv K hK hs χ hχ hb hu).symm (billiardReturnEquiv K hK hs χ hχ hb hu s)=s ∧
    billiardReturnEquiv K hK hs χ hχ hb hu ((billiardReturnEquiv K hK hs χ hχ hb hu).symm s)=s:=
  ⟨Equiv.symm_apply_apply _ _,Equiv.apply_symm_apply _ _⟩

theorem raw_actual_reverse_formula (s:InwardPhase K):
    ((billiardReturnEquiv K hK hs χ hχ hb hu).symm s).1=
      (exitPoint K hK hs (outwardFlipHomeomorph K ((specularReflectionEquiv K hK hs χ hχ hb hu).symm s)),
       tangentReflection (boundaryTangent K χ hb ⟨s.1.1,s.2.1⟩) s.1.2):=
  freeFlight_inverse_value K hK hs ((specularReflectionEquiv K hK hs χ hχ hb hu).symm s)

theorem raw_return_unit_speed (s:InwardPhase K):
    ‖(billiardReturnEquiv K hK hs χ hχ hb hu s).1.2‖=1:=
  (billiardReturnEquiv K hK hs χ hχ hb hu s).2.2.1

theorem raw_return_real_entry (s:InwardPhase K):
    ∃δ:ℝ,0<δ ∧ ray (billiardReturnEquiv K hK hs χ hχ hb hu s).1.1
      (billiardReturnEquiv K hK hs χ hχ hb hu s).1.2 δ∈interior K:=
  (billiardReturnEquiv K hK hs χ hχ hb hu s).2.2.2

theorem raw_return_is_actual_first_hit (s:InwardPhase K) (τ:ℝ) (hτ:0<τ):
    ray s.1.1 s.1.2 τ∈frontier K ↔ τ=exitDuration K hK hs s:=
  freeFlight_first_collision K hK hs s τ hτ

theorem raw_mirror_tangential_component (s:OutwardPhase K):
    inner ℝ (specularReflectionEquiv K hK hs χ hχ hb hu s).1.2
      (boundaryTangent K χ hb ⟨s.1.1,s.2.1⟩)=
    inner ℝ s.1.2 (boundaryTangent K χ hb ⟨s.1.1,s.2.1⟩):=
  reflection_inner _ _ (boundaryTangent_norm K χ hb hu _)

include hK hs hχ in
theorem raw_two_sided_tangent_closure (p:frontier K) (hn:(interior K).Nonempty):
    boundaryTangent K χ hb p∈closure (Entry K p.1) ∧
    -boundaryTangent K χ hb p∈closure (Entry K p.1):=
  curve_tangent_entry_closure K hs.convex p.1 hn χ (boundaryParameter K χ hb p) _
    (fun z => hK.isClosed.frontier_subset (hb ▸ mem_range_self z))
    (boundaryParameter_point K χ hb p) (hχ.differentiable (by simp) _).hasDerivAt

include hK hs hχ in
theorem raw_tangent_perturbed_entry (p:frontier K) (v:ℂ) (hv:v∈Entry K p.1) (c:ℝ):
    v+c • boundaryTangent K χ hb p∈Entry K p.1 := by
  obtain ⟨δ,hδ,hi⟩:=hv
  exact entry_add_closure K hs.convex p.1 ⟨δ,hδ,hi⟩
    (tangent_smul_mem_entry_closure K hs.convex p.1 ⟨_,hi⟩ χ (boundaryParameter K χ hb p) _
      (fun z => hK.isClosed.frontier_subset (hb ▸ mem_range_self z))
      (boundaryParameter_point K χ hb p) (hχ.differentiable (by simp) _).hasDerivAt c)

theorem raw_zero_cannot_enter_at_boundary (p:frontier K): (0:ℂ)∉Entry K p.1 := by
  rintro ⟨δ,_,hi⟩
  simp only [smul_zero,add_zero] at hi
  exact p.2.2 hi

#print axioms raw_actual_reflection_admission
#print axioms raw_mirror_twice
#print axioms raw_chosen_actual_boundary
#print axioms raw_actual_mirror_equivalence
#print axioms raw_mirrored_state_genuinely_enters
#print axioms raw_inverse_mirror_genuinely_exits
#print axioms raw_actual_return_exists
#print axioms raw_return_inverse_identities
#print axioms raw_actual_reverse_formula
#print axioms raw_return_unit_speed
#print axioms raw_return_real_entry
#print axioms raw_return_is_actual_first_hit
#print axioms raw_mirror_tangential_component
#print axioms raw_two_sided_tangent_closure
#print axioms raw_tangent_perturbed_entry
#print axioms raw_zero_cannot_enter_at_boundary
end CannasSpecularRaw
