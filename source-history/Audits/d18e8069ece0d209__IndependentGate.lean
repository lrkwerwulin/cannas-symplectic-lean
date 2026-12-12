import CannasHarness.Chapter05OriginalArcSmoothInverse
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasChiRaw
open CannasHarness.Smooth
open Ch05CompactRayExit Ch05InwardChordHomeomorph Ch05ReversibleFreeFlight Ch05ActualSpecularReturn
open Ch05CanonicalInwardNormal Ch05PhaseProductHomeomorph Ch05ActualAnnulusPhase Ch05NativeQuotientAnnulus
open Ch05OriginalChiOrientation Ch05OriginalChiCircle Ch05OriginalChiAnnulus Ch05OriginalArcSmoothInverse
variable (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
variable (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
variable (hp:Function.Periodic χ 1) (hId:BookOneTurnIdentification χ)
local notation "c₀" => interiorPoint K hK.isClosed hs χ hb hu
local notation "hc₀" => interiorPoint_mem K hK.isClosed hs χ hb hu

-- The first three tests do NOT include hId.
include hχ hp in
theorem raw_global_original_orientation_without_identification:
    ∃σ:ℝ,(σ=1 ∨ σ= -1) ∧ ∀a,deriv χ a=σ • canonicalTangent K χ hb c₀ (originalBoundaryPoint K χ hb a):=
  ⟨orientationValue K χ hb c₀ 0,(orientationValue_spec K hK.isClosed hs χ hχ hb hu c₀ hc₀ 0).1,
    original_derivative_fixed_orientation K hK.isClosed hs χ hχ hb hu hp c₀ hc₀⟩

include hK hs hχ hu hp in
theorem raw_selected_original_tangent_genuinely_continuous:
    Continuous (boundaryTangent K χ hb):=
  continuous_selected_original_tangent K hK.isClosed hs χ hχ hb hu hp c₀ hc₀

include hK hs hχ hb hu hp in
theorem raw_original_oriented_derivatives_same_point (a b:ℝ) (hab:χ a=χ b):deriv χ a=deriv χ b:=
  original_derivatives_same_point K hK.isClosed hs χ hχ hb hu hp c₀ hc₀ a b hab

theorem raw_identification_exactly_quotient_injectivity:
    Function.Injective (chiCircleMap K χ hb hp) ↔ BookOneTurnIdentification χ:=
  chiCircleMap_injective_iff_oneTurn K χ hb hp

theorem raw_half_period_cannot_identify (hhalf:Function.Periodic χ (1/2:ℝ)):
    ¬BookOneTurnIdentification χ:=half_period_not_oneTurn χ hhalf

theorem raw_actual_periodic_lift_value (a:ℝ):originalChiLift χ hp (a:AddCircle (1:ℝ))=χ a:=
  originalChiLift_coe χ hp a

theorem raw_literal_chi_circle_value (a:ℝ):
    chiCircleHomeomorph K χ hχ.continuous hb hp hId (a:AddCircle (1:ℝ))=originalBoundaryPoint K χ hb a:=
  chiCircleHomeomorph_coe K χ hχ.continuous hb hp hId a

theorem raw_actual_chi_inverse_parameter (p:frontier K) (a:ℝ) (ha:χ a=p.1):
    (chiCircleHomeomorph K χ hχ.continuous hb hp hId).symm p=(a:AddCircle (1:ℝ)):=
  chiCircleHomeomorph_inverse_at_parameter K χ hχ.continuous hb hp hId p a ha

theorem raw_original_frame_true_tangential_coordinate (s:InwardPhase K) (a:ℝ) (ha:χ a=s.1.1):
    (originalFrameProductHomeomorph K hK.isClosed hs χ hχ hb hu hp c₀ hc₀ s).2.1=inner ℝ s.1.2 (deriv χ a):=
  originalFrame_at_any_parameter K hK.isClosed hs χ hχ hb hu hp c₀ hc₀ s a ha

theorem raw_original_frame_true_inverse (p:frontier K) (v:TangentialInterval) (a:ℝ) (ha:χ a=p.1):
    ((originalFrameProductHomeomorph K hK.isClosed hs χ hχ hb hu hp c₀ hc₀).symm (p,v)).1=
      (p.1,v.1 • deriv χ a+Real.sqrt (1-v.1^2) • inwardNormal K χ hb c₀ p):=
  originalFrame_inverse_velocity K hK.isClosed hs χ hχ hb hu hp c₀ hc₀ p v a ha

include hK hs hχ hb hu hp hId in
theorem raw_constructed_literal_chi_annulus:
    ∃H:InwardPhase K≃ₜ(AddCircle (1:ℝ) × TangentialInterval),∀s a,χ a=s.1.1 →
      (H s).1=(a:AddCircle (1:ℝ)) ∧ (H s).2.1=inner ℝ s.1.2 (deriv χ a):=
  ⟨chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId,
    chiAnnulus_forward_at_parameter K hK hs χ hχ hb hu hp hId⟩

theorem raw_literal_chi_inverse_physical_velocity (a:ℝ) (v:TangentialInterval):
    ((chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm ((a:AddCircle (1:ℝ)),v)).1=
      (χ a,v.1 • deriv χ a+Real.sqrt (1-v.1^2) • inwardNormal K χ hb c₀ (originalBoundaryPoint K χ hb a)):=
  chiAnnulus_inverse_at_parameter K hK hs χ hχ hb hu hp hId a v

theorem raw_literal_native_inverse_identities (s:InwardPhase K) (q:QuotientAnnulus):
    (chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm (chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId s)=s ∧
    chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId ((chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm q)=q:=
  ⟨Homeomorph.symm_apply_apply _ _,Homeomorph.apply_symm_apply _ _⟩

theorem raw_actual_chi_return_coordinates (q:QuotientAnnulus) (a:ℝ)
    (ha:χ a=exitPoint K hK hs ((chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm q)):
    (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId q).1=(a:AddCircle (1:ℝ)) ∧
    (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId q).2.1=
      inner ℝ ((chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm q).1.2 (deriv χ a):=
  chiAnnulusReturn_coordinates K hK hs χ hχ hb hu hp hId q a ha

theorem raw_true_first_collision_in_literal_coordinates (q:QuotientAnnulus) (τ:ℝ) (hτ:0<τ):
    ray ((chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm q).1.1
      ((chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm q).1.2 τ∈frontier K ↔
    τ=exitDuration K hK hs ((chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm q):=
  freeFlight_first_collision K hK hs _ τ hτ

theorem raw_literal_return_and_inverse_continuous:
    Continuous (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId) ∧
    Continuous (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId).symm:=
  ⟨(chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId).continuous_toFun,
    (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId).continuous_invFun⟩

-- Local analytic tests below do NOT include hId, K, convexity, or period.
include hχ hu in
theorem raw_actual_projection_jacobian_one (a:ℝ):HasDerivAt (projectedParameter χ a) 1 a:=
  projectedParameter_derivative_one χ hχ hu a

include hχ hu in
theorem raw_actual_native_full_smooth_local_chart (a:ℝ):
    ∃E:OpenPartialHomeomorph ℝ ℝ,a∈E.source ∧
      ContDiffOn ℝ ∞ E E.source ∧ ContDiffOn ℝ ∞ E.symm E.target ∧
      ∀s,s∈E.source → E.symm (tangentProjection χ a (χ s))=s := by
  obtain ⟨E,_,ha,_,hE,hI,hl⟩:=exists_original_arc_full_smooth_chart χ hχ hu a
  exact ⟨E,ha,hE,hI,hl⟩

include hχ hu in
theorem raw_actual_open_smooth_ambient_recovery (a:ℝ):
    ∃U:Set ℝ,IsOpen U ∧ a∈U ∧ ∃W:Set ℂ,IsOpen W ∧ χ a∈W ∧ ∃ψ:ℂ→ℝ,
      ContDiffOn ℝ ∞ ψ W ∧ ∀s,s∈U → χ s∈W ∧ ψ (χ s)=s:=
  exists_open_smooth_original_parameter_recovery χ hχ hu a

include hχ hu in
theorem raw_actual_local_original_arc_injectivity (a:ℝ):
    ∃U:Set ℝ,IsOpen U ∧ a∈U ∧ Set.InjOn χ U := by
  obtain ⟨U,hU,ha,_,_,_,ψ,_,hr⟩:=exists_open_smooth_original_parameter_recovery χ hχ hu a
  refine ⟨U,hU,ha,?_⟩
  intro s hs t ht hst
  calc
    s=ψ (χ s):=(hr s hs).2.symm
    _=ψ (χ t):=congrArg ψ hst
    _=t:=(hr t ht).2

#print axioms raw_global_original_orientation_without_identification
#print axioms raw_selected_original_tangent_genuinely_continuous
#print axioms raw_original_oriented_derivatives_same_point
#print axioms raw_identification_exactly_quotient_injectivity
#print axioms raw_half_period_cannot_identify
#print axioms raw_actual_periodic_lift_value
#print axioms raw_literal_chi_circle_value
#print axioms raw_actual_chi_inverse_parameter
#print axioms raw_original_frame_true_tangential_coordinate
#print axioms raw_original_frame_true_inverse
#print axioms raw_constructed_literal_chi_annulus
#print axioms raw_literal_chi_inverse_physical_velocity
#print axioms raw_literal_native_inverse_identities
#print axioms raw_actual_chi_return_coordinates
#print axioms raw_true_first_collision_in_literal_coordinates
#print axioms raw_literal_return_and_inverse_continuous
#print axioms raw_actual_projection_jacobian_one
#print axioms raw_actual_native_full_smooth_local_chart
#print axioms raw_actual_open_smooth_ambient_recovery
#print axioms raw_actual_local_original_arc_injectivity
end CannasChiRaw
