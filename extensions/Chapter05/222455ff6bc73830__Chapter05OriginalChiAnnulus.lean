import CannasHarness.Chapter05OriginalChiCircle
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05OriginalChiAnnulus
open Ch05NativePlaneReflection Ch05CompactRayExit Ch05InwardChordHomeomorph Ch05ActualSpecularReturn
open Ch05ContinuousSpecularReturn Ch05CanonicalInwardNormal Ch05ActualInwardHalfPlane
open Ch05PhaseProductHomeomorph Ch05ActualAnnulusPhase Ch05NativeQuotientAnnulus
open Ch05OriginalChiOrientation Ch05OriginalChiCircle

def signIntervalHomeomorph (σ:ℝ) (hσ:σ=1 ∨ σ= -1):TangentialInterval≃ₜTangentialInterval where
  toEquiv:={
    toFun:=fun a => ⟨σ*a.1,by rcases hσ with h|h <;> rw [h] <;> simp only [one_mul,neg_one_mul] <;> constructor <;> linarith [a.2.1,a.2.2]⟩
    invFun:=fun a => ⟨σ*a.1,by rcases hσ with h|h <;> rw [h] <;> simp only [one_mul,neg_one_mul] <;> constructor <;> linarith [a.2.1,a.2.2]⟩
    left_inv:=by intro a;apply Subtype.ext;change σ*(σ*a.1)=a.1;rcases hσ with h|h <;> rw [h] <;> ring
    right_inv:=by intro a;apply Subtype.ext;change σ*(σ*a.1)=a.1;rcases hσ with h|h <;> rw [h] <;> ring }
  continuous_toFun:=(continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun:=(continuous_const.mul continuous_subtype_val).subtype_mk _

theorem sign_square (σ a:ℝ) (hσ:σ=1 ∨ σ= -1):(σ*a)^2=a^2 := by rcases hσ with h|h <;> rw [h] <;> ring

theorem original_tangent_at_any_parameter (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K) (p:frontier K) (a:ℝ) (ha:χ a=p.1):
    boundaryTangent K χ hb p=deriv χ a :=
  original_derivatives_same_point K hK hs χ hχ hb hu hp c hc
    (boundaryParameter K χ hb p) a ((boundaryParameter_point K χ hb p).trans ha.symm)

def originalFrameProductHomeomorph (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K):InwardPhase K≃ₜ(frontier K × TangentialInterval) :=
  (phaseProductHomeomorph K hK hs χ hχ hb hu hp c hc).trans
    ((Homeomorph.refl (frontier K)).prodCongr
      (signIntervalHomeomorph (orientationValue K χ hb c 0) (orientationValue_spec K hK hs χ hχ hb hu c hc 0).1))

theorem originalFrame_tangential (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K) (s:InwardPhase K):
    (originalFrameProductHomeomorph K hK hs χ hχ hb hu hp c hc s).2.1=
      inner ℝ s.1.2 (boundaryTangent K χ hb ⟨s.1.1,s.2.1⟩) := by
  change orientationValue K χ hb c 0*tangentCoord (inwardNormal K χ hb c ⟨s.1.1,s.2.1⟩) s.1.2=_
  rw [tangentCoord_eq_inner]
  change orientationValue K χ hb c 0*inner ℝ s.1.2 (canonicalTangent K χ hb c ⟨s.1.1,s.2.1⟩)=_
  rw [selected_original_tangent_fixed_orientation K hK hs χ hχ hb hu hp c hc,real_inner_smul_right]

theorem originalFrame_at_any_parameter (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K) (s:InwardPhase K) (a:ℝ) (ha:χ a=s.1.1):
    (originalFrameProductHomeomorph K hK hs χ hχ hb hu hp c hc s).2.1=inner ℝ s.1.2 (deriv χ a) := by
  rw [originalFrame_tangential K hK hs χ hχ hb hu hp c hc s,
    original_tangent_at_any_parameter K hK hs χ hχ hb hu hp c hc _ a ha]

theorem originalFrame_inverse_velocity (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K) (p:frontier K) (v:TangentialInterval)
    (a:ℝ) (ha:χ a=p.1):
    ((originalFrameProductHomeomorph K hK hs χ hχ hb hu hp c hc).symm (p,v)).1=
      (p.1,v.1 • deriv χ a+Real.sqrt (1-v.1^2) • inwardNormal K χ hb c p) := by
  let σ:=orientationValue K χ hb c 0
  have hσ:σ=1 ∨ σ= -1:=(orientationValue_spec K hK hs χ hχ hb hu c hc 0).1
  have hd:deriv χ a=σ • canonicalTangent K χ hb c p:=by
    have h:=original_derivative_fixed_orientation K hK hs χ hχ hb hu hp c hc a
    have he:originalBoundaryPoint K χ hb a=p:=Subtype.ext ha
    rwa [he] at h
  change (p.1,coordinateVelocity K χ hb c p (σ*v.1))=_
  apply Prod.ext
  · rfl
  · rw [coordinateVelocity,sign_square σ v.1 hσ,hd]
    module

/-- Literal χ arc-length phase coordinates. The ONE-TURN identification
is precisely the explicit source "Use χ to identify R/Z with X" clause.
The actual tangential coordinate is inner(v,derivχ), not gauge-frame α. -/
def chiAnnulusHomeomorph (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (hId:BookOneTurnIdentification χ):InwardPhase K≃ₜQuotientAnnulus :=
  (originalFrameProductHomeomorph K hK.isClosed hs χ hχ hb hu hp
    (interiorPoint K hK.isClosed hs χ hb hu) (interiorPoint_mem K hK.isClosed hs χ hb hu)).trans
    ((chiCircleHomeomorph K χ hχ.continuous hb hp hId).symm.prodCongr (Homeomorph.refl TangentialInterval))

theorem chiAnnulus_forward_at_parameter (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (hId:BookOneTurnIdentification χ) (s:InwardPhase K) (a:ℝ) (ha:χ a=s.1.1):
    (chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId s).1=(a:AddCircle (1:ℝ)) ∧
    (chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId s).2.1=inner ℝ s.1.2 (deriv χ a) :=
  ⟨chiCircleHomeomorph_inverse_at_parameter K χ hχ.continuous hb hp hId _ a ha,
    originalFrame_at_any_parameter K hK.isClosed hs χ hχ hb hu hp
      (interiorPoint K hK.isClosed hs χ hb hu) (interiorPoint_mem K hK.isClosed hs χ hb hu) s a ha⟩

theorem chiAnnulus_inverse_at_parameter (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (hId:BookOneTurnIdentification χ) (a:ℝ) (v:TangentialInterval):
    ((chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm ((a:AddCircle (1:ℝ)),v)).1=
      (χ a,v.1 • deriv χ a+Real.sqrt (1-v.1^2) • inwardNormal K χ hb
        (interiorPoint K hK.isClosed hs χ hb hu) (originalBoundaryPoint K χ hb a)) :=
  originalFrame_inverse_velocity K hK.isClosed hs χ hχ hb hu hp
    (interiorPoint K hK.isClosed hs χ hb hu) (interiorPoint_mem K hK.isClosed hs χ hb hu)
    (originalBoundaryPoint K χ hb a) v a rfl

def chiAnnulusReturnHomeomorph (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (hId:BookOneTurnIdentification χ):QuotientAnnulus≃ₜQuotientAnnulus :=
  ((chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm.trans
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp)).trans
    (chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId)

/-- True original source-coordinate motion: y is the ACTUAL first
collision parameter and w the incoming tangential component there. -/
theorem chiAnnulusReturn_coordinates (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (hId:BookOneTurnIdentification χ) (q:QuotientAnnulus) (a:ℝ)
    (ha:χ a=exitPoint K hK hs ((chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm q)):
    (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId q).1=(a:AddCircle (1:ℝ)) ∧
    (chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId q).2.1=
      inner ℝ ((chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm q).1.2 (deriv χ a) := by
  let s:=(chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId).symm q
  let r:=billiardReturnHomeomorph K hK hs χ hχ hb hu hp s
  have he:χ a=r.1.1:=ha.trans (billiardReturn_position K hK hs χ hχ hb hu s).symm
  have hr:=chiAnnulus_forward_at_parameter K hK hs χ hχ hb hu hp hId r a he
  refine ⟨hr.1,?_⟩
  change (chiAnnulusHomeomorph K hK hs χ hχ hb hu hp hId r).2.1=_
  rw [hr.2]
  have hv:r.1.2=tangentReflection (deriv χ a) s.1.2:=
    billiardReturn_velocity_at_any_parameter K hK hs χ hχ hb hu hp s a ha
  rw [hv,Ch05NativePlaneReflection.reflection_inner _ _ (hu a)]

#print axioms signIntervalHomeomorph
#print axioms sign_square
#print axioms original_tangent_at_any_parameter
#print axioms originalFrameProductHomeomorph
#print axioms originalFrame_tangential
#print axioms originalFrame_at_any_parameter
#print axioms originalFrame_inverse_velocity
#print axioms chiAnnulusHomeomorph
#print axioms chiAnnulus_forward_at_parameter
#print axioms chiAnnulus_inverse_at_parameter
#print axioms chiAnnulusReturnHomeomorph
#print axioms chiAnnulusReturn_coordinates
end CannasHarness.Smooth.Ch05OriginalChiAnnulus
