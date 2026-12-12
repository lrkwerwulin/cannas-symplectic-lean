import CannasHarness.Chapter05ActualInwardCone
import Mathlib.Analysis.Calculus.ContDiff.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05ActualSpecularReturn
open Ch05NativePlaneReflection Ch05NativeConvexFlight Ch05CompactRayExit
open Ch05InwardChordHomeomorph Ch05ReversibleFreeFlight Ch05ActualInwardCone

/-- The actual mirror is an involution, not velocity negation. -/
theorem reflection_involution (t v:ℂ) (ht:‖t‖=1):
    tangentReflection t (tangentReflection t v)=v := by
  unfold tangentReflection
  rw [show inner ℝ ((2*inner ℝ v t) • t-v) t=inner ℝ v t from reflection_inner t v ht]
  module

theorem reflection_neg (t v:ℂ):tangentReflection t (-v)= -tangentReflection t v := by
  simp only [tangentReflection,inner_neg_left]
  module

/-- A REAL specular reflection across an actual differentiable boundary
tangent takes actual outward motion to actual inward motion. Convexity
and the TWO-SIDED actual boundary curve prove the entire entry-domain
condition; no normal, halfspace, curvature or reflection-admission input. -/
theorem specular_enters (K:Set ℂ) (hK:Convex ℝ K) (p v:ℂ)
    (γ:ℝ→ℂ) (a:ℝ) (t:ℂ) (hg:∀ s,γ s∈K) (hp:γ a=p)
    (hd:HasDerivAt γ t a) (hv:-v∈Entry K p):tangentReflection t v∈Entry K p := by
  obtain ⟨δ,hδ,hi⟩:=hv
  have hn:(interior K).Nonempty:=⟨_,hi⟩
  have ht:=tangent_smul_mem_entry_closure K hK p hn γ a t hg hp hd (2*inner ℝ v t)
  have he: -v+(2*inner ℝ v t) • t∈Entry K p :=
    entry_add_closure K hK p ⟨δ,hδ,hi⟩ ht
  simpa only [tangentReflection,sub_eq_add_neg,add_comm] using he

/-- Choose a parameter on the ORIGINAL boundary curve, not a normal or
reflection map witness. Independence/continuity of this tangent-line
choice is deliberately NOT asserted by the present set equivalence. -/
def boundaryParameter (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K) (p:frontier K):ℝ :=
  Classical.choose (show ∃a,χ a=p.1 from by rw [←mem_range,hb];exact p.2)

theorem boundaryParameter_point (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K) (p:frontier K):
    χ (boundaryParameter K χ hb p)=p.1 :=
  Classical.choose_spec (show ∃a,χ a=p.1 from by rw [←mem_range,hb];exact p.2)

def boundaryTangent (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K) (p:frontier K):ℂ :=
  deriv χ (boundaryParameter K χ hb p)

theorem boundaryTangent_norm (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K)
    (hu:∀a,‖deriv χ a‖=1) (p:frontier K):‖boundaryTangent K χ hb p‖=1 := hu _

/-- Actual specular reflection toggles outgoing/inward phase spaces at
the SAME point and is its own inverse. Each tangent comes from the
original smooth unit boundary χ. No exit or inverse witness supplied.
This is an actual Equiv; global tangent-line continuity is separate. -/
def specularReflectionEquiv (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1):
    OutwardPhase K≃InwardPhase K where
  toFun:=fun s => by
    let p:frontier K:=⟨s.1.1,s.2.1⟩
    let t:=boundaryTangent K χ hb p
    have ht:‖t‖=1:=boundaryTangent_norm K χ hb hu p
    have hin:-s.1.2∈Entry K p.1:=by
      obtain ⟨δ,hδ,hi⟩:=s.2.2.2
      exact ⟨δ,hδ,by simpa only [smul_neg,sub_eq_add_neg] using hi⟩
    have he:=specular_enters K hs.convex p.1 s.1.2 χ (boundaryParameter K χ hb p) t
      (fun a => hK.isClosed.frontier_subset (hb ▸ mem_range_self a))
      (boundaryParameter_point K χ hb p)
      (hχ.differentiable (by simp) _).hasDerivAt hin
    exact ⟨(s.1.1,tangentReflection t s.1.2),s.2.1,(reflection_norm t s.1.2 ht).trans s.2.2.1,he⟩
  invFun:=fun s => by
    let p:frontier K:=⟨s.1.1,s.2.1⟩
    let t:=boundaryTangent K χ hb p
    have ht:‖t‖=1:=boundaryTangent_norm K χ hb hu p
    have hin:-(-s.1.2)∈Entry K p.1:=by
      change ∃δ:ℝ,0<δ ∧ s.1.1+δ • (-(-s.1.2))∈interior K
      simpa only [neg_neg,ray] using s.2.2.2
    have he:=specular_enters K hs.convex p.1 (-s.1.2) χ (boundaryParameter K χ hb p) t
      (fun a => hK.isClosed.frontier_subset (hb ▸ mem_range_self a))
      (boundaryParameter_point K χ hb p)
      (hχ.differentiable (by simp) _).hasDerivAt hin
    refine ⟨(s.1.1,tangentReflection t s.1.2),s.2.1,(reflection_norm t s.1.2 ht).trans s.2.2.1,?_⟩
    obtain ⟨δ,hδ,hi⟩:=he
    exact ⟨δ,hδ,by simpa only [reflection_neg,smul_neg,sub_eq_add_neg] using hi⟩
  left_inv:=by
    intro s;apply Subtype.ext;apply Prod.ext
    · rfl
    · exact reflection_involution _ _ (boundaryTangent_norm K χ hb hu _)
  right_inv:=by
    intro s;apply Subtype.ext;apply Prod.ext
    · rfl
    · exact reflection_involution _ _ (boundaryTangent_norm K χ hb hu _)

/-- Genuine reversible reflected billiard return on ACTUAL inward unit
states: constructed first collision THEN true specular mirror at that
point. No return, inverse, or admissibility witness assumed. This theorem
does not yet identify the original annulus or prove smoothness/area. -/
def billiardReturnEquiv (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1):
    InwardPhase K≃InwardPhase K :=
  (freeFlightHomeomorph K hK hs).toEquiv.trans (specularReflectionEquiv K hK hs χ hχ hb hu)

theorem billiardReturn_position (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (s:InwardPhase K):
    (billiardReturnEquiv K hK hs χ hχ hb hu s).1.1=exitPoint K hK hs s :=
  congrArg (fun q : ℂ × ℂ => q.1) (freeFlight_value K hK hs s)

theorem billiardReturn_velocity (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (s:InwardPhase K):
    (billiardReturnEquiv K hK hs χ hχ hb hu s).1.2=
      tangentReflection (boundaryTangent K χ hb ⟨exitPoint K hK hs s,(exit_spec K hK hs s).endpoint⟩) s.1.2 := by
  change tangentReflection _ _=tangentReflection _ _
  apply congrArg₂ tangentReflection
  · apply congrArg (boundaryTangent K χ hb)
    apply Subtype.ext
    exact congrArg (fun q : ℂ × ℂ => q.1) (freeFlight_value K hK hs s)
  · have hv:=congrArg (fun q : ℂ × ℂ => q.2) (freeFlight_value K hK hs s)
    exact hv

#print axioms reflection_involution
#print axioms reflection_neg
#print axioms specular_enters
#print axioms boundaryParameter_point
#print axioms boundaryTangent_norm
#print axioms specularReflectionEquiv
#print axioms billiardReturnEquiv
#print axioms billiardReturn_position
#print axioms billiardReturn_velocity
end CannasHarness.Smooth.Ch05ActualSpecularReturn
