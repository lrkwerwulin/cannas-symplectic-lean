import CannasHarness.Chapter05NativeQuotientAnnulus
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.InnerProductSpace.Continuous
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05OriginalChiOrientation
open Ch05ActualSpecularReturn Ch05CanonicalTangentLine Ch05CanonicalInwardNormal
open Ch05ActualAnnulusPhase Ch05ActualInwardHalfPlane

def originalBoundaryPoint (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K) (s:ℝ):frontier K :=
  ⟨χ s,hb ▸ mem_range_self s⟩

def orientationValue (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K) (c:ℂ) (s:ℝ):ℝ :=
  inner ℝ (deriv χ s) (canonicalTangent K χ hb c (originalBoundaryPoint K χ hb s))

theorem original_derivative_canonical_line (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (s:ℝ):
    deriv χ s=canonicalTangent K χ hb c (originalBoundaryPoint K χ hb s) ∨
    deriv χ s= -canonicalTangent K χ hb c (originalBoundaryPoint K χ hb s) := by
  let p:=originalBoundaryPoint K χ hb s
  have hB:=curve_tangent_line_unique K hs.convex p.1 p.2 ⟨c,hc⟩ χ χ
    (boundaryParameter K χ hb p) s (boundaryTangent K χ hb p) (deriv χ s)
    (fun a => hK.frontier_subset (hb ▸ mem_range_self a))
    (fun a => hK.frontier_subset (hb ▸ mem_range_self a))
    (boundaryParameter_point K χ hb p) rfl
    (hχ.differentiable (by simp) _).hasDerivAt (hχ.differentiable (by simp) _).hasDerivAt
    (boundaryTangent_norm K χ hb hu p) (hu s)
  rcases canonicalTangent_original_line K hK hs χ hχ hb hu c hc p with he|he <;>
    rcases hB with hB|hB
  · exact Or.inl (he.trans hB).symm
  · right
    calc
      deriv χ s= -boundaryTangent K χ hb p:=by rw [hB,neg_neg]
      _= -canonicalTangent K χ hb c p:=congrArg Neg.neg he.symm
  · right
    calc
      deriv χ s=boundaryTangent K χ hb p:=hB.symm
      _= -canonicalTangent K χ hb c p:=by rw [he,neg_neg]
  · left
    rw [he,hB,neg_neg]

theorem orientationValue_spec (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (s:ℝ):
    (orientationValue K χ hb c s=1 ∨ orientationValue K χ hb c s= -1) ∧
    deriv χ s=orientationValue K χ hb c s • canonicalTangent K χ hb c (originalBoundaryPoint K χ hb s) := by
  have hn:=canonicalTangent_norm K hK hs χ hχ hb hu c hc (originalBoundaryPoint K χ hb s)
  rcases original_derivative_canonical_line K hK hs χ hχ hb hu c hc s with he|he
  · have hv:orientationValue K χ hb c s=1:=by
      unfold orientationValue;rw [he,real_inner_self_eq_norm_sq,hn];norm_num
    exact ⟨Or.inl hv,by rw [hv,one_smul];exact he⟩
  · have hv:orientationValue K χ hb c s= -1:=by
      unfold orientationValue;rw [he,inner_neg_left,real_inner_self_eq_norm_sq,hn];norm_num
    exact ⟨Or.inr hv,by rw [hv,neg_one_smul];exact he⟩

theorem continuous_orientationValue (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K):Continuous (orientationValue K χ hb c) := by
  have hbp:Continuous (originalBoundaryPoint K χ hb):=hχ.continuous.subtype_mk _
  have he:Continuous (fun s:ℝ => canonicalTangent K χ hb c (originalBoundaryPoint K χ hb s)):=
    (continuous_canonicalTangent K hK hs χ hχ hb hu hp c hc).comp hbp
  exact (hχ.continuous_deriv (by simp)).inner he

/-- The sign is genuinely GLOBAL: continuity on connected real parameter
space into the discrete two-point set forces a fixed original orientation.
No simple-curve or quotient injectivity assumption is needed here. -/
theorem orientationValue_constant (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K) (s:ℝ):
    orientationValue K χ hb c s=orientationValue K χ hb c 0 := by
  have hD:IsDiscrete ({(-1:ℝ),1}:Set ℝ):=(Set.toFinite _).isDiscrete
  have hM:MapsTo (orientationValue K χ hb c) univ ({(-1:ℝ),1}:Set ℝ):=by
    intro a _
    rcases (orientationValue_spec K hK hs χ hχ hb hu c hc a).1 with ha|ha <;> simp [ha]
  exact isPreconnected_univ.constant_of_mapsTo hD
    (continuous_orientationValue K hK hs χ hχ hb hu hp c hc).continuousOn hM (mem_univ s) (mem_univ 0)

theorem original_derivative_fixed_orientation (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K) (s:ℝ):
    deriv χ s=orientationValue K χ hb c 0 • canonicalTangent K χ hb c (originalBoundaryPoint K χ hb s) := by
  have h:=(orientationValue_spec K hK hs χ hχ hb hu c hc s).2
  rw [orientationValue_constant K hK hs χ hχ hb hu hp c hc s] at h
  exact h

/-- Every original parameter at a point has the SAME oriented unit
velocity, not just the same unoriented mirror line. -/
theorem original_derivatives_same_point (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K) (a b:ℝ) (hab:χ a=χ b):
    deriv χ a=deriv χ b := by
  rw [original_derivative_fixed_orientation K hK hs χ hχ hb hu hp c hc a,
    original_derivative_fixed_orientation K hK hs χ hχ hb hu hp c hc b]
  congr 2
  exact Subtype.ext hab

theorem selected_original_tangent_fixed_orientation (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K) (p:frontier K):
    boundaryTangent K χ hb p=orientationValue K χ hb c 0 • canonicalTangent K χ hb c p := by
  have h:=original_derivative_fixed_orientation K hK hs χ hχ hb hu hp c hc (boundaryParameter K χ hb p)
  have he:originalBoundaryPoint K χ hb (boundaryParameter K χ hb p)=p:=
    Subtype.ext (boundaryParameter_point K χ hb p)
  rw [he] at h
  exact h

theorem continuous_selected_original_tangent (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K):Continuous (boundaryTangent K χ hb) := by
  have he:Continuous (fun p:frontier K => orientationValue K χ hb c 0 • canonicalTangent K χ hb c p):=
    continuous_const.smul (continuous_canonicalTangent K hK hs χ hχ hb hu hp c hc)
  convert he using 1
  funext p
  exact selected_original_tangent_fixed_orientation K hK hs χ hχ hb hu hp c hc p

#print axioms original_derivative_canonical_line
#print axioms orientationValue_spec
#print axioms continuous_orientationValue
#print axioms orientationValue_constant
#print axioms original_derivative_fixed_orientation
#print axioms original_derivatives_same_point
#print axioms selected_original_tangent_fixed_orientation
#print axioms continuous_selected_original_tangent
end CannasHarness.Smooth.Ch05OriginalChiOrientation
