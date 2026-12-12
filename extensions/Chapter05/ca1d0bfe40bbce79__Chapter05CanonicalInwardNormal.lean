import CannasHarness.Chapter05ContinuousSpecularReturn
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology Complex ComplexConjugate
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05CanonicalInwardNormal
open Ch05NativePlaneReflection Ch05ActualInwardCone Ch05ActualSpecularReturn
open Ch05CanonicalTangentLine Ch05ContinuousSpecularReturn

/-- Actual normal projection of an interior-point displacement, expressed
through the already proved canonical mirror, not a supplied normal. -/
def normalRaw (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K) (c:ℂ) (p:frontier K):ℂ :=
  (1/2:ℝ) • ((c-p.1)-tangentReflection (boundaryTangent K χ hb p) (c-p.1))

def inwardNormal (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K) (c:ℂ) (p:frontier K):ℂ :=
  ‖normalRaw K χ hb c p‖⁻¹ • normalRaw K χ hb c p

def canonicalTangent (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K) (c:ℂ) (p:frontier K):ℂ :=
  Complex.I*inwardNormal K χ hb c p

theorem normalRaw_eq_projection (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K) (c:ℂ) (p:frontier K):
    normalRaw K χ hb c p=(c-p.1)-inner ℝ (c-p.1) (boundaryTangent K χ hb p) • boundaryTangent K χ hb p := by
  unfold normalRaw tangentReflection
  module

theorem normalRaw_enters (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (_hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (p:frontier K):normalRaw K χ hb c p∈Entry K p.1 := by
  have hm:c-p.1∈Entry K p.1:=⟨1,zero_lt_one,by simpa [sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hc⟩
  have ht:=tangent_smul_mem_entry_closure K hs.convex p.1 ⟨c,hc⟩ χ (boundaryParameter K χ hb p)
    (boundaryTangent K χ hb p) (fun a => hK.frontier_subset (hb ▸ mem_range_self a))
    (boundaryParameter_point K χ hb p) (hχ.differentiable (by simp) _).hasDerivAt
    (-inner ℝ (c-p.1) (boundaryTangent K χ hb p))
  have he:=entry_add_closure K hs.convex p.1 hm ht
  rw [normalRaw_eq_projection]
  simpa only [neg_smul,sub_eq_add_neg] using he

theorem normalRaw_ne_zero (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (p:frontier K):normalRaw K χ hb c p≠0 := by
  intro hz
  obtain ⟨δ,_,hi⟩:=normalRaw_enters K hK hs χ hχ hb hu c hc p
  rw [hz,smul_zero,add_zero] at hi
  exact p.2.2 hi

theorem inwardNormal_norm (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (p:frontier K):‖inwardNormal K χ hb c p‖=1 := by
  rw [inwardNormal,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (normalRaw_ne_zero K hK hs χ hχ hb hu c hc p))]

theorem inwardNormal_enters (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (p:frontier K):inwardNormal K χ hb c p∈Entry K p.1 :=
  entry_smul K p.1 (inv_pos.mpr (norm_pos_iff.mpr (normalRaw_ne_zero K hK hs χ hχ hb hu c hc p)))
    (normalRaw_enters K hK hs χ hχ hb hu c hc p)

theorem inwardNormal_perp_original_tangent (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K)
    (hu:∀a,‖deriv χ a‖=1) (c:ℂ) (p:frontier K):
    inner ℝ (inwardNormal K χ hb c p) (boundaryTangent K χ hb p)=0 := by
  have hz:inner ℝ (normalRaw K χ hb c p) (boundaryTangent K χ hb p)=0:=by
    rw [normalRaw_eq_projection]
    simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      boundaryTangent_norm K χ hb hu p,one_pow,mul_one,sub_self]
  rw [inwardNormal,real_inner_smul_left,hz,mul_zero]

theorem I_mul_perp (n:ℂ):inner ℝ (Complex.I*n) n=0 := by
  rw [real_inner_comm,Complex.inner]
  rw [show Complex.I*n*conj n=Complex.I*(n*conj n) by ring,Complex.mul_conj']
  simp [←Complex.ofReal_pow]

theorem canonicalTangent_norm (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (p:frontier K):‖canonicalTangent K χ hb c p‖=1 := by
  rw [canonicalTangent,norm_mul,Complex.norm_I,inwardNormal_norm K hK hs χ hχ hb hu c hc p,one_mul]

theorem canonicalTangent_perp (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K) (c:ℂ) (p:frontier K):
    inner ℝ (canonicalTangent K χ hb c p) (inwardNormal K χ hb c p)=0 := I_mul_perp _

/-- The constructed continuous tangent lies in the ACTUAL original
boundary line, not an arbitrary orthonormal frame. -/
theorem canonicalTangent_original_line (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (p:frontier K):
    canonicalTangent K χ hb c p=boundaryTangent K χ hb p ∨
    canonicalTangent K χ hb c p= -boundaryTangent K χ hb p := by
  have ht0:inner ℝ (boundaryTangent K χ hb p) (inwardNormal K χ hb c p)=0 := by
    rw [real_inner_comm];exact inwardNormal_perp_original_tangent K χ hb hu c p
  have he0:=canonicalTangent_perp K χ hb c p
  rcases unit_projection_dichotomy (inwardNormal K χ hb c p) (boundaryTangent K χ hb p)
    (canonicalTangent K χ hb c p) (inwardNormal_norm K hK hs χ hχ hb hu c hc p)
    (boundaryTangent_norm K χ hb hu p) (canonicalTangent_norm K hK hs χ hχ hb hu c hc p)
    (ht0.trans he0.symm) with he|he
  · exact Or.inl he
  · exact Or.inr (by simpa only [tangentReflection,ht0,mul_zero,zero_smul,zero_sub] using he)

theorem canonicalTangent_smul_in_entry_closure (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (p:frontier K) (a:ℝ):
    a • canonicalTangent K χ hb c p∈closure (Entry K p.1) := by
  have ht:=fun b:ℝ => tangent_smul_mem_entry_closure K hs.convex p.1 ⟨c,hc⟩ χ
    (boundaryParameter K χ hb p) (boundaryTangent K χ hb p)
    (fun a => hK.frontier_subset (hb ▸ mem_range_self a)) (boundaryParameter_point K χ hb p)
    (hχ.differentiable (by simp) _).hasDerivAt b
  rcases canonicalTangent_original_line K hK hs χ hχ hb hu c hc p with he|he
  · rw [he];exact ht a
  · rw [he,smul_neg,←neg_smul];exact ht (-a)

theorem continuous_normalRaw (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ):Continuous (normalRaw K χ hb c) := by
  have hf:Continuous (fun p:frontier K => (p.1,c-p.1)):=continuous_subtype_val.prodMk (continuous_const.sub continuous_subtype_val)
  have hm:Continuous (fun p:frontier K => c-p.1):=continuous_const.sub continuous_subtype_val
  have hr:Continuous (fun p:frontier K => tangentReflection (boundaryTangent K χ hb p) (c-p.1)):=
    (continuous_mirror_family K hK hs χ hχ hb hu hp _ hf (fun p => p.2)).snd
  exact continuous_const.smul (hm.sub hr)

theorem continuous_inwardNormal (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K):Continuous (inwardNormal K χ hb c) := by
  have hn:=continuous_normalRaw K hK hs χ hχ hb hu hp c
  exact (hn.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (normalRaw_ne_zero K hK hs χ hχ hb hu c hc p))).smul hn

theorem continuous_canonicalTangent (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (c:ℂ) (hc:c∈interior K):Continuous (canonicalTangent K χ hb c) :=
  continuous_const.mul (continuous_inwardNormal K hK hs χ hχ hb hu hp c hc)

#print axioms normalRaw_eq_projection
#print axioms normalRaw_enters
#print axioms normalRaw_ne_zero
#print axioms inwardNormal_norm
#print axioms inwardNormal_enters
#print axioms inwardNormal_perp_original_tangent
#print axioms I_mul_perp
#print axioms canonicalTangent_norm
#print axioms canonicalTangent_perp
#print axioms canonicalTangent_original_line
#print axioms canonicalTangent_smul_in_entry_closure
#print axioms continuous_normalRaw
#print axioms continuous_inwardNormal
#print axioms continuous_canonicalTangent
end CannasHarness.Smooth.Ch05CanonicalInwardNormal
