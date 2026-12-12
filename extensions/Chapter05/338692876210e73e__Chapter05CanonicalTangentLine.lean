import CannasHarness.Chapter05ActualSpecularReturn
import Mathlib.Algebra.Field.Periodic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology Complex ComplexConjugate
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05CanonicalTangentLine
open Ch05NativePlaneReflection Ch05ActualInwardCone Ch05ActualSpecularReturn

/-- If two true plane vectors have different real lines, their actual
rotated coordinates give a basis; explicit coefficients, no basis input. -/
theorem rotated_plane_span (t u:ℂ) (hu:‖u‖=1) (him:(t*conj u).im≠0) (z:ℂ):
    ∃a b:ℝ,z=a • t+b • u := by
  let T:=t*conj u
  let Z:=z*conj u
  let a:=Z.im/T.im
  let b:=Z.re-a*T.re
  have huu:u*conj u=1:=by rw [Complex.mul_conj',hu];norm_num
  have hu0:u≠0:=by intro h;rw [h,norm_zero] at hu;norm_num at hu
  have hcu:conj u≠0:=by simpa using hu0
  refine ⟨a,b,?_⟩
  apply mul_right_cancel₀ hcu
  calc
    z*conj u=(a:ℂ)*(t*conj u)+(b:ℂ)*(u*conj u) := by
      rw [huu]
      apply Complex.ext
      · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,sub_zero,mul_one]
        change Z.re=a*T.re+b
        dsimp [b];ring
      · simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,add_zero,Complex.one_im,mul_zero]
        change Z.im=(Z.im/T.im)*T.im
        exact (div_mul_cancel₀ _ him).symm
    _=(a • t+b • u)*conj u := by simp only [Complex.real_smul];ring

/-- The original unit derivative rules out a constant boundary curve;
strict convexity of its two actual distinct points yields a true interior
point. No nonempty-interior hypothesis is added to the final theorem. -/
theorem original_boundary_interior_nonempty (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1):
    (interior K).Nonempty := by
  have hn:¬∀a:ℝ,χ a=χ 0 := by
    intro hc
    have he:χ=fun _ => χ 0:=funext hc
    have hz:deriv χ 0=0:=by rw [he];simp
    have hh:=hu 0;rw [hz,norm_zero] at hh;norm_num at hh
  obtain ⟨a,ha⟩:=not_forall.mp hn
  have hm:∀a,χ a∈K:=fun a => hK.frontier_subset (hb ▸ mem_range_self a)
  exact ⟨(1/2:ℝ) • χ a+(1/2:ℝ) • χ 0,hs (hm a) (hm 0) ha (by norm_num) (by norm_num) (by norm_num)⟩

/-- Two actual unit tangents at the same boundary point span the same
real line. Otherwise their full real span lies in the closed entry cone,
forcing ZERO to be a genuine entry at a boundary point, a contradiction. -/
theorem curve_tangent_line_unique (K:Set ℂ) (hK:Convex ℝ K) (p:ℂ)
    (hp:p∈frontier K) (hn:(interior K).Nonempty)
    (γ η:ℝ→ℂ) (a b:ℝ) (t u:ℂ)
    (hg:∀s,γ s∈K) (he:∀s,η s∈K) (hgp:γ a=p) (hep:η b=p)
    (hdg:HasDerivAt γ t a) (hde:HasDerivAt η u b) (ht:‖t‖=1) (hu:‖u‖=1):
    t=u ∨ t= -u := by
  have him:(t*conj u).im=0:=by
    by_contra hi
    obtain ⟨q,hq⟩:=hn
    let v:=q-p
    have hv:v∈Entry K p:=⟨1,zero_lt_one,by simpa [v,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using hq⟩
    obtain ⟨c,d,heq⟩:=rotated_plane_span t u hu hi (-v)
    have hc:c • t∈(entryCone K hK p).closure:=
      tangent_smul_mem_entry_closure K hK p ⟨q,hq⟩ γ a t hg hgp hdg c
    have hd:d • u∈(entryCone K hK p).closure:=
      tangent_smul_mem_entry_closure K hK p ⟨q,hq⟩ η b u he hep hde d
    have hneg:-v∈closure (Entry K p):=by rw [heq];exact (entryCone K hK p).closure.add_mem hc hd
    have hz: (0:ℂ)∈Entry K p:=by simpa only [add_neg_cancel] using entry_add_closure K hK p hv hneg
    obtain ⟨δ,_,hz⟩:=hz
    simp only [smul_zero,add_zero] at hz
    exact hp.2 hz
  have hnorm:‖t*conj u‖=1:=by rw [norm_mul,Complex.norm_conj,ht,hu,mul_one]
  have hnSq:=Complex.normSq_eq_norm_sq (t*conj u)
  rw [Complex.normSq_apply,hnorm,him] at hnSq
  have hfact:((t*conj u).re-1)*((t*conj u).re+1)=0:=by nlinarith
  have huu:u*conj u=1:=by rw [Complex.mul_conj',hu];norm_num
  have hu0:u≠0:=by intro h;rw [h,norm_zero] at hu;norm_num at hu
  have hcu:conj u≠0:=by simpa using hu0
  rcases mul_eq_zero.mp hfact with ha|ha
  · left;apply mul_right_cancel₀ hcu
    calc
      t*conj u=1:=Complex.ext (sub_eq_zero.mp ha) him
      _=u*conj u:=huu.symm
  · right;apply mul_right_cancel₀ hcu
    calc
      t*conj u= -1:=Complex.ext (by simpa only [Complex.neg_re,Complex.one_re] using (eq_neg_iff_add_eq_zero.mpr ha)) (by simpa using him)
      _=(-u)*conj u:=by rw [neg_mul,huu]

/-- A unit tangent mirror depends only on its SQUARE, not tangent
orientation. This is an actual complex-coordinate equality. -/
theorem reflection_eq_square_conj (t v:ℂ) (ht:‖t‖=1):
    tangentReflection t v=t^2*conj v := by
  have ht0:t≠0:=by intro h;rw [h,norm_zero] at ht;norm_num at ht
  have hct:conj t≠0:=by simpa using ht0
  have htt:t*conj t=1:=by rw [Complex.mul_conj',ht];norm_num
  apply mul_right_cancel₀ hct
  calc
    tangentReflection t v*conj t=conj (v*conj t):=reflection_rotated t v ht
    _=conj v*t:=by simp only [map_mul,conj_conj]
    _=conj v*t*(t*conj t):=by rw [htt,mul_one]
    _=(t^2*conj v)*conj t:=by ring

/-- The actual original parameter choice gives the SAME tangent square
as every other actual parameter at that original boundary point. -/
theorem boundaryTangent_square_at_parameter (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (p:frontier K) (a:ℝ) (ha:χ a=p.1):
    (boundaryTangent K χ hb p)^2=(deriv χ a)^2 := by
  have hm:∀a,χ a∈K:=fun a => hK.frontier_subset (hb ▸ mem_range_self a)
  have hl:=curve_tangent_line_unique K hs.convex p.1 p.2
    (original_boundary_interior_nonempty K hK hs χ hb hu) χ χ (boundaryParameter K χ hb p) a
    (boundaryTangent K χ hb p) (deriv χ a) hm hm (boundaryParameter_point K χ hb p) ha
    (hχ.differentiable (by simp) _).hasDerivAt (hχ.differentiable (by simp) _).hasDerivAt
    (boundaryTangent_norm K χ hb hu p) (hu a)
  rcases hl with hl|hl
  · rw [hl]
  · rw [hl];ring

/-- True mirror at a point is independent of the parameter selected on
χ, even if the tangent orientation differs. -/
theorem mirror_at_any_parameter (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (p:frontier K) (a:ℝ) (ha:χ a=p.1) (v:ℂ):
    tangentReflection (boundaryTangent K χ hb p) v=tangentReflection (deriv χ a) v := by
  rw [reflection_eq_square_conj _ _ (boundaryTangent_norm K χ hb hu p),
    reflection_eq_square_conj _ _ (hu a),boundaryTangent_square_at_parameter K hK hs χ hχ hb hu p a ha]

#print axioms rotated_plane_span
#print axioms original_boundary_interior_nonempty
#print axioms curve_tangent_line_unique
#print axioms reflection_eq_square_conj
#print axioms boundaryTangent_square_at_parameter
#print axioms mirror_at_any_parameter
end CannasHarness.Smooth.Ch05CanonicalTangentLine
