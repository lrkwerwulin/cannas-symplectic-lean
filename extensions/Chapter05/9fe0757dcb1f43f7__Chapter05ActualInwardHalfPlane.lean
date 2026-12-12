import CannasHarness.Chapter05CanonicalInwardNormal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Topology Complex ComplexConjugate
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05ActualInwardHalfPlane
open Ch05ActualInwardCone Ch05CanonicalInwardNormal

def normalCoord (n v:ℂ):ℝ := (v*conj n).re
def tangentCoord (n v:ℂ):ℝ := (v*conj n).im

theorem unit_rotation (n:ℂ) (hn:‖n‖=1):n*conj n=1 := by rw [Complex.mul_conj',hn];norm_num

theorem rotation_combination (n:ℂ) (hn:‖n‖=1) (a b:ℝ):
    (a • (Complex.I*n)+b • n)*conj n=(b:ℂ)+(a:ℂ)*Complex.I := by
  calc
    (a • (Complex.I*n)+b • n)*conj n=
      (b:ℂ)*(n*conj n)+(a:ℂ)*Complex.I*(n*conj n) := by simp only [Complex.real_smul];ring
    _=(b:ℂ)+(a:ℂ)*Complex.I := by rw [unit_rotation n hn];ring

theorem combination_coordinates (n:ℂ) (hn:‖n‖=1) (a b:ℝ):
    normalCoord n (a • (Complex.I*n)+b • n)=b ∧
    tangentCoord n (a • (Complex.I*n)+b • n)=a := by
  simp only [normalCoord,tangentCoord,rotation_combination n hn a b]
  simp

theorem unit_plane_decomposition (n:ℂ) (hn:‖n‖=1) (v:ℂ):
    v=tangentCoord n v • (Complex.I*n)+normalCoord n v • n := by
  have hn0:n≠0:=by intro h;rw [h,norm_zero] at hn;norm_num at hn
  have hcn:conj n≠0:=by simpa using hn0
  apply mul_right_cancel₀ hcn
  calc
    v*conj n=(normalCoord n v:ℂ)+(tangentCoord n v:ℂ)*Complex.I:=(Complex.re_add_im _).symm
    _=(tangentCoord n v • (Complex.I*n)+normalCoord n v • n)*conj n:=
      (rotation_combination n hn _ _).symm

theorem normalCoord_eq_inner (n v:ℂ):normalCoord n v=inner ℝ v n := by
  rw [real_inner_comm,Complex.inner];rfl

theorem tangentCoord_eq_inner (n v:ℂ):tangentCoord n v=inner ℝ v (Complex.I*n) := by
  rw [real_inner_comm,Complex.inner]
  unfold tangentCoord
  rw [map_mul,Complex.conj_I,show v*(-Complex.I*conj n)= -Complex.I*(v*conj n) by ring]
  simp

theorem unit_coordinate_norm (n:ℂ) (hn:‖n‖=1) (v:ℂ):
    (tangentCoord n v)^2+(normalCoord n v)^2=‖v‖^2 := by
  have hv:‖v*conj n‖=‖v‖:=by rw [norm_mul,Complex.norm_conj,hn,mul_one]
  have h:=Complex.normSq_eq_norm_sq (v*conj n)
  rw [Complex.normSq_apply,hv] at h
  dsimp [tangentCoord,normalCoord]
  nlinarith

/-- The actual entry cone IS the actual inward half-plane. The normal
was constructed, not postulated; both directions follow real entry and
limiting tangent directions, without a halfspace or curvature premise. -/
theorem entry_iff_normal_positive (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (p:frontier K) (v:ℂ):
    v∈Entry K p.1 ↔ 0<normalCoord (inwardNormal K χ hb c p) v := by
  let n:=inwardNormal K χ hb c p
  let e:=canonicalTangent K χ hb c p
  let a:=tangentCoord n v
  let b:=normalCoord n v
  have hn:‖n‖=1:=inwardNormal_norm K hK hs χ hχ hb hu c hc p
  have hne:n∈Entry K p.1:=inwardNormal_enters K hK hs χ hχ hb hu c hc p
  have hd:v=a • e+b • n:=unit_plane_decomposition n hn v
  have ht:∀r:ℝ,r • e∈closure (Entry K p.1):=
    canonicalTangent_smul_in_entry_closure K hK hs χ hχ hb hu c hc p
  have hz:(0:ℂ)∉Entry K p.1:=by
    rintro ⟨δ,_,hi⟩;simp only [smul_zero,add_zero] at hi;exact p.2.2 hi
  constructor
  · intro hv
    have hbentry:b • n∈Entry K p.1:=by
      have hi:=entry_add_closure K hs.convex p.1 hv (ht (-a))
      convert hi using 1
      rw [hd];module
    by_contra hnot
    have hb0:b≤0:=le_of_not_gt hnot
    by_cases hzero:b=0
    · apply hz
      simpa only [hzero,zero_smul] using hbentry
    · have hneg:b<0:=lt_of_le_of_ne hb0 hzero
      have hi:=entry_add K hs.convex p.1 hbentry (entry_smul K p.1 (neg_pos.mpr hneg) hne)
      apply hz
      simpa only [←add_smul,add_neg_cancel,zero_smul] using hi
  · intro hpos
    have hi:=entry_add_closure K hs.convex p.1 (entry_smul K p.1 hpos hne) (ht a)
    rw [hd]
    simpa only [add_comm] using hi

theorem unit_inward_coordinate_bounds (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (p:frontier K) (v:ℂ) (hv:‖v‖=1) (he:v∈Entry K p.1):
    tangentCoord (inwardNormal K χ hb c p) v∈Ioo (-1:ℝ) 1 ∧
    Real.sqrt (1-(tangentCoord (inwardNormal K χ hb c p) v)^2)=normalCoord (inwardNormal K χ hb c p) v := by
  let n:=inwardNormal K χ hb c p
  have hn:‖n‖=1:=inwardNormal_norm K hK hs χ hχ hb hu c hc p
  have hbpos:0<normalCoord n v:=(entry_iff_normal_positive K hK hs χ hχ hb hu c hc p v).1 he
  have hsquare:=unit_coordinate_norm n hn v
  rw [hv,one_pow] at hsquare
  have ha:(tangentCoord n v)^2<1:=by nlinarith [sq_pos_of_pos hbpos]
  constructor
  · constructor <;> nlinarith [sq_nonneg (tangentCoord n v-1),sq_nonneg (tangentCoord n v+1)]
  · rw [show 1-(tangentCoord n v)^2=(normalCoord n v)^2 by nlinarith]
    exact Real.sqrt_sq hbpos.le

/-- Actual physical velocity reconstructed from the OPEN tangential
coordinate. The inward branch is the positive square root. -/
def coordinateVelocity (K:Set ℂ) (χ:ℝ→ℂ) (hb:range χ=frontier K) (c:ℂ) (p:frontier K) (a:ℝ):ℂ :=
  a • canonicalTangent K χ hb c p+Real.sqrt (1-a^2) • inwardNormal K χ hb c p

theorem coordinateVelocity_coordinates (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (p:frontier K) (a:ℝ):
    normalCoord (inwardNormal K χ hb c p) (coordinateVelocity K χ hb c p a)=Real.sqrt (1-a^2) ∧
    tangentCoord (inwardNormal K χ hb c p) (coordinateVelocity K χ hb c p a)=a :=
  combination_coordinates _ (inwardNormal_norm K hK hs χ hχ hb hu c hc p) a _

theorem coordinateVelocity_unit_and_entry (K:Set ℂ) (hK:IsClosed K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (c:ℂ) (hc:c∈interior K) (p:frontier K) (a:ℝ) (ha:a∈Ioo (-1:ℝ) 1):
    ‖coordinateVelocity K χ hb c p a‖=1 ∧ coordinateVelocity K χ hb c p a∈Entry K p.1 := by
  have hpos:0<1-a^2:=by nlinarith [mul_pos (sub_pos.mpr ha.2) (show 0<a+1 by linarith [ha.1])]
  have hroot:0<Real.sqrt (1-a^2):=Real.sqrt_pos.2 hpos
  have hsqrt:Real.sqrt (1-a^2)^2=1-a^2:=Real.sq_sqrt hpos.le
  have hn:=inwardNormal_norm K hK hs χ hχ hb hu c hc p
  have hv:=unit_coordinate_norm _ hn (coordinateVelocity K χ hb c p a)
  have hco:=coordinateVelocity_coordinates K hK hs χ hχ hb hu c hc p a
  rw [hco.1,hco.2] at hv
  constructor
  · nlinarith [norm_nonneg (coordinateVelocity K χ hb c p a)]
  · exact (entry_iff_normal_positive K hK hs χ hχ hb hu c hc p _).2 (hco.1.symm ▸ hroot)

#print axioms unit_rotation
#print axioms rotation_combination
#print axioms combination_coordinates
#print axioms unit_plane_decomposition
#print axioms normalCoord_eq_inner
#print axioms tangentCoord_eq_inner
#print axioms unit_coordinate_norm
#print axioms entry_iff_normal_positive
#print axioms unit_inward_coordinate_bounds
#print axioms coordinateVelocity_coordinates
#print axioms coordinateVelocity_unit_and_entry
end CannasHarness.Smooth.Ch05ActualInwardHalfPlane
