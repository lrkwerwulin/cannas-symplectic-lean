import CannasHarness.CodexAIGCChapter25NativeHopfSphereMap

/-! Both genuine affine inverse coordinates of the same quadratic
map, including the exact polar exceptional sets. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff InnerProductSpace BigOperators ComplexConjugate
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

attribute [local instance] hopfProjectiveTopology

local notation "S₃" => ReebUnitSphere 1
local notation "CP₁" => HopfProjective 1

/-- Upper affine coordinate, with the south pole denominator. -/
def hopfNorthRatio (u : HopfS2) : ℂ :=
  (⟨u.val 0,u.val 1⟩ : ℂ) / (↑(1+u.val 2) : ℂ)

/-- Lower affine coordinate. Conjugation assures reciprocal, not
conjugate reciprocal, coordinates on the overlap. -/
def hopfSouthRatio (u : HopfS2) : ℂ :=
  (⟨u.val 0,-u.val 1⟩ : ℂ) / (↑(1-u.val 2) : ℂ)

theorem hopfSphereCoordinates_sq (u : HopfS2) :
    (u.val 0)^2 + (u.val 1)^2 + (u.val 2)^2 = 1 := by
  have h : ‖u.val‖^2 = 1 := by rw [mem_sphere_zero_iff_norm.mp u.property,one_pow]
  simpa only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs] using h

theorem hopfSphere_height_bounds (u : HopfS2) : -1 ≤ u.val 2 ∧ u.val 2 ≤ 1 := by
  have h := hopfSphereCoordinates_sq u
  constructor <;> nlinarith only [h,sq_nonneg (u.val 0),sq_nonneg (u.val 1),
    sq_nonneg (u.val 2)]

theorem hopfSphereQuadratic_one_add_z (p : S₃) :
    1 + (hopfSphereQuadratic p).val 2 = 2 * Complex.normSq (hopfCoord0 p) := by
  rw [hopfSphereQuadratic_z]
  unfold hopfHeight
  linarith only [hopfUnitNormSq p]

theorem hopfSphereQuadratic_one_sub_z (p : S₃) :
    1 - (hopfSphereQuadratic p).val 2 = 2 * Complex.normSq (hopfCoord1 p) := by
  rw [hopfSphereQuadratic_z]
  unfold hopfHeight
  linarith only [hopfUnitNormSq p]

theorem hopfSphereQuadratic_xy (p : S₃) :
    (⟨(hopfSphereQuadratic p).val 0,(hopfSphereQuadratic p).val 1⟩ : ℂ) =
      2 * hopfOffDiagonal p := by
  apply Complex.ext <;>
    simp [hopfSphereQuadratic_x,hopfSphereQuadratic_y,Complex.mul_re,Complex.mul_im]

theorem hopfSphereQuadratic_xNegY (p : S₃) :
    (⟨(hopfSphereQuadratic p).val 0,-(hopfSphereQuadratic p).val 1⟩ : ℂ) =
      2 * conj (hopfOffDiagonal p) := by
  apply Complex.ext <;>
    simp [hopfSphereQuadratic_x,hopfSphereQuadratic_y,Complex.mul_re,Complex.mul_im]

/-- Recover the north affine coordinate of the actual complex line. -/
theorem hopfNorthRatio_quad (p : S₃) (h : hopfCoord0 p ≠ 0) :
    hopfNorthRatio (hopfSphereQuadratic p) = hopfCoord1 p / hopfCoord0 p := by
  let a := hopfCoord0 p
  let b := hopfCoord1 p
  have hn : (Complex.normSq a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mt Complex.normSq_eq_zero.mp h)
  unfold hopfNorthRatio
  rw [hopfSphereQuadratic_xy,hopfSphereQuadratic_one_add_z,Complex.ofReal_mul,Complex.ofReal_ofNat]
  change (2 * (conj a*b)) / (2 * (Complex.normSq a : ℂ)) = b/a
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]
  apply (div_eq_div_iff hn h).mpr
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- Recover the south affine coordinate of the actual complex line. -/
theorem hopfSouthRatio_quad (p : S₃) (h : hopfCoord1 p ≠ 0) :
    hopfSouthRatio (hopfSphereQuadratic p) = hopfCoord0 p / hopfCoord1 p := by
  let a := hopfCoord0 p
  let b := hopfCoord1 p
  have hn : (Complex.normSq b : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mt Complex.normSq_eq_zero.mp h)
  unfold hopfSouthRatio
  rw [hopfSphereQuadratic_xNegY,hopfSphereQuadratic_one_sub_z,Complex.ofReal_mul,Complex.ofReal_ofNat]
  change (2 * conj (conj a*b)) / (2 * (Complex.normSq b : ℂ)) = a/b
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0),map_mul,starRingEnd_self_apply]
  apply (div_eq_div_iff hn h).mpr
  rw [Complex.normSq_eq_conj_mul_self]
  ring

theorem hopfNorthAffine_proj (p : S₃) :
    hopfAffineCoordinates 1 0 (hopfProjectivization 1 p) = fun _ ↦ hopfCoord1 p / hopfCoord0 p := by
  rw [hopfAffineCoordinates_proj]
  funext i
  fin_cases i
  rfl

theorem hopfSouthAffine_proj (p : S₃) :
    hopfAffineCoordinates 1 1 (hopfProjectivization 1 p) = fun _ ↦ hopfCoord0 p / hopfCoord1 p := by
  rw [hopfAffineCoordinates_proj]
  funext i
  fin_cases i
  rfl

theorem hopfNorthAffine_fromSphere (q : CP₁) (hq : q ∈ hopfAffineDomain 1 0) :
    hopfAffineCoordinates 1 0 q = fun _ ↦ hopfNorthRatio (projectiveToHopfSphere q) := by
  obtain ⟨p,rfl⟩ := (hopfProjection_isQuotientMap 1).surjective q
  rw [projectiveToHopfSphere_proj,hopfNorthRatio_quad p ((hopfAffineDomain_proj 1 0 p).1 hq)]
  exact hopfNorthAffine_proj p

theorem hopfSouthAffine_fromSphere (q : CP₁) (hq : q ∈ hopfAffineDomain 1 1) :
    hopfAffineCoordinates 1 1 q = fun _ ↦ hopfSouthRatio (projectiveToHopfSphere q) := by
  obtain ⟨p,rfl⟩ := (hopfProjection_isQuotientMap 1).surjective q
  rw [projectiveToHopfSphere_proj,hopfSouthRatio_quad p ((hopfAffineDomain_proj 1 1 p).1 hq)]
  exact hopfSouthAffine_proj p

theorem hopfNorthDomain_iff_height (q : CP₁) :
    q ∈ hopfAffineDomain 1 0 ↔ 1 + (projectiveToHopfSphere q).val 2 ≠ 0 := by
  obtain ⟨p,rfl⟩ := (hopfProjection_isQuotientMap 1).surjective q
  rw [projectiveToHopfSphere_proj,hopfSphereQuadratic_one_add_z,hopfAffineDomain_proj]
  constructor
  · intro h
    exact mul_ne_zero (by norm_num) (mt Complex.normSq_eq_zero.mp h)
  · intro h hp
    have ht : hopfCoord0 p = 0 := hp
    exact h (by rw [ht,Complex.normSq_zero,mul_zero])

theorem hopfSouthDomain_iff_height (q : CP₁) :
    q ∈ hopfAffineDomain 1 1 ↔ 1 - (projectiveToHopfSphere q).val 2 ≠ 0 := by
  obtain ⟨p,rfl⟩ := (hopfProjection_isQuotientMap 1).surjective q
  rw [projectiveToHopfSphere_proj,hopfSphereQuadratic_one_sub_z,hopfAffineDomain_proj]
  constructor
  · intro h
    exact mul_ne_zero (by norm_num) (mt Complex.normSq_eq_zero.mp h)
  · intro h hp
    have ht : hopfCoord1 p = 0 := hp
    exact h (by rw [ht,Complex.normSq_zero,mul_zero])

theorem projectiveToHopfSphere_injective : Function.Injective projectiveToHopfSphere := by
  intro p q h
  obtain ⟨i,hi⟩ := hopfAffineDomains_cover 1 p
  fin_cases i
  · have hq := (hopfNorthDomain_iff_height q).2 (h ▸ (hopfNorthDomain_iff_height p).1 hi)
    rw [← hopfFromAffine_affineCoordinates 1 0 p hi,← hopfFromAffine_affineCoordinates 1 0 q hq]
    rw [hopfNorthAffine_fromSphere p hi,hopfNorthAffine_fromSphere q hq,h]
  · have hq := (hopfSouthDomain_iff_height q).2 (h ▸ (hopfSouthDomain_iff_height p).1 hi)
    rw [← hopfFromAffine_affineCoordinates 1 1 p hi,← hopfFromAffine_affineCoordinates 1 1 q hq]
    rw [hopfSouthAffine_fromSphere p hi,hopfSouthAffine_fromSphere q hq,h]

end CannasHarness.Smooth.Ch25Hopf
