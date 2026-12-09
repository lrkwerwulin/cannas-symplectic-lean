import CannasHarness.CodexAIGCChapter29NativeHirzebruchBundleData

/-! Actual local products on the prescribed Hirzebruch level
quotient. The inverse uses the genuine Hopf section, and its
continuity comes from an open quotient, not from a chosen
homogeneous representative. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

open Set Metric Topology
open scoped Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology

local notation "S₃" => ReebUnitSphere 1
local notation "CP₁" => HopfProjective 1
local notation "πₕ" => hopfProjectivization 1

private def fixedHopfScale (g : Circle) : S₃ ≃ₜ S₃ where
  toFun := hopfCircleScale 1 g
  invFun := hopfCircleScale 1 g⁻¹
  left_inv p := by rw [← hopfCircleScale_mul,inv_mul_cancel,hopfCircleScale_one]
  right_inv p := by rw [← hopfCircleScale_mul,mul_inv_cancel,hopfCircleScale_one]
  continuous_toFun := (hopfCircleScale_continuous 1).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (hopfCircleScale_continuous 1).comp (continuous_const.prodMk continuous_id)

theorem hirzHopfProjection_isOpenQuotient : IsOpenQuotientMap πₕ := by
  refine ⟨(hopfProjection_isQuotientMap 1).surjective,hopfProjection_continuous 1,?_⟩
  intro s hs
  apply (hopfProjection_isQuotientMap 1).isCoinducing.isOpen_preimage.mp
  have he : πₕ ⁻¹' (πₕ '' s) = ⋃ g : Circle, (fixedHopfScale g) '' s := by
    ext y
    constructor
    · rintro ⟨x,hx,hxy⟩
      obtain ⟨g,hg⟩ := (hopfProjection_eq_iff_circleOrbit 1 x y).1 hxy
      exact mem_iUnion.mpr ⟨g,x,hx,hg⟩
    · intro h
      obtain ⟨g,x,hx,hxy⟩ := mem_iUnion.mp h
      exact ⟨x,hx,by rw [← hxy]; exact (hopfCircleScale_projects 1 g x).symm⟩
  rw [he]
  exact isOpen_iUnion (fun g ↦ (fixedHopfScale g).isOpenMap _ hs)

def hirzBaseSection (i : Fin 2) (b : hopfAffineDomain 1 i) : S₃ :=
  hopfAffineSection 1 i (hopfAffineCoordinates 1 i b.val)

theorem hirzBaseSection_projects (i : Fin 2) (b : hopfAffineDomain 1 i) :
    πₕ (hirzBaseSection i b) = b.val := by
  unfold hirzBaseSection
  rw [hopfAffineSection_projects,hopfFromAffine_affineCoordinates 1 i b.val b.property]

theorem hirzBaseSection_continuous (i : Fin 2) : Continuous (hirzBaseSection i) :=
  (hopfAffineSection_contMDiff 1 i).continuous.comp (hopfAffineChart 1 i).continuous

def hirzBundleBackRaw (n : ℕ) (i : Fin 2) (z : hopfAffineDomain 1 i × S₃) :
    hirzRawOpen n i :=
  ⟨(hirzLevelSpheresHomeomorph n).symm (z.2,hirzBaseSection i z.1),by
    change hirzBaseLevel n ((hirzLevelSpheresHomeomorph n).symm (z.2,hirzBaseSection i z.1))
      ∈ hopfAffineDomain 1 i
    unfold hirzBaseLevel
    rw [Homeomorph.apply_symm_apply,hirzBaseSection_projects]
    exact z.1.property⟩

theorem hirzBundleBackRaw_continuous (n : ℕ) (i : Fin 2) :
    Continuous (hirzBundleBackRaw n i) :=
  ((hirzLevelSpheresHomeomorph n).symm.continuous.comp
    (continuous_snd.prodMk ((hirzBaseSection_continuous i).comp continuous_fst))).subtype_mk _

private theorem diag_common (a b : Circle) (n : ℕ) (p : S₃) :
    hirzDiagonalSphere (a*b^n) a p = hopfCircleScale 1 a (hirzTwist n b p) := by
  have h₀ := congrFun (hopfCircleScale_coords 1 a (hirzTwist n b p)) (0 : Fin 2)
  have h₁ := congrFun (hopfCircleScale_coords 1 a (hirzTwist n b p)) (1 : Fin 2)
  apply hirzDiagonalSphere_eq_of_coords
  · change hopfCoord0 (hopfCircleScale 1 a (hirzTwist n b p)) =
      (a:ℂ)*hopfCoord0 (hirzTwist n b p) at h₀
    rw [hirzDiagonalSphere_0,h₀,hirzTwist,hirzDiagonalSphere_0,Circle.coe_mul,mul_assoc]
  · change hopfCoord1 (hopfCircleScale 1 a (hirzTwist n b p)) =
      (a:ℂ)*hopfCoord1 (hirzTwist n b p) at h₁
    rw [hirzDiagonalSphere_1,h₁,hirzTwist,hirzDiagonalSphere_1,Circle.coe_one,one_mul]

def hirzBundleBack (n : ℕ) (i : Fin 2) (z : hopfAffineDomain 1 i × CP₁) : hirzBundleOpen n i :=
  hirzOpenClass n i (hirzBundleBackRaw n i (z.1,normalizeHopfRaw 1 ⟨z.2.rep,z.2.rep_nonzero⟩))

theorem sphereFromProj_projects (p : CP₁) :
    πₕ (normalizeHopfRaw 1 ⟨p.rep,p.rep_nonzero⟩) = p :=
  (normalizeHopfRaw_projects 1 _).trans p.mk_rep

theorem hirzBundleBack_proj (n : ℕ) (i : Fin 2)
    (z : hopfAffineDomain 1 i × S₃) :
    hirzBundleBack n i (z.1,πₕ z.2) =
      hirzOpenClass n i (hirzBundleBackRaw n i z) := by
  let p := normalizeHopfRaw 1 ⟨(πₕ z.2).rep,(πₕ z.2).rep_nonzero⟩
  obtain ⟨g,hg⟩ := (hopfProjection_eq_iff_circleOrbit 1 z.2 p).1
    (sphereFromProj_projects (πₕ z.2)).symm
  apply Subtype.ext
  apply Quotient.sound
  apply (hirzOrbitRel_iff n _ _).2
  refine ⟨(g,1),?_⟩
  change hirzScale n (g,1)
      ((hirzLevelSpheresHomeomorph n).symm (z.2,hirzBaseSection i z.1)).val =
    ((hirzLevelSpheresHomeomorph n).symm (p,hirzBaseSection i z.1)).val
  rw [← hirzLevelSpheres_equivariant]
  change ((hirzLevelSpheresHomeomorph n).symm
    (hirzDiagonalSphere (g*1^n) g z.2,hopfCircleScale 1 1 (hirzBaseSection i z.1))).val = _
  have h : hirzDiagonalSphere (g*(1:Circle)^n) g z.2 = p := by
    rw [diag_common,hirzTwist_one,hg]
  rw [h,hopfCircleScale_one]

theorem hirzBundleBack_continuous (n : ℕ) (i : Fin 2) : Continuous (hirzBundleBack n i) := by
  let f : hopfAffineDomain 1 i × S₃ → hopfAffineDomain 1 i × CP₁ := Prod.map id πₕ
  have h : IsOpenQuotientMap f :=
    IsOpenQuotientMap.id.prodMap hirzHopfProjection_isOpenQuotient
  apply h.isQuotientMap.continuous_iff.2
  have he : hirzBundleBack n i ∘ f = hirzOpenClass n i ∘ hirzBundleBackRaw n i :=
    funext (hirzBundleBack_proj n i)
  rw [he]
  exact (hirzOpenClass_isQuotient n i).continuous.comp (hirzBundleBackRaw_continuous n i)

private theorem hirzBundleForward_backRaw (n : ℕ) (i : Fin 2)
    (z : hopfAffineDomain 1 i × S₃) :
    hirzBundleForwardRaw n i (hirzBundleBackRaw n i z) = (z.1,πₕ z.2) := by
  let y := hirzBundleBackRaw n i z
  have hy : (hirzLevelSpheresHomeomorph n) y.val = (z.2,hirzBaseSection i z.1) :=
    (hirzLevelSpheresHomeomorph n).apply_symm_apply _
  have hs : hirzRawBaseSphere n i y =
      hopfSectionOnOpen 1 i (hopfAffineCoordinates 1 i z.1.val) :=
    Subtype.ext (congrArg Prod.snd hy)
  apply Prod.ext
  · apply Subtype.ext
    change hirzBaseLevel n y.val = z.1.val
    unfold hirzBaseLevel
    rw [hy,hirzBaseSection_projects]
  · change hirzFiberRead n i y = _
    unfold hirzFiberRead hirzRawPhase
    rw [hs,hopfPhase_section,inv_one,hirzTwist_one,hy]

private theorem hirzBundleForward_fromBack (n : ℕ) (i : Fin 2) :
    Function.RightInverse (hirzBundleBack n i) (hirzBundleForward n i) := by
  intro z
  let w := normalizeHopfRaw 1 ⟨z.2.rep,z.2.rep_nonzero⟩
  change hirzBundleForward n i (hirzOpenClass n i (hirzBundleBackRaw n i (z.1,w))) = z
  rw [hirzBundleForward_class,hirzBundleForward_backRaw]
  exact Prod.ext rfl (sphereFromProj_projects z.2)

private theorem hirzBundleBack_fromForwardRaw (n : ℕ) (i : Fin 2)
    (x : hirzRawOpen n i) :
    hirzBundleBack n i (hirzBundleForwardRaw n i x) = hirzOpenClass n i x := by
  let z := hirzBundleForwardRaw n i x
  let w := normalizeHopfRaw 1 ⟨z.2.rep,z.2.rep_nonzero⟩
  let p := (hirzLevelSpheresHomeomorph n) x.val
  let c := hirzRawPhase n i x
  have hz : πₕ w = πₕ (hirzTwist n c⁻¹ p.1) := sphereFromProj_projects z.2
  obtain ⟨a,ha⟩ := (hopfProjection_eq_iff_circleOrbit 1 _ _).1 hz.symm
  have hBase : hopfCircleScale 1 c⁻¹ p.2 = hirzBaseSection i z.1 := by
    have h :=
      hopfChartLeftInverse 1 i (hirzRawBaseSphere n i x)
    have he : hopfCircleScale 1 c (hirzBaseSection i z.1) = p.2 :=
      congrArg Subtype.val h
    rw [← he,← hopfCircleScale_mul,inv_mul_cancel,hopfCircleScale_one]
  apply Subtype.ext
  apply Quotient.sound
  apply (hirzOrbitRel_iff n _ _).2
  refine ⟨(a,c⁻¹),?_⟩
  have h := hirzLevelSpheres_equivariant n (a,c⁻¹) p
  rw [Homeomorph.symm_apply_apply] at h
  have he : hirzNormalizedScale n (a,c⁻¹) p = (w,hirzBaseSection i z.1) := by
    apply Prod.ext
    · exact (diag_common a c⁻¹ n p.1).trans ha
    · exact hBase
  change hirzScale n (a,c⁻¹) x.val.val =
    ((hirzLevelSpheresHomeomorph n).symm (w,hirzBaseSection i z.1)).val
  rw [he] at h
  exact h.symm

private theorem hirzBundleBack_fromForward (n : ℕ) (i : Fin 2) :
    Function.LeftInverse (hirzBundleBack n i) (hirzBundleForward n i) := by
  intro q
  obtain ⟨x,rfl⟩ := (hirzOpenClass_isQuotient n i).surjective q
  rw [hirzBundleForward_class,hirzBundleBack_fromForwardRaw]

/-- Actual local CP¹ product over each standard affine opening.
The total space is the actual two-circle level quotient, and not a
type alias for a bundle with stipulated trivializations. -/
def hirzBundleTrivialization (n : ℕ) (i : Fin 2) :
    hirzBundleOpen n i ≃ₜ hopfAffineDomain 1 i × CP₁ where
  toFun := hirzBundleForward n i
  invFun := hirzBundleBack n i
  left_inv := hirzBundleBack_fromForward n i
  right_inv := hirzBundleForward_fromBack n i
  continuous_toFun := hirzBundleForward_continuous n i
  continuous_invFun := hirzBundleBack_continuous n i

theorem hirzBundleTrivialization_projects (n : ℕ) (i : Fin 2) (q : hirzBundleOpen n i) :
    (hirzBundleTrivialization n i q).1.val = hirzBase n q.val := by
  obtain ⟨x,rfl⟩ := (hirzOpenClass_isQuotient n i).surjective q
  change (hirzBundleForward n i (hirzOpenClass n i x)).1.val = _
  rw [hirzBundleForward_class]
  rfl

end CannasHarness.Delzant.Ch29Hirzebruch
