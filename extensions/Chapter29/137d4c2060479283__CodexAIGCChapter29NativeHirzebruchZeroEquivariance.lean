import CannasHarness.CodexAIGCChapter29NativeHirzebruchZeroDiffeomorph
import CannasHarness.CodexAIGCChapter29NativeHirzebruchTransition

/-! The true n=0 product diffeomorphism intertwines the already
verified residual torus with the two standard projective circle
rotations. The two printed moment coordinates become the standard
normalized first-coordinate functions on the original factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth
local notation "S₃" => ReebUnitSphere 1
local notation "CP₁" => HopfProjective 1
local notation "πₕ" => hopfProjectivization 1

theorem hirzRadius_zero (p : HirzUnitPair) : hirzRadius 0 p = 1 := by
  simp [hirzRadius,hirzWidth]

theorem hirzZeroSphereInverse_val (z : HirzSpheres) :
    ((hirzLevelSpheresHomeomorph 0).symm z).val =
      (complexCoordinates 1 z.1.val,complexCoordinates 1 z.2.val) := by
  change (complexCoordinates 1 z.1.val,
    hirzRadial (hirzRadius 0 ⟨complexCoordinates 1 z.1.val,hopfUnitNormSq z.1⟩)
      (complexCoordinates 1 z.2.val)) = _
  rw [hirzRadius_zero,hirzRadial_one]

theorem hirzTwist_degreeOne (g : Circle) (s : S₃) :
    hirzTwist 1 g s = hirzDiagonalSphere g 1 s := by
  unfold hirzTwist
  rw [pow_one]

theorem hirzZeroResidualOnSpheres (g : HirzTorus) (z : HirzLevel 0) :
    (hirzLevelSpheresHomeomorph 0) (hirzResidualLevel 0 g z) =
      (hirzTwist 1 g.2 ((hirzLevelSpheresHomeomorph 0) z).1,
        hirzTwist 1 g.1 ((hirzLevelSpheresHomeomorph 0) z).2) := by
  let e := hirzLevelSpheresHomeomorph 0
  let p := e z
  apply e.symm.injective
  rw [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  have h : z.val = (complexCoordinates 1 p.1.val,complexCoordinates 1 p.2.val) :=
    (congrArg Subtype.val (e.symm_apply_apply z)).symm.trans (hirzZeroSphereInverse_val p)
  change hirzResidualScale g z.val = (e.symm
    (hirzTwist 1 g.2 p.1,hirzTwist 1 g.1 p.2)).val
  change hirzResidualScale g z.val = ((hirzLevelSpheresHomeomorph 0).symm _).val
  rw [h,hirzZeroSphereInverse_val,hirzTwist_degreeOne,hirzTwist_degreeOne]
  apply Prod.ext
  · funext i
    fin_cases i
    · exact (hirzDiagonalSphere_0 g.2 1 p.1).symm
    · exact ((hirzDiagonalSphere_1 g.2 1 p.1).trans (one_mul _)).symm
  · funext i
    fin_cases i
    · exact (hirzDiagonalSphere_0 g.1 1 p.2).symm
    · exact ((hirzDiagonalSphere_1 g.1 1 p.2).trans (one_mul _)).symm

/-- The two ordinary projective rotations, one on each factor. -/
def hirzZeroProductAction (g : HirzTorus) (x : CP₁ × CP₁) : CP₁ × CP₁ :=
  (hirzProjectiveTwist 1 g.1 x.1,hirzProjectiveTwist 1 g.2 x.2)

theorem hirzZeroProductDiffeomorph_equivariant (g : HirzTorus) (q : HirzQuotient 0) :
    hirzZeroProductDiffeomorph (hirzResidualAction 0 g q) =
      hirzZeroProductAction g (hirzZeroProductDiffeomorph q) := by
  change hirzZeroProductHomeomorph (hirzResidualAction 0 g q) =
    hirzZeroProductAction g (hirzZeroProductHomeomorph q)
  induction q using Quotient.inductionOn with
  | _ z =>
    change hirzZeroProductHomeomorph (hirzClass 0 (hirzResidualLevel 0 g z)) =
      hirzZeroProductAction g (hirzZeroProductHomeomorph (hirzClass 0 z))
    rw [hirzZeroProductHomeomorph_class,hirzZeroProductHomeomorph_class]
    unfold hirzZeroRawProduct hirzZeroProductAction
    rw [hirzZeroResidualOnSpheres]
    apply Prod.ext
    · exact (hirzProjectiveTwist_proj 1 g.1 _).symm
    · exact (hirzProjectiveTwist_proj 1 g.2 _).symm

/-- The actual squared norm of the first coordinate on the unit
Hopf fiber, independent of the chosen unit representative. -/
def hirzZeroFactorNormSq (p : CP₁) : ℝ :=
  Complex.normSq (hopfCoord0 (normalizeHopfRaw 1 ⟨p.rep,p.rep_nonzero⟩))

theorem hirzZeroFactorNormSq_proj (s : S₃) :
    hirzZeroFactorNormSq (πₕ s) = Complex.normSq (hopfCoord0 s) := by
  let p := πₕ s
  let v := normalizeHopfRaw 1 ⟨p.rep,p.rep_nonzero⟩
  have hv : πₕ v = πₕ s := sphereFromProj_projects p
  obtain ⟨a,ha⟩ := (hopfProjection_eq_iff_circleOrbit 1 s v).1 hv.symm
  change Complex.normSq (hopfCoord0 v) = _
  rw [← ha,hirzCoord_scale_0,Complex.normSq_mul,Circle.normSq_coe,one_mul]

theorem hirzZeroProductDiffeomorph_moment (q : HirzQuotient 0) :
    hirzQuotientMoment 0 q =
      (hirzZeroFactorNormSq (hirzZeroProductDiffeomorph q).1,
        hirzZeroFactorNormSq (hirzZeroProductDiffeomorph q).2) := by
  change hirzQuotientMoment 0 q =
    (hirzZeroFactorNormSq (hirzZeroProductHomeomorph q).1,
      hirzZeroFactorNormSq (hirzZeroProductHomeomorph q).2)
  induction q using Quotient.inductionOn with
  | _ z =>
    let e := hirzLevelSpheresHomeomorph 0
    let p := e z
    change hirzMomentCoords 0 z =
      (hirzZeroFactorNormSq (hirzZeroProductHomeomorph (hirzClass 0 z)).1,
        hirzZeroFactorNormSq (hirzZeroProductHomeomorph (hirzClass 0 z)).2)
    rw [hirzZeroProductHomeomorph_class]
    change (Complex.normSq (z.val.2 0),Complex.normSq (z.val.1 0)) =
      (hirzZeroFactorNormSq (πₕ p.2),hirzZeroFactorNormSq (πₕ p.1))
    rw [hirzZeroFactorNormSq_proj,hirzZeroFactorNormSq_proj]
    have h : z.val = (complexCoordinates 1 p.1.val,complexCoordinates 1 p.2.val) :=
      (congrArg Subtype.val (e.symm_apply_apply z)).symm.trans (hirzZeroSphereInverse_val p)
    rw [h]

end CannasHarness.Delzant.Ch29Hirzebruch
