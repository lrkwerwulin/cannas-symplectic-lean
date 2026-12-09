import CannasHarness.CodexAIGCChapter29NativeHirzebruchResidualMomentMap
import CannasHarness.CodexAIGCChapter29NativeHirzebruchNormalizedQuotient
import Mathlib.Topology.ContinuousMap.Basic

/-! Homework 22.3(a), n=0. The actual quotient is a product of the
two original projective lines. The homeomorphism comes from the
actual open quotient map with exactly the actual weighted orbits
as fibers. The first component is the base, the second the fiber. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

open Set Topology
open scoped Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology
local notation "S₃" => ReebUnitSphere 1
local notation "CP₁" => HopfProjective 1
local notation "πₕ" => hopfProjectivization 1

theorem hirzDiagonalSphere_common (a : Circle) (s : S₃) :
    hirzDiagonalSphere a a s = hopfCircleScale 1 a s := by
  apply hirzDiagonalSphere_eq_of_coords
  · exact (hirzDiagonalSphere_0 a a s).trans (hirzCoord_scale_0 a s).symm
  · exact (hirzDiagonalSphere_1 a a s).trans (hirzCoord_scale_1 a s).symm

theorem hirzNormalizedScale_zero (g : HirzTorus) (z : HirzSpheres) :
    hirzNormalizedScale 0 g z = (hopfCircleScale 1 g.1 z.1,hopfCircleScale 1 g.2 z.2) := by
  unfold hirzNormalizedScale
  rw [pow_zero,mul_one,hirzDiagonalSphere_common]

def hirzZeroRawProduct (z : HirzLevel 0) : CP₁ × CP₁ :=
  (πₕ ((hirzLevelSpheresHomeomorph 0) z).2,πₕ ((hirzLevelSpheresHomeomorph 0) z).1)

theorem hirzZeroRawProduct_isQuotientMap : IsQuotientMap hirzZeroRawProduct := by
  let e : HirzLevel 0 ≃ₜ S₃ × S₃ := (hirzLevelSpheresHomeomorph 0).trans (Homeomorph.prodComm _ _)
  have h := (hirzHopfProjection_isOpenQuotient.prodMap hirzHopfProjection_isOpenQuotient).isQuotientMap
  exact h.comp e.isQuotientMap

/-- Equality of both genuine projective lines is precisely the
original two-circle orbit relation at n=0. -/
theorem hirzZeroProduct_fiber_iff (z w : HirzLevel 0) :
    hirzOrbitRel 0 z w ↔ hirzZeroRawProduct z = hirzZeroRawProduct w := by
  let e := hirzLevelSpheresHomeomorph 0
  rw [hirzLevelSpheres_orbit_iff,hirzNormalizedOrbitRel_iff]
  constructor
  · rintro ⟨g,hg⟩
    change hirzNormalizedScale 0 g (e w) = e z at hg
    rw [hirzNormalizedScale_zero] at hg
    have h₁ : (e z).1 = hopfCircleScale 1 g.1 (e w).1 := (congrArg Prod.fst hg).symm
    have h₂ : (e z).2 = hopfCircleScale 1 g.2 (e w).2 := (congrArg Prod.snd hg).symm
    change (πₕ (e z).2,πₕ (e z).1) = (πₕ (e w).2,πₕ (e w).1)
    rw [h₁,h₂,hopfCircleScale_projects,hopfCircleScale_projects]
  · intro he
    have h₁ : πₕ (e w).1 = πₕ (e z).1 := (congrArg Prod.snd he).symm
    have h₂ : πₕ (e w).2 = πₕ (e z).2 := (congrArg Prod.fst he).symm
    obtain ⟨a,ha⟩ := (hopfProjection_eq_iff_circleOrbit 1 _ _).1 h₁
    obtain ⟨b,hb⟩ := (hopfProjection_eq_iff_circleOrbit 1 _ _).1 h₂
    refine ⟨(a,b),?_⟩
    rw [hirzNormalizedScale_zero]
    exact Prod.ext ha hb

/-- The underlying homeomorphism of the exact n=0 example. -/
def hirzZeroProductHomeomorph : HirzQuotient 0 ≃ₜ CP₁ × CP₁ := by
  let f : C(HirzLevel 0,CP₁ × CP₁) := ⟨hirzZeroRawProduct,hirzZeroRawProduct_isQuotientMap.continuous⟩
  have hf : IsQuotientMap f := hirzZeroRawProduct_isQuotientMap
  exact (Homeomorph.Quotient.congrRight (r' := Setoid.ker (⇑f))
    hirzZeroProduct_fiber_iff).trans (hf.homeomorph (f := f))

theorem hirzZeroProductHomeomorph_class (z : HirzLevel 0) :
    hirzZeroProductHomeomorph (hirzClass 0 z) = hirzZeroRawProduct z := rfl

theorem hirzZeroProductHomeomorph_pivot (i j : Fin 2) (u : HirzPivotParams) :
    hirzZeroProductHomeomorph (hirzPivotClass 0 i j u) =
      (hopfFromAffine 1 i u.1,hopfFromAffine 1 j u.2) := by
  change hirzZeroProductHomeomorph (hirzClass 0 (hirzPivotLevel 0 i j u)) = _
  rw [hirzZeroProductHomeomorph_class]
  unfold hirzZeroRawProduct hirzPivotLevel
  rw [Homeomorph.apply_symm_apply,hopfAffineSection_projects,hopfAffineSection_projects]

end CannasHarness.Delzant.Ch29Hirzebruch
