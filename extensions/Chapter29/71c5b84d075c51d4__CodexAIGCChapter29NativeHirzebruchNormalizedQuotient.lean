import CannasHarness.CodexAIGCChapter29NativeHirzebruchAction
import Mathlib.Topology.Homeomorph.Quotient

/-! The weighted orbit relation on the two spheres is the actual
one transported from the level. In particular its quotient topology
is identified by a homeomorphism, not just a bijection. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace CannasHarness.Delzant.Ch29Hirzebruch

@[reducible] def hirzNormalizedAction (n : ℕ) : MulAction HirzTorus HirzSpheres where
  smul := hirzNormalizedScale n
  one_smul p := by
    let e := hirzLevelSpheresHomeomorph n
    have h := hirzNormalizedScale_action n (1 : HirzTorus) (e.symm p)
    have h₀ : (⟨hirzScale n 1 (e.symm p).val,
        (hirzConstraint_scale n 1 (e.symm p).val).trans (e.symm p).property⟩ : HirzLevel n) =
        e.symm p := Subtype.ext (hirzScale_one n _)
    rw [h₀,Homeomorph.apply_symm_apply] at h
    exact h.symm
  mul_smul g h p := by
    let e := hirzLevelSpheresHomeomorph n
    apply e.symm.injective
    apply Subtype.ext
    change (e.symm (hirzNormalizedScale n (g*h) p)).val =
      (e.symm (hirzNormalizedScale n g (hirzNormalizedScale n h p))).val
    rw [hirzLevelSpheres_equivariant,hirzLevelSpheres_equivariant,
      hirzLevelSpheres_equivariant,hirzScale_mul]

def hirzNormalizedOrbitRel (n : ℕ) : Setoid HirzSpheres :=
  letI := hirzNormalizedAction n
  MulAction.orbitRel HirzTorus HirzSpheres

theorem hirzNormalizedOrbitRel_iff (n : ℕ) (x y : HirzSpheres) :
    hirzNormalizedOrbitRel n x y ↔ ∃ g : HirzTorus, hirzNormalizedScale n g y = x := by
  letI := hirzNormalizedAction n
  change MulAction.orbitRel HirzTorus HirzSpheres x y ↔ _
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  rfl

theorem hirzLevelSpheres_orbit_iff (n : ℕ) (x y : HirzLevel n) :
    hirzOrbitRel n x y ↔
      hirzNormalizedOrbitRel n (hirzLevelSpheresHomeomorph n x) (hirzLevelSpheresHomeomorph n y) := by
  let e := hirzLevelSpheresHomeomorph n
  rw [hirzOrbitRel_iff,hirzNormalizedOrbitRel_iff]
  constructor
  · rintro ⟨g,h⟩
    refine ⟨g,?_⟩
    have h₀ : (⟨hirzScale n g y.val,
        (hirzConstraint_scale n g y.val).trans y.property⟩ : HirzLevel n) = x := Subtype.ext h
    have h₁ := hirzNormalizedScale_action n g y
    rw [h₀] at h₁
    exact h₁.symm
  · rintro ⟨g,h⟩
    refine ⟨g,?_⟩
    have h₀ := hirzLevelSpheres_equivariant n g (e y)
    change (e.symm (hirzNormalizedScale n g (e y))).val =
      hirzScale n g (e.symm (e y)).val at h₀
    change hirzNormalizedScale n g (e y) = e x at h
    rw [h,e.symm_apply_apply,e.symm_apply_apply] at h₀
    exact h₀.symm

/-- Homeomorphism between the original actual reduction carrier
and the literal normalized weighted orbit quotient. -/
def hirzNormalizedQuotientHomeomorph (n : ℕ) :
    HirzQuotient n ≃ₜ Quotient (hirzNormalizedOrbitRel n) :=
  Homeomorph.Quotient.congr (hirzLevelSpheresHomeomorph n) (hirzLevelSpheres_orbit_iff n)

end CannasHarness.Delzant.Ch29Hirzebruch
