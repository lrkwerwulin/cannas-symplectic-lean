import CannasHarness.Chapter05AnnulusGraphTopology

/-! A genuine opposite-twist crossing ingredient for the original general
closed-annulus theorem. A lift is an actual continuous map of the real strip
with its exact projection identity, not a supplied fixed-point conclusion.
The resulting equality is only in the angular coordinate, not the radius. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology
namespace CannasHarness.Ch05OppositeTwistLiftCrossing
open Ch05AnnulusGraphTopology

abbrev Radius := Icc (-1 : ℝ) 1
abbrev ClosedStrip := ℝ × Radius

def annulusCover (p : ClosedStrip) : ClosedAnnulus := (p.1, p.2)

def bottomRadius : Radius := ⟨-1, by norm_num, by norm_num⟩
def topRadius : Radius := ⟨1, by norm_num, by norm_num⟩

/-- All equalities involve the very same actual annulus map and real lift. -/
structure ActualLift (e : ClosedAnnulus → ClosedAnnulus) where
  toFun : ClosedStrip → ClosedStrip
  continuous_toFun : Continuous toFun
  projects : ∀ p, annulusCover (toFun p) = e (annulusCover p)
  deck : ∀ p, toFun (p.1 + 1, p.2) = ((toFun p).1 + 1, (toFun p).2)

/-- Opposite strict boundary twists force zero real angular displacement
somewhere strictly inside every vertical strip segment. -/
theorem exists_zero_angular_displacement {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e)
    (hlower : ∀ x, (F.toFun (x, bottomRadius)).1 < x)
    (hupper : ∀ x, x < (F.toFun (x, topRadius)).1) (x : ℝ) :
    ∃ r : Radius, (r : ℝ) ∈ Ioo (-1) 1 ∧ (F.toFun (x, r)).1 = x := by
  letI : PreconnectedSpace Radius :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let g : Radius → ℝ := fun r => (F.toFun (x, r)).1
  have hg : Continuous g :=
    continuous_fst.comp (F.continuous_toFun.comp (continuous_const.prodMk continuous_id))
  have hmid : x ∈ Icc (g bottomRadius) (g topRadius) :=
    ⟨(hlower x).le, (hupper x).le⟩
  obtain ⟨r, _, hr⟩ := isPreconnected_univ.intermediate_value
    (mem_univ bottomRadius) (mem_univ topRadius) hg.continuousOn hmid
  have hbot : (r : ℝ) ≠ -1 := by
    intro h
    have heq : r = bottomRadius := Subtype.ext h
    rw [heq] at hr
    exact (ne_of_lt (hlower x)) hr
  have htop : (r : ℝ) ≠ 1 := by
    intro h
    have heq : r = topRadius := Subtype.ext h
    rw [heq] at hr
    exact (ne_of_gt (hupper x)) hr
  exact ⟨r, ⟨lt_of_le_of_ne r.property.1 (Ne.symm hbot),
    lt_of_le_of_ne r.property.2 htop⟩, hr⟩

/-- Literal angular equality for the original annulus map. No fixed radius or
fixed-point count is inferred from it. -/
theorem original_annulus_angular_crossing {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e)
    (hlower : ∀ x, (F.toFun (x, bottomRadius)).1 < x)
    (hupper : ∀ x, x < (F.toFun (x, topRadius)).1) (x : ℝ) :
    ∃ r : Radius, (r : ℝ) ∈ Ioo (-1) 1 ∧
      (e ((x : AddCircle (1 : ℝ)), r)).1 = (x : AddCircle (1 : ℝ)) := by
  obtain ⟨r, hr, hreal⟩ := exists_zero_angular_displacement F hlower hupper x
  refine ⟨r, hr, ?_⟩
  have hproj := congrArg Prod.fst (F.projects (x, r))
  dsimp [annulusCover] at hproj
  rw [← hproj, hreal]

#print axioms exists_zero_angular_displacement
#print axioms original_annulus_angular_crossing
end CannasHarness.Ch05OppositeTwistLiftCrossing
