import CannasHarness.Chapter23ActualCircleOrbitPeriod
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Homeomorph.Lemmas

/-! Cannas §23.2, PDF p.151 b010: for a continuous circle action with finite
point stabilizer, the actual orbit with its subspace topology is the
circle of the exact shortened period. No smooth orbit inclusion is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function

namespace CannasHarness.Smooth.Chapter23CircleOrbitPeriod

variable {X : Type*} (P : ℝ) [AddAction (AddCircle P) X]

/-- The literal orbit as a subtype of the original space. -/
abbrev actualPointOrbit (x : X) := AddAction.orbit (AddCircle P) x

/-- The period read from the actual point stabilizer, not a chosen time. -/
abbrev shortenedOrbitPeriod (x : X) : ℝ := P / (Nat.card (pointStabilizer P x) : ℝ)

/-- The original real-time orbit parameter with codomain restricted to its orbit. -/
def actualRealOrbitParam (x : X) (t : ℝ) : actualPointOrbit P x :=
  ⟨(t : AddCircle P) +ᵥ x, ⟨(t : AddCircle P), rfl⟩⟩

private theorem actualRealOrbitParam_congr (hP : 0 < P) (x : X)
    [Finite (pointStabilizer P x)] (s t : ℝ)
    (h : (s : AddCircle (shortenedOrbitPeriod P x)) = t) :
    actualRealOrbitParam P x s = actualRealOrbitParam P x t := by
  apply Subtype.ext
  exact (actual_circle_same_orbit_parameter_iff P hP x s t).mpr
    (AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp h))

/-- Descend the literal real-time orbit parameter through the proved return
lattice. This does not assume an equivalence with the orbit. -/
def actualShortOrbitParam (hP : 0 < P) (x : X) [Finite (pointStabilizer P x)] :
    AddCircle (shortenedOrbitPeriod P x) → actualPointOrbit P x :=
  Quotient.lift (actualRealOrbitParam P x)
    (fun s t h => actualRealOrbitParam_congr P hP x s t (Quotient.sound h))

@[simp]
theorem actualShortOrbitParam_apply_mk (hP : 0 < P) (x : X)
    [Finite (pointStabilizer P x)] (t : ℝ) :
    (actualShortOrbitParam P hP x (t : AddCircle (shortenedOrbitPeriod P x)) : X) =
      (t : AddCircle P) +ᵥ x :=
  rfl

/-- Quotient descent is bijective onto the actual orbit, from the exact
fibers in the source and the original orbit definition in the target. -/
theorem actualShortOrbitParam_bijective (hP : 0 < P) (x : X)
    [Finite (pointStabilizer P x)] : Bijective (actualShortOrbitParam P hP x) := by
  constructor
  · intro a b hab
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective b
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact AddSubgroup.mem_zmultiples_iff.mpr
      ((actual_circle_same_orbit_parameter_iff P hP x s t).mp
        (congrArg Subtype.val hab))
  · rintro ⟨y, hy⟩
    obtain ⟨a, ha⟩ := hy
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine ⟨(t : AddCircle (shortenedOrbitPeriod P x)), Subtype.ext ?_⟩
    exact ha

variable [TopologicalSpace X] [ContinuousVAdd (AddCircle P) X]

/-- Continuity for the original orbit subspace topology, using the real
quotient topology on the shortened circle. -/
theorem actualShortOrbitParam_continuous (hP : 0 < P) (x : X)
    [Finite (pointStabilizer P x)] : Continuous (actualShortOrbitParam P hP x) := by
  have h : Continuous (fun t : ℝ => (t : AddCircle P) +ᵥ x) :=
    (continuous_vadd (M := AddCircle P) (X := X)).comp
      ((AddCircle.continuous_mk' P).prodMk continuous_const)
  have hreal : Continuous (actualRealOrbitParam P x) := h.subtype_mk _
  exact hreal.quotient_lift _

variable [T2Space X]

/-- The resulting homeomorphism is onto the literal orbit in the Hausdorff
ambient space, using compactness of the shortened circle. -/
def actualShortOrbitHomeo (hP : 0 < P) (x : X) [Finite (pointStabilizer P x)] :
    AddCircle (shortenedOrbitPeriod P x) ≃ₜ actualPointOrbit P x := by
  have hp : 0 < shortenedOrbitPeriod P x :=
    div_pos hP (Nat.cast_pos.mpr Nat.card_pos)
  letI : Fact (0 < shortenedOrbitPeriod P x) := ⟨hp⟩
  let e := Equiv.ofBijective (actualShortOrbitParam P hP x)
    (actualShortOrbitParam_bijective P hP x)
  have he : Continuous e := actualShortOrbitParam_continuous P hP x
  exact he.homeoOfEquivCompactToT2

@[simp]
theorem actualShortOrbitHomeo_apply_mk (hP : 0 < P) (x : X)
    [Finite (pointStabilizer P x)] (t : ℝ) :
    (actualShortOrbitHomeo P hP x (t : AddCircle (shortenedOrbitPeriod P x)) : X) =
      (t : AddCircle P) +ᵥ x :=
  rfl

#print axioms actualShortOrbitParam_apply_mk
#print axioms actualShortOrbitParam_bijective
#print axioms actualShortOrbitParam_continuous
#print axioms actualShortOrbitHomeo_apply_mk
end CannasHarness.Smooth.Chapter23CircleOrbitPeriod
