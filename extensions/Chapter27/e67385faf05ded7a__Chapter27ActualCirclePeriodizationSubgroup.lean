import CannasHarness.Chapter27ActualClosedLiftFloorPigeonhole
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000

noncomputable section
open Set Function Filter Topology

namespace CannasHarness.Smooth.Ch27ClosedLiftLattice
variable {I : Type*}

/-- Actual normalized period-one map to the standard Circle. -/
def periodOneCircle (r : ℝ) : Circle := Circle.exp (2*Real.pi*r)

theorem periodOneCircle_surjective_open :
    Surjective periodOneCircle ∧ IsOpenMap periodOneCircle := by
  let h := Homeomorph.mulLeft₀ (2*Real.pi)
    (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hE : periodOneCircle = Circle.exp ∘ h := rfl
  rw [hE]
  exact ⟨Circle.exp_surjective.comp h.surjective,
    isLocalHomeomorph_circleExp.isOpenMap.comp h.isOpenMap⟩

/-- The actual coordinate product of the same normalized covering. -/
def actualTorusPeriodization (x : I → ℝ) : I → Circle := fun i => periodOneCircle (x i)

theorem actualTorusPeriodization_continuous :
    Continuous (actualTorusPeriodization (I := I)) := by
  apply continuous_pi
  intro i
  exact Circle.exp.continuous.comp (continuous_const.mul (continuous_apply i))

theorem actualTorusPeriodization_open : IsOpenMap (actualTorusPeriodization (I := I)) :=
  IsOpenMap.piMap (fun _ => periodOneCircle_surjective_open.2)
    (Eventually.of_forall fun _ => periodOneCircle_surjective_open.1)

@[simp] theorem actualTorusPeriodization_zero :
    actualTorusPeriodization (0 : I → ℝ) = 1 := by
  funext i
  simp [actualTorusPeriodization,periodOneCircle]

theorem actualTorusPeriodization_add (x y : I → ℝ) :
    actualTorusPeriodization (x+y) = actualTorusPeriodization x * actualTorusPeriodization y := by
  funext i
  simp [actualTorusPeriodization,periodOneCircle,mul_add]

theorem actualTorusPeriodization_neg (x : I → ℝ) :
    actualTorusPeriodization (-x) = (actualTorusPeriodization x)⁻¹ := by
  funext i
  simp [actualTorusPeriodization,periodOneCircle]

@[simp] theorem actualTorusPeriodization_integer (k : I → ℤ) :
    actualTorusPeriodization (realIntegerLatticePoint k)=1 := by
  funext i
  exact Circle.exp_two_pi_mul_int (k i)

/-- Actual inverse image of the ORIGINAL torus subgroup under the
literal period-one map, with its unchanged ambient topology. -/
def actualTorusClosedLift (H : Subgroup (I → Circle)) : AddSubgroup (I → ℝ) where
  carrier := {x | actualTorusPeriodization x∈H}
  zero_mem' := by
    change actualTorusPeriodization (0 : I → ℝ)∈H
    rw [actualTorusPeriodization_zero]
    exact H.one_mem
  add_mem' := by
    intro x y hx hy
    change actualTorusPeriodization (x+y)∈H
    rw [actualTorusPeriodization_add]
    exact H.mul_mem hx hy
  neg_mem' := by
    intro x hx
    change actualTorusPeriodization (-x)∈H
    rw [actualTorusPeriodization_neg]
    exact H.inv_mem hx

theorem actual_torus_lift_closed (H : Subgroup (I → Circle)) (hH : IsClosed (H : Set (I → Circle))) :
    IsClosed (actualTorusClosedLift H : Set (I → ℝ)) :=
  hH.preimage actualTorusPeriodization_continuous

/-- Native topological transfer: the lift of a nondiscrete actual torus
subgroup is nondiscrete. If 0 were isolated in the lift, the actual
OPEN covering would make 1 isolated in the original subgroup. -/
theorem actual_torus_nondiscrete_implies_lift_nondiscrete (H : Subgroup (I → Circle))
    (hND : ¬DiscreteTopology H) : ¬DiscreteTopology (actualTorusClosedLift H) := by
  intro hd
  apply hND
  have hs : IsOpen ({0} : Set (actualTorusClosedLift H)) :=
    (discreteTopology_iff_isOpen_singleton_zero).mp hd
  obtain ⟨U,hU,h⟩ := isOpen_induced_iff.mp hs
  have h0 : (0 : I → ℝ)∈U := by
    have hz : (0 : actualTorusClosedLift H)∈({0} : Set (actualTorusClosedLift H)) :=
      mem_singleton _
    rw [← h] at hz
    exact hz
  rw [discreteTopology_iff_isOpen_singleton_one,isOpen_induced_iff]
  refine ⟨actualTorusPeriodization '' U,actualTorusPeriodization_open U hU,?_⟩
  ext z
  change (z : I → Circle) ∈ actualTorusPeriodization '' U ↔ z = 1
  constructor
  · rintro ⟨u,hu,he⟩
    have huL : u∈actualTorusClosedLift H := by
      change actualTorusPeriodization u∈H
      rw [he]
      exact z.property
    have hsub : (⟨u,huL⟩ : actualTorusClosedLift H)∈({0} : Set (actualTorusClosedLift H)) := by
      rw [← h]
      exact hu
    have hu0 : u=0 := congrArg Subtype.val (mem_singleton_iff.mp hsub)
    exact Subtype.ext (by rw [← he,hu0,actualTorusPeriodization_zero]; rfl)
  · intro hz
    subst z
    exact ⟨0,h0,actualTorusPeriodization_zero⟩

/-- Original closed nondiscrete subgroup of a finite standard torus
contains the WHOLE actual nonzero integer-parametrized circle. This
asserts containment, not injectivity of the parameterization or an
atlas for the subgroup. -/
theorem actual_closed_nondiscrete_torus_subgroup_contains_integer_circle [Fintype I]
    (H : Subgroup (I → Circle)) (hH : IsClosed (H : Set (I → Circle)))
    (hND : ¬DiscreteTopology H) :
    ∃ k : I → ℤ, k≠0 ∧ ∀ z : Circle, (fun i => z^(k i))∈H := by
  let A := actualTorusClosedLift H
  have hA : IsClosed (A : Set (I → ℝ)) := actual_torus_lift_closed H hH
  have hZ (k : I → ℤ) : realIntegerLatticePoint k∈A := by
    change actualTorusPeriodization (realIntegerLatticePoint k)∈H
    rw [actualTorusPeriodization_integer]
    exact H.one_mem
  obtain ⟨k,hk,hLine⟩ := actual_closed_nondiscrete_full_lattice_has_integer_line A hA hZ
    (actual_torus_nondiscrete_implies_lift_nondiscrete H hND)
  refine ⟨k,hk,?_⟩
  intro z
  obtain ⟨r,hr⟩ := Circle.exp_surjective z
  have hp : 2*Real.pi≠0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  let t := r/(2*Real.pi)
  have ht : actualTorusPeriodization (t • realIntegerLatticePoint k)∈H := hLine t
  have he : actualTorusPeriodization (t • realIntegerLatticePoint k) = fun i => z^(k i) := by
    funext i
    change Circle.exp (2*Real.pi*(t*(k i : ℝ))) = z^(k i)
    rw [← hr,← Circle.exp_intCast_mul]
    congr 1
    dsimp only [t]
    field_simp [hp,Real.pi_ne_zero]
  exact he ▸ ht

#print axioms periodOneCircle_surjective_open
#print axioms actualTorusPeriodization_open
#print axioms actual_torus_nondiscrete_implies_lift_nondiscrete
#print axioms actual_closed_nondiscrete_torus_subgroup_contains_integer_circle
end CannasHarness.Smooth.Ch27ClosedLiftLattice
