import CannasHarness.Chapter27ActualCirclePeriodizationSubgroup

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Function
open CannasHarness.Smooth.Ch27ClosedLiftLattice
namespace IndependentClosedLiftLatticeGate

theorem exact_closed_nondiscrete_contains_full_real_line {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : AddSubgroup V) (hA : IsClosed (A : Set V)) (hND : ¬ DiscreteTopology A) :
    ∃ v : V, v≠0 ∧ ∀ t : ℝ, t • v∈A :=
  closed_nondiscrete_subgroup_has_actual_real_line A hA hND

theorem exact_actual_quotient_saturation_closed_discrete {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : AddSubgroup V) (hA : IsClosed (A : Set V)) :
    let W := fullRealLineSpace A
    let B := quotientFullLineImage A
    W.mkQ ⁻¹' (B : Set (V ⧸ W)) = (A : Set V) ∧
      IsClosed (B : Set (V ⧸ W)) ∧ DiscreteTopology B :=
  ⟨actual_full_line_quotient_image_preimage A,actual_full_line_quotient_closed_discrete A hA⟩

theorem actual_full_lattice_and_nondiscrete_give_literal_integer_line {I : Type*} [Fintype I]
    (A : AddSubgroup (I → ℝ)) (hA : IsClosed (A : Set (I → ℝ)))
    (hZ : ∀ k : I → ℤ, realIntegerLatticePoint k∈A) (hND : ¬DiscreteTopology A) :
    ∃ k : I → ℤ, k≠0 ∧ ∀ t : ℝ, t • realIntegerLatticePoint k∈A :=
  actual_closed_nondiscrete_full_lattice_has_integer_line A hA hZ hND

theorem literal_period_one_cover_is_open_and_sends_integer_vectors_to_one {I : Type*} :
    IsOpenMap (actualTorusPeriodization (I := I)) ∧
      ∀ k : I → ℤ, actualTorusPeriodization (realIntegerLatticePoint k)=1 :=
  ⟨actualTorusPeriodization_open,actualTorusPeriodization_integer⟩

theorem actual_original_nondiscrete_subgroup_has_nondiscrete_lift {I : Type*}
    (H : Subgroup (I → Circle)) (hND : ¬DiscreteTopology H) :
    ¬ DiscreteTopology (actualTorusClosedLift H) :=
  actual_torus_nondiscrete_implies_lift_nondiscrete H hND

theorem closed_original_torus_subgroup_contains_a_whole_integer_circle {I : Type*} [Fintype I]
    (H : Subgroup (I → Circle)) (hH : IsClosed (H : Set (I → Circle))) (hND : ¬ DiscreteTopology H) :
    ∃ k : I → ℤ, k≠0 ∧ ∀ z : Circle, (fun i => z^(k i))∈H :=
  actual_closed_nondiscrete_torus_subgroup_contains_integer_circle H hH hND

#print axioms exact_closed_nondiscrete_contains_full_real_line
#print axioms exact_actual_quotient_saturation_closed_discrete
#print axioms actual_full_lattice_and_nondiscrete_give_literal_integer_line
#print axioms literal_period_one_cover_is_open_and_sends_integer_vectors_to_one
#print axioms actual_original_nondiscrete_subgroup_has_nondiscrete_lift
#print axioms closed_original_torus_subgroup_contains_a_whole_integer_circle
end IndependentClosedLiftLatticeGate
