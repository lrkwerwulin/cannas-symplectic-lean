import CannasHarness.Chapter27ActualClosureTorusNativeGenerator

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open Set Function
open scoped Manifold ContDiff BigOperators
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27ActualClosureTorus
open CannasHarness.Smooth.Ch27NativeMomentRegularity
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
namespace IndependentActualClosureTorusGate

theorem actual_integer_spanning_without_lattice_basis_witness {I : Type*} [Fintype I]
    (A : AddSubgroup (I → ℝ)) (hA : IsClosed (A : Set (I → ℝ)))
    (hZ : ∀ k : I → ℤ, realIntegerLatticePoint k∈A) :
    Submodule.span ℝ (realIntegerLatticePoint '' {k : I → ℤ |
      realIntegerLatticePoint k∈fullRealLineSpace A}) = fullRealLineSpace A :=
  actual_closed_lift_full_line_space_spanned_by_integer_vectors A hA hZ

theorem actual_finite_real_basis_from_literal_integer_vectors {I : Type*} [Fintype I]
    (A : AddSubgroup (I → ℝ)) (hA : IsClosed (A : Set (I → ℝ)))
    (hZ : ∀ k : I → ℤ, realIntegerLatticePoint k∈A) :
    ∃ (n : ℕ) (k : Fin n → I → ℤ), n=Module.finrank ℝ (fullRealLineSpace A) ∧
      (∀ j, realIntegerLatticePoint (k j)∈fullRealLineSpace A) ∧
      LinearIndependent ℝ (fun j => realIntegerLatticePoint (k j)) ∧
      Submodule.span ℝ (range (fun j => realIntegerLatticePoint (k j)))=fullRealLineSpace A :=
  actual_closed_lift_has_integer_basis_family A hA hZ

theorem exact_coordinate_periodization_of_actual_integer_sum {I J : Type*} [Fintype I] [Fintype J]
    (k : J → I → ℤ) (t : J → ℝ) :
    integerTorusHom (fun i j => k j i) (actualTorusPeriodization t) =
      actualTorusPeriodization (∑ j, t j • realIntegerLatticePoint (k j)) :=
  actual_integer_torus_commutes_real_periodization k t

theorem actual_closure_of_every_real_orbit_is_an_actual_integer_torus_image {I : Type*} [Fintype I]
    (w : I → ℝ) :
    ∃ (n : ℕ) (k : Fin n → I → ℤ),
      n=Module.finrank ℝ (originalClosedTorusLineSpace (originalRealOneParameterClosure w)) ∧
      LinearIndependent ℝ (fun j => realIntegerLatticePoint (k j)) ∧
      Submodule.span ℝ (range (fun j => realIntegerLatticePoint (k j))) =
        originalClosedTorusLineSpace (originalRealOneParameterClosure w) ∧
      w∈Submodule.span ℝ (range (fun j => realIntegerLatticePoint (k j))) ∧
      range (integerTorusHom (fun i j => k j i)) =
        closure (range (fun t : ℝ => actualTorusPeriodization (t • w))) :=
  actual_original_real_line_closure_has_native_torus_image w

theorem exact_native_commutation_for_actual_matrix_differential {I J : Type*} [Fintype I] [Fintype J]
    (k : J → I → ℤ) :
    (integerMatrixCLM (fun i j => k j i)).comp (actualNativePeriodizationJet (I := J)) =
      (actualNativePeriodizationJet (I := I)).comp (actualRealIntegerColumnSum k) :=
  actual_native_integer_and_periodization_jets_commute k

theorem actual_real_native_direction_parameter_lift_preserves_every_original_height
    {I : Type*} [Fintype I] (X : CircleProductModel I) :
    ∃ (w : I → ℝ) (n : ℕ) (k : Fin n → I → ℤ) (Y : CircleProductModel (Fin n)),
      actualNativePeriodizationJet w=X ∧
      LinearIndependent ℝ (fun j => realIntegerLatticePoint (k j)) ∧
      range (integerTorusHom (fun i j => k j i)) =
        closure (range (fun t : ℝ => actualTorusPeriodization (t • w))) ∧
      integerMatrixCLM (fun i j => k j i) Y=X ∧
      ∀ ℓ : CircleProductModel I →L[ℝ] ℝ,
        integerTransposeCovector (fun i j => k j i) ℓ Y=ℓ X :=
  actual_original_native_direction_closure_and_generator_lift X

#print axioms actual_integer_spanning_without_lattice_basis_witness
#print axioms actual_finite_real_basis_from_literal_integer_vectors
#print axioms exact_coordinate_periodization_of_actual_integer_sum
#print axioms actual_closure_of_every_real_orbit_is_an_actual_integer_torus_image
#print axioms exact_native_commutation_for_actual_matrix_differential
#print axioms actual_real_native_direction_parameter_lift_preserves_every_original_height
end IndependentActualClosureTorusGate
