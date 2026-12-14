import CannasHarness.Chapter12HW08ActualSymplecticQuotientHomeomorph
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
namespace CannasHarness.Smooth.Ch12HW08SymplecticTopology.Literal
open Ch12HW08SymplecticTopology
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem raw_original_hw08_actual_left_inverse_pullback (B : ActualSymplecticForms E) (A : SympGL E) (x y : E) :
    (A • B).1 x y=B.1 ((↑A⁻¹:SympEnd E) x) ((↑A⁻¹:SympEnd E) y) :=
  actual_symplectic_action_literal A B x y

theorem raw_original_hw08_actual_symplectic_stabilizer (B : ActualSymplecticForms E) (A : SympGL E) :
    A∈actualSymplecticStabilizer B ↔
      ∀ x y : E, B.1 ((A:SympEnd E) x) ((A:SympEnd E) y)=B.1 x y :=
  actual_symplectic_stabilizer_exact B A

theorem raw_original_hw08_actual_symplectic_local_continuous_section [FiniteDimensional ℝ E]
    (B : ActualSymplecticForms E) :
    IsOpen (actualSymplecticOrbitWindow B) ∧ B∈actualSymplecticOrbitWindow B ∧
      ∃ s : actualSymplecticOrbitWindow B → SympGL E, Continuous s ∧ ∀ C, s C • B=C.1 :=
  ⟨actual_symplectic_orbit_window_is_open B,actual_symplectic_orbit_window_contains_base B,
    actualSymplecticOrbitLocalSection B,actual_symplectic_orbit_local_section_continuous B,
    actual_symplectic_orbit_local_section_exact B⟩

theorem raw_original_hw08_symplectic_is_actual_coset_homeomorphism [FiniteDimensional ℝ E]
    (B : ActualSymplecticForms E) :
    ∃ F : ((SympGL E) ⧸ actualSymplecticStabilizer B) ≃ₜ ActualSymplecticForms E,
      ∀ (A : SympGL E) (x y : E),
        (F (QuotientGroup.mk A)).1 x y =
        B.1 ((↑A⁻¹:SympEnd E) x) ((↑A⁻¹:SympEnd E) y) :=
  ⟨actualSymplecticOrbitHomeomorph B,actual_symplectic_homeomorphism_inverse_pullback B⟩

#print axioms raw_original_hw08_actual_left_inverse_pullback
#print axioms raw_original_hw08_actual_symplectic_stabilizer
#print axioms raw_original_hw08_actual_symplectic_local_continuous_section
#print axioms raw_original_hw08_symplectic_is_actual_coset_homeomorphism
end CannasHarness.Smooth.Ch12HW08SymplecticTopology.Literal
