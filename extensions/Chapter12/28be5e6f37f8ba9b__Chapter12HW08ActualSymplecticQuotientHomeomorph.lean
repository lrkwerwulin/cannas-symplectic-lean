import CannasHarness.Chapter12HW08ActualSymplecticLocalQuotient
import CannasHarness.Chapter12HW08ActualSymplecticTransitivitySupport

/-! The symplectic half of original Homework 8 #1 with the actual
coset quotient topology. This is a homeomorphism, not a promised
smooth quotient or an algebraic-only equivalence. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section
open Set Function Topology Module
namespace CannasHarness.Smooth.Ch12HW08SymplecticTopology
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev ActualSymplecticOrbitQuotient (B : ActualSymplecticForms E) :=
  (SympGL E) ⧸ actualSymplecticStabilizer B

def actualSymplecticOrbitEquiv (B : ActualSymplecticForms E) :
    ActualSymplecticOrbitQuotient B ≃ ActualSymplecticForms E :=
  (MulAction.orbitEquivQuotientStabilizer (SympGL E) B).symm.trans
    ⟨Subtype.val,fun C => ⟨C,actual_symplectic_topological_action_transitive_support B C⟩,
      fun _ => rfl,fun _ => rfl⟩

theorem actual_symplectic_orbit_equiv_literal (B : ActualSymplecticForms E) (A : SympGL E) :
    actualSymplecticOrbitEquiv B (QuotientGroup.mk A)=A • B :=
  MulAction.orbitEquivQuotientStabilizer_symm_apply (SympGL E) B A

theorem actual_symplectic_orbit_equiv_continuous (B : ActualSymplecticForms E) :
    Continuous (actualSymplecticOrbitEquiv B) := by
  apply (QuotientGroup.isQuotientMap_mk (actualSymplecticStabilizer B)).continuous_iff.mpr
  have eq : (actualSymplecticOrbitEquiv B : ActualSymplecticOrbitQuotient B → ActualSymplecticForms E) ∘
      QuotientGroup.mk = fun A : SympGL E => A • B :=
    funext (actual_symplectic_orbit_equiv_literal B)
  rw [eq]
  exact actual_symplectic_orbit_map_continuous B

theorem actual_symplectic_orbit_equiv_inverse_is_explicit_local_coset
    (B C : ActualSymplecticForms E) (A : SympGL E) (hA : A • B=C)
    (D : actualSymplecticOrbitWindow C) :
    (actualSymplecticOrbitEquiv B).symm D.1 =
      QuotientGroup.mk (actualSymplecticOrbitLocalSection C D*A) := by
  apply (actualSymplecticOrbitEquiv B).injective
  rw [Equiv.apply_symm_apply,actual_symplectic_orbit_equiv_literal,
    mul_smul,hA,actual_symplectic_orbit_local_section_exact C D]

theorem actual_symplectic_orbit_equiv_inverse_continuous (B : ActualSymplecticForms E) :
    Continuous (actualSymplecticOrbitEquiv B).symm := by
  apply continuous_iff_continuousAt.2
  intro C
  obtain ⟨A,hA⟩ := actual_symplectic_topological_action_transitive_support B C
  let W := actualSymplecticOrbitWindow C
  let g : W → ActualSymplecticOrbitQuotient B :=
    fun D => QuotientGroup.mk (actualSymplecticOrbitLocalSection C D*A)
  have hg : Continuous g := QuotientGroup.continuous_mk.comp
    ((actual_symplectic_orbit_local_section_continuous C).mul continuous_const)
  have he : W.restrict ⇑(actualSymplecticOrbitEquiv B).symm=g :=
    funext (actual_symplectic_orbit_equiv_inverse_is_explicit_local_coset B C A hA)
  have hc : ContinuousOn (actualSymplecticOrbitEquiv B).symm W :=
    continuousOn_iff_continuous_restrict.2 (he.symm ▸ hg)
  exact hc.continuousAt ((actual_symplectic_orbit_window_is_open C).mem_nhds
    (actual_symplectic_orbit_window_contains_base C))

def actualSymplecticOrbitHomeomorph (B : ActualSymplecticForms E) :
    ActualSymplecticOrbitQuotient B ≃ₜ ActualSymplecticForms E where
  toEquiv := actualSymplecticOrbitEquiv B
  continuous_toFun := actual_symplectic_orbit_equiv_continuous B
  continuous_invFun := actual_symplectic_orbit_equiv_inverse_continuous B

theorem actual_symplectic_homeomorphism_inverse_pullback
    (B : ActualSymplecticForms E) (A : SympGL E) (x y : E) :
    (actualSymplecticOrbitHomeomorph B (QuotientGroup.mk A)).1 x y =
      B.1 ((↑A⁻¹:SympEnd E) x) ((↑A⁻¹:SympEnd E) y) := by
  change (actualSymplecticOrbitEquiv B (QuotientGroup.mk A)).1 x y=_
  rw [actual_symplectic_orbit_equiv_literal]
  exact actual_symplectic_action_literal A B x y

#print axioms actual_symplectic_orbit_equiv_inverse_is_explicit_local_coset
#print axioms actual_symplectic_orbit_equiv_inverse_continuous
#print axioms actualSymplecticOrbitHomeomorph
#print axioms actual_symplectic_homeomorphism_inverse_pullback
end CannasHarness.Smooth.Ch12HW08SymplecticTopology
