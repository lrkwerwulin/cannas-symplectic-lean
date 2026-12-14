import CannasHarness.Chapter12ActualComplexModuleIntertwiners

set_option autoImplicit false
set_option warningAsError true

open CannasHarness.Chapter12ActualComplexModules
namespace RawCannas12ComplexScalarStructure

universe u v
variable {V : Type u} {W : Type v} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Given actual I multiplication on the specified real space, the entire complex
module with that multiplication is unique, with no supplied algebraic norm. -/
theorem printed_p68_complex_extension_unique
    (J : V →ₗ[ℝ] V) (hJ : ∀ x : V, J (J x) = -x) :
    ∃! m : {m : Module ℂ V // letI := m; IsScalarTower ℝ ℂ V},
      letI := m.1
      ∀ x : V, Complex.I • x = J x := by
  let j : ActualJ V := ⟨J,hJ⟩
  refine ⟨actualComplexOfJ j, actualComplexOfJ_I j, ?_⟩
  intro m hm
  apply actualComplexModule_ext_I
  intro x
  exact (hm x).trans (actualComplexOfJ_I j x).symm

/-- Conversely, starting from arbitrary compatible scalar action, this really gives
the exact square relation and recovers the identical scalar action structure. -/
theorem printed_p68_complex_extension_converse (m : ActualComplexModule V) :
    ∃ (J : V →ₗ[ℝ] V) (hJ : ∀ x : V, J (J x) = -x),
      actualComplexOfJ ⟨J,hJ⟩ = m ∧
      (letI := m.1; ∀ x : V, J x = Complex.I • x) :=
  ⟨(actualJOfComplex m).1, (actualJOfComplex m).2, actualComplex_round_trip m,
    actualJOfComplex_apply m⟩

/-- Explicit object equivalence in the printed claim, independent of dimension. -/
def printed_p68_full_equivalence :
    {J : V →ₗ[ℝ] V // ∀ x : V, J (J x) = -x} ≃
      {m : Module ℂ V // letI := m; IsScalarTower ℝ ℂ V} :=
  actualBookComplexEquiv (V := V)

/-- On different original spaces, real linear intertwiners uniquely lift, preserving
the literal map at each point, not just one invertible orbit or stabilizer. -/
theorem actual_all_real_intertwiners_lift_uniquely (A : ActualComplexModule V)
    (B : ActualComplexModule W) (f : V →ₗ[ℝ] W)
    (hf : ∀ x : V, f ((actualJOfComplex A).1 x) = (actualJOfComplex B).1 (f x)) :
    letI := A.1
    letI := B.1
    ∃! g : V →ₗ[ℂ] W, ∀ x : V, g x = f x := by
  letI : Module ℂ V := A.1
  letI : Module ℂ W := B.1
  refine ⟨actualExtendIntertwiner A B ⟨f,hf⟩, fun _ => rfl, ?_⟩
  intro g hg
  exact LinearMap.ext hg

#print axioms printed_p68_complex_extension_unique
#print axioms printed_p68_complex_extension_converse
#print axioms printed_p68_full_equivalence
#print axioms actual_all_real_intertwiners_lift_uniquely

end RawCannas12ComplexScalarStructure
