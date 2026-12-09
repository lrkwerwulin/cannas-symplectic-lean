import CannasHarness.CodexAIGCDolbeault

/-! §15.2, printed p.88. The vanishing of the actual bidegree (0,1)
component of the exterior derivative of a zero-form is equivalent
to the pointwise Cauchy–Riemann condition on that same derivative. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- In degree one the two indexed components in the actual definition
are exactly types (0,1) and (1,0). -/
theorem delBarZeroZero_eq_zero_iff_bidegreeOneZero (J : AlmostComplexStructure E M)
    (α : ComplexForm E M 0) :
    IsDelBar (r := 0) (s := 0) J α 0 ↔
      ComplexForm.HasBidegree J 1 0 (ComplexForm.exteriorDerivative α) := by
  constructor
  · rintro ⟨a, ha, hsum, hzero⟩
    have hz : a (0 : Fin 2) = 0 := hzero
    have hs : a (1 : Fin 2) = ComplexForm.exteriorDerivative α := calc
      a (1 : Fin 2) = 0 + a (1 : Fin 2) := (zero_add _).symm
      _ = a (0 : Fin 2) + a (1 : Fin 2) :=
        congrArg (fun z : ComplexForm E M 1 => z + a (1 : Fin 2)) hz.symm
      _ = ∑ j : Fin 2, a j := (Fin.sum_univ_two (fun j : Fin 2 => a j)).symm
      _ = ComplexForm.exteriorDerivative α := hsum
    have hb := ha (1 : Fin 2)
    change ComplexForm.HasBidegree J 1 0 (a (1 : Fin 2)) at hb
    rwa [hs] at hb
  · intro hb
    let a : Fin 2 → ComplexForm E M 1 := ![0, ComplexForm.exteriorDerivative α]
    refine ⟨a, ?_, ?_, rfl⟩
    · intro j
      fin_cases j
      · change ComplexForm.HasBidegree J 0 1 (0 : ComplexForm E M 1)
        simp [ComplexForm.HasBidegree]
      · exact hb
    · rw [Fin.sum_univ_two]
      exact zero_add _

private theorem oneTuple_apply_update_at_zero (J : AlmostComplexStructure E M)
    (p : M) (v : Fin 1 → TangentSpace 𝓘(ℝ, E) p) :
    Function.update v 0 (J.endomorphism p (v 0)) = ![J.endomorphism p (v 0)] := by
  funext i
  fin_cases i
  simp

/-- This is a criterion about the original atlas exterior differential, not
a newly assigned Dolbeault operator or an assumed decomposition theorem. -/
theorem delBarZeroZero_eq_zero_iff_exteriorDerivative_commutesJ (J : AlmostComplexStructure E M)
    (α : ComplexForm E M 0) :
    IsDelBar (r := 0) (s := 0) J α 0 ↔
      ∀ (p : M) (u : TangentSpace 𝓘(ℝ, E) p),
        (ComplexForm.exteriorDerivative α) p ![J.endomorphism p u] =
          Complex.I * (ComplexForm.exteriorDerivative α) p ![u] := by
  rw [delBarZeroZero_eq_zero_iff_bidegreeOneZero]
  constructor
  · intro h p u
    have he := h.2 p ![u]
    let f := fun j : Fin 1 =>
      (ComplexForm.exteriorDerivative α) p (Function.update ![u] j (J.endomorphism p (![u] j)))
    have hh : (∑ j : Fin 1, f j) = Complex.I * (ComplexForm.exteriorDerivative α) p ![u] := by
      simpa only [Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] using he
    rw [Fin.sum_univ_one] at hh
    exact (congrArg (fun z => (ComplexForm.exteriorDerivative α) p z)
      (oneTuple_apply_update_at_zero J p ![u])).symm.trans hh
  · intro h
    refine ⟨rfl, fun p v => ?_⟩
    have hv : ![v 0] = v := by
      funext i
      fin_cases i
      rfl
    let f := fun j : Fin 1 =>
      (ComplexForm.exteriorDerivative α) p (Function.update v j (J.endomorphism p (v j)))
    have hh : (∑ j : Fin 1, f j) = Complex.I * (ComplexForm.exteriorDerivative α) p v := by
      rw [Fin.sum_univ_one]
      exact (congrArg (fun z => (ComplexForm.exteriorDerivative α) p z)
        (oneTuple_apply_update_at_zero J p v)).trans
        ((h p (v 0)).trans (congrArg (fun z => Complex.I * (ComplexForm.exteriorDerivative α) p z) hv))
    simpa only [Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] using hh

#print axioms delBarZeroZero_eq_zero_iff_bidegreeOneZero
#print axioms delBarZeroZero_eq_zero_iff_exteriorDerivative_commutesJ

end CannasHarness.Smooth
