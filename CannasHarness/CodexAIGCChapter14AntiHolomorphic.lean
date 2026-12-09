import CannasHarness.CodexAIGCChapter14Cotangent
import CannasHarness.CodexAIGCUnnumbered15ChartCR

/-! §14.3, PDF88 b010: the anti-holomorphic zero-∂ criterion. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold BigOperators ComplexConjugate
open Set

namespace CannasHarness.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conjugation is real-linear on the output and swaps the two projectors. -/
def ch14ConjCovector (η : Ch14ComplexCovector E) : Ch14ComplexCovector E :=
  Complex.conjCLE.toContinuousLinearMap.comp η

theorem ch14CotangentTen_conj (J : E →L[ℝ] E) (η : Ch14ComplexCovector E) :
    ch14CotangentTen J (ch14ConjCovector η) =
      ch14ConjCovector (ch14CotangentZeroOne J η) := by
  ext u
  have h (ζ : Ch14ComplexCovector E) (v : E) :
      ch14ConjCovector ζ v = conj (ζ v) := rfl
  rw [ch14CotangentTen_apply, h, h, h, ch14CotangentZeroOne_apply]
  simp [map_div₀, map_add, map_mul, Complex.conj_I, sub_eq_add_neg, show conj (2 : ℂ) = 2 from Complex.conj_natCast 2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The original component relation gives ∂f=0 precisely when df is
antilinear with respect to the given almost complex structure. -/
theorem ch14_IsDel_zero_iff_antiCommutes (J : AlmostComplexStructure E M)
    (f : ComplexForm E M 0) :
    IsDel (r := 0) (s := 0) J f 0 ↔
    ∀ (p : M) (u : TangentSpace 𝓘(ℝ,E) p),
      (ComplexForm.exteriorDerivative f) p ![J.endomorphism p u] =
        -Complex.I * (ComplexForm.exteriorDerivative f) p ![u] := by
  let d : ComplexForm E M 1 := ComplexForm.exteriorDerivative f
  have ht : IsDel (r := 0) (s := 0) J f 0 ↔ ComplexForm.HasBidegree J 0 1 d := by
    constructor
    · rintro ⟨a,ha,hSum,hZero⟩
      have hz : a (1 : Fin 2) = 0 := hZero
      have h₀ : a (0 : Fin 2) = d := by
        rw [Fin.sum_univ_two,hz] at hSum
        exact (add_zero (a (0 : Fin 2))).symm.trans hSum
      have h := ha (0 : Fin 2)
      change ComplexForm.HasBidegree J 0 1 (a (0 : Fin 2)) at h
      rwa [h₀] at h
    · intro h
      let a : Fin 2 → ComplexForm E M 1 := ![d,0]
      refine ⟨a,?_,?_,rfl⟩
      · intro j
        fin_cases j
        · exact h
        · change ComplexForm.HasBidegree J 1 0 (0 : ComplexForm E M 1)
          simp [ComplexForm.HasBidegree]
      · rw [Fin.sum_univ_two]
        exact add_zero _
  rw [ht]
  have hterm (p : M) (v : Fin 1 → TangentSpace 𝓘(ℝ,E) p) :
      (∑ j : Fin 1, d p (Function.update v j (J.endomorphism p (v j)))) =
        d p ![J.endomorphism p (v 0)] := by
    rw [Fin.sum_univ_one]
    congr 1
    funext i
    fin_cases i
    simp
  constructor
  · intro h p u
    have hh := h.2 p ![u]
    change (∑ j : Fin 1, d p (Function.update ![u] j (J.endomorphism p (![u] j)))) = _ at hh
    rw [hterm] at hh
    simpa only [Nat.cast_zero,Nat.cast_one,zero_sub,mul_neg,mul_one,neg_mul, Matrix.cons_val_zero] using hh
  · intro h
    refine ⟨rfl, fun p v => ?_⟩
    rw [hterm]
    have hv : ![v 0] = v := by
      funext i
      fin_cases i
      rfl
    have h' := h p (v 0)
    change d p ![J.endomorphism p (v 0)] = -Complex.I * d p ![v 0] at h'
    rw [hv] at h'
    simpa only [Nat.cast_zero,Nat.cast_one,zero_sub,mul_neg,mul_one,neg_mul] using h'

section ActualAtlas
variable {C X : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
  [FiniteDimensional ℝ C] [TopologicalSpace X] [ChartedSpace C X]
  [IsManifold 𝓘(ℝ,C) ∞ X]

/-- On real-differentiable scalar functions the atlas exterior derivative
commutes with conjugation. -/
theorem ch14_atlas_derivative_conj
    (f : X → ℂ) (p : X)
    (hr : DifferentiableAt ℝ (f ∘ (chartAt C p).symm) (chartAt C p p))
    (u : TangentSpace 𝓘(ℝ,C) p) :
    (ComplexForm.exteriorDerivative (complexFunctionZeroForm (fun q => conj (f q)))) p ![u] =
     conj ((ComplexForm.exteriorDerivative (complexFunctionZeroForm f)) p ![u]) := by
  rw [exteriorDerivative_complexFunctionZeroForm_apply,
    exteriorDerivative_complexFunctionZeroForm_apply]
  let e := chartAt C p
  let g : C → ℂ := f ∘ e.symm
  let K := Complex.conjCLE.toContinuousLinearMap
  have hD := (K.hasFDerivAt).comp (e p) hr.hasFDerivAt
  have hd : fderiv ℝ (K ∘ g) (e p) = K.comp (fderiv ℝ g (e p)) := hD.fderiv
  change fderiv ℝ (K ∘ g) (e p) _ = K (fderiv ℝ g (e p) _)
  rw [hd]
  rfl

/-- The book's anti-holomorphic criterion, on the same real charts
where their complex atlas induces J. Here anti-holomorphic means
that the complex conjugate scalar function is chartwise holomorphic. -/
theorem ch14_IsDel_zero_iff_antiHolomorphicInChart
    (J : AlmostComplexStructure C X) (f : X → ℂ)
    (hr : ∀ p : X, DifferentiableAt ℝ (f ∘ (chartAt C p).symm) (chartAt C p p))
    (hJ : ∀ (p : X) (u : TangentSpace 𝓘(ℝ,C) p),
      let de : C →L[ℝ] C := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,C) (chartAt C p) p
      de (J.endomorphism p u) = Complex.I • de u) :
    IsDel (r := 0) (s := 0) J (complexFunctionZeroForm f) 0 ↔
      ∀ p : X, DifferentiableAt ℂ ((fun q => conj (f q)) ∘ (chartAt C p).symm)
        (chartAt C p p) := by
  let F : X → ℂ := fun q => conj (f q)
  have hrF (p : X) : DifferentiableAt ℝ (F ∘ (chartAt C p).symm) (chartAt C p p) :=
    Complex.conjCLE.differentiableAt.comp _ (hr p)
  rw [← delBar_complexFunctionZeroForm_eq_zero_iff_chartDifferentiable J F hrF hJ,
    delBarZeroZero_eq_zero_iff_exteriorDerivative_commutesJ,
    ch14_IsDel_zero_iff_antiCommutes]
  constructor
  · intro h p u
    rw [ch14_atlas_derivative_conj f p (hr p), ch14_atlas_derivative_conj f p (hr p), h p u]
    simp [map_mul, Complex.conj_I]
  · intro h p u
    have hh := h p u
    dsimp only [F] at hh
    rw [ch14_atlas_derivative_conj f p (hr p), ch14_atlas_derivative_conj f p (hr p)] at hh
    have he := congrArg conj hh
    simpa only [Complex.conj_conj, map_mul, Complex.conj_I] using he

#print axioms ch14CotangentTen_conj
#print axioms ch14_IsDel_zero_iff_antiCommutes
#print axioms ch14_atlas_derivative_conj
#print axioms ch14_IsDel_zero_iff_antiHolomorphicInChart

end ActualAtlas
end CannasHarness.Smooth
