import CannasHarness.CodexAIGCChapter17NativeDolbeaultOneProjection
import CannasHarness.CodexAIGCUnnumbered15ChartNaturality
import CannasHarness.CodexAIGCChapter17NativeKahlerManifoldStarFour

/-! Actual real and imaginary coefficient maps for the existing complex-valued
native differential forms. Both commute with the original chartwise d. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch17DolbeaultCoefficients
open Ch17DolbeaultOneProjection Ch17KahlerSurfaceAlgebra

section Local
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}

private theorem output_extDerivWithin
    (L : F →L[ℝ] G) (a : E → E [⋀^Fin k]→L[ℝ] F) (s : Set E) (x : E)
    (hx : UniqueDiffWithinAt ℝ s x) (ha : DifferentiableWithinAt ℝ a s x) :
    extDerivWithin (fun y => L.compContinuousAlternatingMap (a y)) s x =
      L.compContinuousAlternatingMap (extDerivWithin a s x) := by
  let T := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E F G (Fin k) L
  have hd : fderivWithin ℝ (fun y => L.compContinuousAlternatingMap (a y)) s x =
      T.comp (fderivWithin ℝ a s x) :=
    (T.hasFDerivAt.comp_hasFDerivWithinAt x ha.hasFDerivWithinAt).fderivWithin hx
  apply ContinuousAlternatingMap.ext
  intro v
  unfold extDerivWithin
  change ContinuousAlternatingMap.alternatizeUncurryFin
    (fderivWithin ℝ (fun y => L.compContinuousAlternatingMap (a y)) s x) v =
      L (ContinuousAlternatingMap.alternatizeUncurryFin (fderivWithin ℝ a s x) v)
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,hd,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  rfl

end Local

section Forms
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {k : ℕ}

/-- A fixed real-linear coordinate of the values of an actual complex form. -/
def complexFormCoordinate (L : ℂ →L[ℝ] ℝ) (A : ComplexForm E M k) : Form E M k :=
  fun p => L.compContinuousAlternatingMap (A p)

abbrev complexFormReal (A : ComplexForm E M k) : Form E M k :=
  complexFormCoordinate Complex.reCLM A

abbrev complexFormImag (A : ComplexForm E M k) : Form E M k :=
  complexFormCoordinate Complex.imCLM A

/-- Assemble a complex-valued form from two real coefficient forms, on
their very same tangent space. -/
def complexFormOfRealPair (A B : Form E M k) : ComplexForm E M k :=
  fun p => Complex.ofRealCLM.compContinuousAlternatingMap (A p) +
    Complex.I • Complex.ofRealCLM.compContinuousAlternatingMap (B p)

theorem complexFormCoordinate_smooth (L : ℂ →L[ℝ] ℝ) (A : ComplexForm E M k)
    (hA : A.IsSmooth) : (complexFormCoordinate L A).IsSmooth := by
  intro p
  let T := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℝ (Fin k) L
  exact T.contDiff.comp_contDiffOn (hA p)

theorem complexFormOfRealPair_smooth (A B : Form E M k)
    (hA : A.IsSmooth) (hB : B.IsSmooth) : (complexFormOfRealPair A B).IsSmooth := by
  intro p
  let T := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℝ ℂ (Fin k) Complex.ofRealCLM
  have h₁ := T.contDiff.comp_contDiffOn (hA p)
  have h₂ := T.contDiff.comp_contDiffOn (hB p)
  exact h₁.add (h₂.const_smul Complex.I)

theorem complexFormReal_ofRealPair (A B : Form E M k) :
    complexFormReal (complexFormOfRealPair A B) = A := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change (((A p v : ℝ) : ℂ) + Complex.I * ((B p v : ℝ) : ℂ)).re = A p v
  simp [Complex.add_re,Complex.mul_re]

theorem complexFormImag_ofRealPair (A B : Form E M k) :
    complexFormImag (complexFormOfRealPair A B) = B := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change (((A p v : ℝ) : ℂ) + Complex.I * ((B p v : ℝ) : ℂ)).im = B p v
  simp [Complex.add_im,Complex.mul_im]

theorem complexFormOfRealPair_real_imag (A : ComplexForm E M k) :
    complexFormOfRealPair (complexFormReal A) (complexFormImag A) = A := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change ((A p v).re : ℂ) + Complex.I * ((A p v).im : ℂ) = A p v
  rw [mul_comm Complex.I,Complex.re_add_im]

theorem complexFormCoordinate_sub (L : ℂ →L[ℝ] ℝ) (A B : ComplexForm E M k) :
    complexFormCoordinate L (A-B) = complexFormCoordinate L A - complexFormCoordinate L B := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  exact map_sub L (A p v) (B p v)

theorem complexFormCoordinate_exteriorDerivative [FiniteDimensional ℝ E]
    (L : ℂ →L[ℝ] ℝ) (A : ComplexForm E M k) (hA : A.IsSmooth) :
    complexFormCoordinate L A.exteriorDerivative = (complexFormCoordinate L A).exteriorDerivative := by
  funext p
  let e := chartAt E p
  have hy : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have hd : DifferentiableWithinAt ℝ (ComplexForm.inChart A p) e.target (e p) :=
    hA p |>.differentiableOn (by simp) (e p) hy
  have hu : UniqueDiffWithinAt ℝ e.target (e p) := e.open_target.uniqueDiffWithinAt hy
  have h := output_extDerivWithin L (ComplexForm.inChart A p) e.target (e p) hu hd
  change
    L.compContinuousAlternatingMap ((extDerivWithin (ComplexForm.inChart A p) e.target
      (e p)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p)) =
      (extDerivWithin (fun y => L.compContinuousAlternatingMap (ComplexForm.inChart A p y))
        e.target (e p)).compContinuousLinearMap (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p)
  rw [h]
  rfl

private theorem oneTuple_eq {V : Type*} (v : Fin 1 → V) : ![v 0] = v := by
  funext i
  fin_cases i
  rfl

/-- Real part of the exact (-i)-type projector, not a new Dolbeault map. -/
theorem complexFormReal_projectZeroOne (J : AlmostComplexStructure E M) (A : ComplexForm E M 1) :
    complexFormReal (projectZeroOne J A) =
      (2 : ℝ)⁻¹ • (complexFormReal A - pullOneManifold J (complexFormImag A)) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have he := projectZeroOne_apply J A p (v 0)
  rw [oneTuple_eq v] at he
  change (projectZeroOne J A p v).re =
    (2 : ℝ)⁻¹ * ((A p v).re - (A p (fun i => J.endomorphism p (v i))).im)
  have hv : ![J.endomorphism p (v 0)] = (fun i => J.endomorphism p (v i)) :=
    oneTuple_eq (fun i => J.endomorphism p (v i))
  rw [he,hv]
  simp [Complex.div_ofNat_re,Complex.add_re,Complex.mul_re]
  ring

/-- Imaginary part of the exact (-i)-type projector. -/
theorem complexFormImag_projectZeroOne (J : AlmostComplexStructure E M) (A : ComplexForm E M 1) :
    complexFormImag (projectZeroOne J A) =
      (2 : ℝ)⁻¹ • (complexFormImag A + pullOneManifold J (complexFormReal A)) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have he := projectZeroOne_apply J A p (v 0)
  rw [oneTuple_eq v] at he
  change (projectZeroOne J A p v).im =
    (2 : ℝ)⁻¹ * ((A p v).im + (A p (fun i => J.endomorphism p (v i))).re)
  have hv : ![J.endomorphism p (v 0)] = (fun i => J.endomorphism p (v i)) :=
    oneTuple_eq (fun i => J.endomorphism p (v i))
  rw [he,hv]
  simp [Complex.div_ofNat_im,Complex.add_im,Complex.mul_im]
  ring

end Forms
end CannasHarness.Smooth.Ch17DolbeaultCoefficients
