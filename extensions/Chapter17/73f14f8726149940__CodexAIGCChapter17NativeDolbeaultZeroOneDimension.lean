import CannasHarness.CodexAIGCChapter17NativeDolbeaultHarmonicQuotientOne
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The real dimension of ordinary harmonic degree-one forms is twice
the complex dimension of the literal H^{0,1} Dolbeault group on the
existing standard compact connected positive-atlas Kähler four-model. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module MeasureTheory
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch17NativeDolbeaultZeroOneDimension
open Ch17EuclideanStokes Ch17HodgeOverlap Ch17VariableHodgeStar
  Ch17KahlerSurfaceAlgebra Ch17NativeHarmonicOneFinite Ch17NativeScalarPoissonEnergy
  Ch17NativeHistoricalScalarOperatorBridge Ch17DolbeaultCoefficients
  Ch17NativeIntegrableDolbeaultOne Ch17NativeDolbeaultHarmonicQuotientOne

section CoefficientType
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem realOne_neg_slot (A : E [⋀^Fin 1]→L[ℝ] ℝ) (v : E) :
    A ![-v] = -A ![v] := by
  let L : (E →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0 : Fin 1)
  obtain ⟨f,rfl⟩ := L.surjective A
  exact map_neg f v

private theorem oneTuple_eq {T : Type*} (v : Fin 1 → T) : ![v 0] = v := by
  funext i
  fin_cases i
  rfl

/-- The actual real form and its genuine rotated covector combine
as a complex type (0,1) form. -/
theorem realPlusIRotated_type_zeroOne (J : AlmostComplexStructure E M) (A : Form E M 1) :
    (complexFormOfRealPair A (pullOneManifold J A)).HasBidegree J 0 1 := by
  let B := complexFormOfRealPair A (pullOneManifold J A)
  have h (p : M) (u : E) : B p ![u] = (A p ![u] : ℂ) +
      Complex.I * (A p ![J.endomorphism p u] : ℂ) := by
    have he : (fun i => J.endomorphism p (![u] i)) = (![J.endomorphism p u] : Fin 1 → E) := by
      funext i
      fin_cases i
      rfl
    change ((A p ![u] : ℝ) : ℂ) + Complex.I *
      ((A p (fun i => J.endomorphism p (![u] i)) : ℝ) : ℂ) = _
    rw [he]
  refine ⟨rfl,fun p v => ?_⟩
  rw [Fin.sum_univ_one]
  have hv : Function.update v 0 (J.endomorphism p (v 0)) = ![J.endomorphism p (v 0)] := by
    funext i
    fin_cases i
    simp
  rw [hv,← oneTuple_eq v]
  change B p ![J.endomorphism p (v 0)] =
    Complex.I * (((0 : ℕ) : ℂ)-((1 : ℕ) : ℂ)) * B p ![v 0]
  rw [h,h,J.square_neg]
  let T : E [⋀^Fin 1]→L[ℝ] ℝ := A p
  let x : E := v 0
  change (T ![J.endomorphism p x] : ℂ) + Complex.I * (T ![-x] : ℂ) =
    Complex.I * (((0 : ℕ) : ℂ)-((1 : ℕ) : ℂ)) *
      ((T ![x] : ℂ) + Complex.I * (T ![J.endomorphism p x] : ℂ))
  rw [realOne_neg_slot T]
  norm_num
  linear_combination (T ![J.endomorphism p x] : ℂ) * Complex.I_mul_I

end CoefficientType

section Four
local notation "V₄" => L2Coordinates 3
local notation "b₄" => l2Frame 3
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
  [IsManifold 𝓘(ℝ,V₄) ∞ M] [T2Space M] [CompactSpace M]

/-- Real coefficient readback is a genuine real-linear equivalence.
Its inverse assembles the verified real harmonic form a and its
verified harmonic J*a, on the same tangent spaces. -/
def nativeHarmonicZeroOneRealEquiv
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form) (ha : PositiveAtlas b₄ M) :
    let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
    nativeComplexHarmonicZeroOne J g.metric ha hm ≃ₗ[ℝ] nativeHarmonicOneSubmodule b₄ g.metric ha hm := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
  let H := nativeComplexHarmonicZeroOne J g.metric ha hm
  let R := nativeHarmonicOneSubmodule b₄ g.metric ha hm
  let toReal (A : H) : R := ⟨complexFormReal A.val,A.property.2.2.1⟩
  let fromReal (A : R) : H := by
    let B := pullOneManifold J A.val
    have hB : B ∈ R :=
      kahler_Jstar_preserves_harmonic_one b₄ w g J hJ hg ho ha A.val
        A.property.1 A.property.2.1 A.property.2.2
    let T := complexFormOfRealPair A.val B
    have hr : complexFormReal T = A.val := complexFormReal_ofRealPair A.val B
    have hi : complexFormImag T = B := complexFormImag_ofRealPair A.val B
    exact ⟨T,complexFormOfRealPair_smooth A.val B A.property.1 hB.1,
      realPlusIRotated_type_zeroOne J A.val,hr.symm ▸ A.property,hi.symm ▸ hB⟩
  change H ≃ₗ[ℝ] R
  refine { toFun := toReal, invFun := fromReal, left_inv := ?_, right_inv := ?_, map_add' := ?_, map_smul' := ?_ }
  · intro A B
    apply Subtype.ext
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    exact map_add Complex.reCLM (A.val p v) (B.val p v)
  · intro s A
    apply Subtype.ext
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    change (((s : ℂ) * A.val p v).re) = s * (A.val p v).re
    simp [Complex.mul_re]
  · intro A
    apply Subtype.ext
    change complexFormOfRealPair (complexFormReal A.val) (pullOneManifold J (complexFormReal A.val)) = A.val
    rw [← complexFormImag_equiv_rotate_zeroOne J A.val A.property.2.1]
    exact complexFormOfRealPair_real_imag A.val
  · intro A
    apply Subtype.ext
    exact complexFormReal_ofRealPair A.val (pullOneManifold J A.val)

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

/-- Finite dimensionality of the actual Dolbeault quotient is obtained
from the verified finite real harmonic carrier, not inferred from finrank alone. -/
theorem nativeDolbeaultZeroOne_finiteDimensional
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form) (ha : PositiveAtlas b₄ M) :
    FiniteDimensional ℂ (DolbeaultCohomology J 0 1) := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
  let R := nativeHarmonicOneSubmodule b₄ g.metric ha hm
  let H := nativeComplexHarmonicZeroOne J g.metric ha hm
  let e : H ≃ₗ[ℝ] R := nativeHarmonicZeroOneRealEquiv w g J hJ hg ho ha
  letI : FiniteDimensional ℝ R := nativeHarmonicOne_finiteDimensional b₄ g.metric ha hm
  have hei : Function.Injective e.toLinearMap := e.injective
  letI : FiniteDimensional ℝ H := FiniteDimensional.of_injective (V₂:=↥R) e.toLinearMap hei
  letI : FiniteDimensional ℂ H := Module.Finite.of_restrictScalars_finite ℝ ℂ H
  let q := nativeComplexHarmonicZeroOne_equiv_Dolbeault w g J hJ hg ha ho
  let f : H →ₗ[ℂ] DolbeaultCohomology J 0 1 := q.toLinearMap
  have hf : Function.Surjective f := q.surjective
  exact FiniteDimensional.of_surjective (V:=↥H) f hf

private theorem realDegreeComplex : Module.finrank ℝ ℂ = 2 := by
  rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]

/-- Textbook b₁ here is the real dimension of the original smooth de Rham group.
The result uses actual smooth representatives and the previously proved
canonical H^{0,1} quotient; no singular comparison is asserted. -/
theorem nativeDolbeaultZeroOne_double_finrank_eq_deRhamOne
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form) (ha : PositiveAtlas b₄ M) :
    2 * Module.finrank ℂ (DolbeaultCohomology J 0 1) =
      Module.finrank ℝ (DeRhamCohomology V₄ M (univ : Set M) 1) := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
  let G : NativeScalarEnergyData M := ⟨g.metric,ha,hm⟩
  let H := nativeComplexHarmonicZeroOne J g.metric ha hm
  let R := nativeHarmonicOneSubmodule b₄ g.metric ha hm
  let q := nativeComplexHarmonicZeroOne_equiv_Dolbeault w g J hJ hg ha ho
  let e : H ≃ₗ[ℝ] R := nativeHarmonicZeroOneRealEquiv w g J hJ hg ho ha
  let r : R ≃ₗ[ℝ] DeRhamCohomology V₄ M (univ : Set M) 1 :=
    nativeHistoricalHarmonicOneProjectDeRhamEquiv G
  calc
    _ = 2 * Module.finrank ℂ H := congrArg (fun n : ℕ => 2*n) q.finrank_eq.symm
    _ = Module.finrank ℝ H := by
      rw [← realDegreeComplex]
      letI : Module.Free ℂ H := Module.Free.of_divisionRing (K:=ℂ) (V:=↥H)
      exact Module.finrank_mul_finrank ℝ ℂ H
    _ = Module.finrank ℝ R := e.finrank_eq
    _ = _ := r.finrank_eq

end Four
end CannasHarness.Smooth.Ch17NativeDolbeaultZeroOneDimension
