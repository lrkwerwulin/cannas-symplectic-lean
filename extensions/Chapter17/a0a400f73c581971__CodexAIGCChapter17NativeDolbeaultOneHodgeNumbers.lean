import CannasHarness.CodexAIGCChapter17NativeDolbeaultHarmonicOneZeroComparison
import CannasHarness.CodexAIGCChapter17NativeDolbeaultZeroOneDimension

/-! Actual conjugation exchanges degree-one harmonic types. With the
checked canonical Dolbeault quotients, the degree-one Hodge numbers are
finite, equal, and each half the real smooth de Rham dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module MeasureTheory
open scoped BigOperators ContDiff Manifold ComplexConjugate
namespace CannasHarness.Smooth.Ch17NativeDolbeaultOneHodgeNumbers
open Ch17DolbeaultCoefficients Ch17TopFormLinearity Ch17EuclideanStokes
  Ch17HodgeOverlap Ch17VariableHodgeStar Ch17KahlerSurfaceAlgebra
  Ch17NativeHarmonicOneFinite Ch17NativeDolbeaultZeroOneDimension
  Ch17NativeDolbeaultHarmonicOneZeroComparison Ch17NativeDolbeaultHarmonicQuotientOne

section Conjugation
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {k : ℕ}

/-- Conjugate the actual complex value of a native differential form. -/
def nativeComplexFormConj (A : ComplexForm E M k) : ComplexForm E M k :=
  complexFormOfRealPair (complexFormReal A) (-complexFormImag A)

theorem nativeComplexFormConj_apply (A : ComplexForm E M k) (p : M)
    (v : Fin k → TangentSpace 𝓘(ℝ,E) p) :
    nativeComplexFormConj A p v = conj (A p v) := by
  change ((A p v).re : ℂ) + Complex.I * ((-(A p v).im : ℝ) : ℂ) = _
  apply Complex.ext
  · simp [Complex.add_re,Complex.mul_re]
  · simp [Complex.add_im,Complex.mul_im]

theorem nativeComplexFormConj_real (A : ComplexForm E M k) :
    complexFormReal (nativeComplexFormConj A) = complexFormReal A :=
  complexFormReal_ofRealPair _ _

theorem nativeComplexFormConj_imag (A : ComplexForm E M k) :
    complexFormImag (nativeComplexFormConj A) = -complexFormImag A :=
  complexFormImag_ofRealPair _ _

theorem nativeComplexFormConj_smooth (A : ComplexForm E M k) (hA : A.IsSmooth) :
    (nativeComplexFormConj A).IsSmooth := by
  have hR : (complexFormReal A).IsSmooth := complexFormCoordinate_smooth _ _ hA
  have hI : (complexFormImag A).IsSmooth := complexFormCoordinate_smooth _ _ hA
  exact complexFormOfRealPair_smooth _ _ hR ((smoothFormSubmodule (E:=E) (M:=M) k).neg_mem hI)

theorem nativeComplexFormConj_involutive (A : ComplexForm E M k) :
    nativeComplexFormConj (nativeComplexFormConj A) = A := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rw [nativeComplexFormConj_apply,nativeComplexFormConj_apply]
  exact star_star _

theorem nativeComplexFormConj_add (A B : ComplexForm E M k) :
    nativeComplexFormConj (A+B) = nativeComplexFormConj A + nativeComplexFormConj B := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change nativeComplexFormConj (A+B) p v = nativeComplexFormConj A p v + nativeComplexFormConj B p v
  rw [nativeComplexFormConj_apply,nativeComplexFormConj_apply,nativeComplexFormConj_apply]
  exact map_add (starRingEnd ℂ) _ _

/-- This really is conjugate-linear in the original complex coefficients. -/
theorem nativeComplexFormConj_complex_smul (c : ℂ) (A : ComplexForm E M k) :
    nativeComplexFormConj (c • A) = conj c • nativeComplexFormConj A := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change nativeComplexFormConj (c • A) p v = conj c * nativeComplexFormConj A p v
  rw [nativeComplexFormConj_apply,nativeComplexFormConj_apply]
  exact map_mul (starRingEnd ℂ) _ _

theorem nativeComplexFormConj_bidegree (J : AlmostComplexStructure E M) (r s : ℕ)
    (A : ComplexForm E M k) (hA : A.HasBidegree J r s) :
    (nativeComplexFormConj A).HasBidegree J s r := by
  refine ⟨(Nat.add_comm s r).trans hA.1,fun p v => ?_⟩
  simp only [nativeComplexFormConj_apply]
  rw [← map_sum,hA.2 p v]
  simp only [map_mul,map_sub,map_natCast,Complex.conj_I]
  ring

end Conjugation

section Four
local notation "V₄" => L2Coordinates 3
local notation "b₄" => l2Frame 3
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold 𝓘(ℝ,V₄) ∞ M]

/-- Conjugation exchanges the two genuine harmonic spaces as
real vector spaces, with the form-valued maps precisely conjugation. -/
def nativeHarmonicOneZeroConjRealEquiv (J : AlmostComplexStructure V₄ M) (g : RiemannianMetric V₄ M)
    (ha : PositiveAtlas b₄ M) (hm : MetricCoefficientsSmooth b₄ g) :
    nativeComplexHarmonicOneZero J g ha hm ≃ₗ[ℝ] nativeComplexHarmonicZeroOne J g ha hm := by
  let X := nativeComplexHarmonicOneZero J g ha hm
  let Y := nativeComplexHarmonicZeroOne J g ha hm
  let H := nativeHarmonicOneSubmodule b₄ g ha hm
  let f (A : X) : Y :=
    ⟨nativeComplexFormConj A.val,nativeComplexFormConj_smooth A.val A.property.1,
      nativeComplexFormConj_bidegree J 1 0 A.val A.property.2.1,
      (nativeComplexFormConj_real A.val).symm ▸ A.property.2.2.1,
      (nativeComplexFormConj_imag A.val).symm ▸ H.neg_mem A.property.2.2.2⟩
  let g' (A : Y) : X :=
    ⟨nativeComplexFormConj A.val,nativeComplexFormConj_smooth A.val A.property.1,
      nativeComplexFormConj_bidegree J 0 1 A.val A.property.2.1,
      (nativeComplexFormConj_real A.val).symm ▸ A.property.2.2.1,
      (nativeComplexFormConj_imag A.val).symm ▸ H.neg_mem A.property.2.2.2⟩
  change X ≃ₗ[ℝ] Y
  refine { toFun := f, invFun := g', map_add' := ?_, map_smul' := ?_, left_inv := ?_, right_inv := ?_ }
  · intro A B
    apply Subtype.ext
    exact nativeComplexFormConj_add A.val B.val
  · intro s A
    apply Subtype.ext
    change nativeComplexFormConj ((s : ℂ) • A.val) = (s : ℂ) • nativeComplexFormConj A.val
    rw [nativeComplexFormConj_complex_smul,Complex.conj_ofReal]
  · intro A
    exact Subtype.ext (nativeComplexFormConj_involutive A.val)
  · intro A
    exact Subtype.ext (nativeComplexFormConj_involutive A.val)

variable [T2Space M] [CompactSpace M]

/-- Actual H^{1,0} is finite dimensional through the literal harmonic
identification and the verified finite real harmonic carrier. -/
theorem nativeDolbeaultOneZero_finiteDimensional
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form) (ha : PositiveAtlas b₄ M) :
    FiniteDimensional ℂ (DolbeaultCohomology J 1 0) := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
  let U := nativeComplexHarmonicOneZero J g.metric ha hm
  let H := nativeHarmonicOneSubmodule b₄ g.metric ha hm
  let e : U ≃ₗ[ℝ] H :=
    (nativeHarmonicOneZeroConjRealEquiv J g.metric ha hm).trans
      (nativeHarmonicZeroOneRealEquiv w g J hJ hg ho ha)
  letI : FiniteDimensional ℝ H := nativeHarmonicOne_finiteDimensional b₄ g.metric ha hm
  have hei : Function.Injective e.toLinearMap := e.injective
  letI : FiniteDimensional ℝ U := FiniteDimensional.of_injective (V₂:=↥H) e.toLinearMap hei
  letI : FiniteDimensional ℂ U := Module.Finite.of_restrictScalars_finite ℝ ℂ U
  let q := nativeComplexHarmonicOneZero_equiv_Dolbeault w g J hJ hg ho ha
  let f : U →ₗ[ℂ] DolbeaultCohomology J 1 0 := q.toLinearMap
  have hf : Function.Surjective f := q.surjective
  exact FiniteDimensional.of_surjective (V:=↥U) f hf

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

/-- The actual finite degree-one Dolbeault Hodge numbers are equal. -/
theorem nativeDolbeaultOneZero_finrank_eq_zeroOne
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form) (ha : PositiveAtlas b₄ M) :
    Module.finrank ℂ (DolbeaultCohomology J 1 0) = Module.finrank ℂ (DolbeaultCohomology J 0 1) := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
  let X := nativeComplexHarmonicOneZero J g.metric ha hm
  let Y := nativeComplexHarmonicZeroOne J g.metric ha hm
  let qX := nativeComplexHarmonicOneZero_equiv_Dolbeault w g J hJ hg ho ha
  let qY := nativeComplexHarmonicZeroOne_equiv_Dolbeault w g J hJ hg ha ho
  have hX : Module.finrank ℂ X = Module.finrank ℂ (DolbeaultCohomology J 1 0) := qX.finrank_eq
  have hY : Module.finrank ℂ Y = Module.finrank ℂ (DolbeaultCohomology J 0 1) := qY.finrank_eq
  have hr : Module.finrank ℝ X = Module.finrank ℝ Y :=
    (nativeHarmonicOneZeroConjRealEquiv J g.metric ha hm).finrank_eq
  letI : Module.Free ℂ X := Module.Free.of_divisionRing (K:=ℂ) (V:=↥X)
  letI : Module.Free ℂ Y := Module.Free.of_divisionRing (K:=ℂ) (V:=↥Y)
  have hc : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  have hx := Module.finrank_mul_finrank ℝ ℂ X
  have hy := Module.finrank_mul_finrank ℝ ℂ Y
  rw [hc] at hx hy
  omega

/-- Both Hodge numbers give half the *smooth real de Rham* b₁ in this scope. -/
theorem nativeDolbeaultOneZero_double_finrank_eq_deRhamOne
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form) (ha : PositiveAtlas b₄ M) :
    2 * Module.finrank ℂ (DolbeaultCohomology J 1 0) =
      Module.finrank ℝ (DeRhamCohomology V₄ M (univ : Set M) 1) := by
  rw [nativeDolbeaultOneZero_finrank_eq_zeroOne w g J hJ hg ho ha]
  exact nativeDolbeaultZeroOne_double_finrank_eq_deRhamOne w g J hJ hg ho ha

end Four
end CannasHarness.Smooth.Ch17NativeDolbeaultOneHodgeNumbers
