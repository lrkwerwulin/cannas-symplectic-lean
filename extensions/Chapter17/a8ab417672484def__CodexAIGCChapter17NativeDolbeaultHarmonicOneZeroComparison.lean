import CannasHarness.CodexAIGCChapter17NativeDolbeaultHolomorphicOneClosure
import Mathlib.Algebra.Module.Submodule.Equiv

/-! The literal H^{1,0} of the native Dolbeault complex is canonically
the complex space of ordinary harmonic pure type (1,0) forms. The
actual cycle span is identified and its old boundary subspace is zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch17NativeDolbeaultHarmonicOneZeroComparison
open Ch17EuclideanStokes Ch17HodgeOverlap Ch17VariableHodgeStar Ch17NativeHarmonicOneFinite
  Ch17KahlerSurfaceAlgebra Ch17NativeDolbeaultHolomorphicOneClosure Ch17DolbeaultCoefficients
  Ch17NativeDolbeaultKernelRange Ch17NativeDolbeaultSquareZero

section Coefficients
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {k : ℕ}

private theorem coordinate_zero (L : ℂ →L[ℝ] ℝ) :
    complexFormCoordinate L (0 : ComplexForm E M k) = 0 := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  exact map_zero L

private theorem coordinate_add (L : ℂ →L[ℝ] ℝ) (A B : ComplexForm E M k) :
    complexFormCoordinate L (A+B) = complexFormCoordinate L A + complexFormCoordinate L B := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  exact map_add L (A p v) (B p v)

private theorem real_smul (c : ℂ) (A : ComplexForm E M k) :
    complexFormReal (c • A) = c.re • complexFormReal A - c.im • complexFormImag A := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change (c*A p v).re = c.re*(A p v).re - c.im*(A p v).im
  exact Complex.mul_re _ _

private theorem imag_smul (c : ℂ) (A : ComplexForm E M k) :
    complexFormImag (c • A) = c.re • complexFormImag A + c.im • complexFormReal A := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change (c*A p v).im = c.re*(A p v).im + c.im*(A p v).re
  exact Complex.mul_im _ _

end Coefficients

section QuotientAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private abbrev literalQuotient (P : Submodule ℂ V) := V ⧸ P

private def quotientZeroClassEquiv (P : Submodule ℂ V) (hp : P = ⊥) :
    V ≃ₗ[ℂ] literalQuotient P := (P.quotEquivOfEqBot hp).symm

end QuotientAlgebra

section Four
local notation "V₄" => L2Coordinates 3
local notation "b₄" => l2Frame 3
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold 𝓘(ℝ,V₄) ∞ M]

/-- Smooth ordinary harmonic complex one-forms of actual type (1,0). -/
def nativeComplexHarmonicOneZero (J : AlmostComplexStructure V₄ M) (g : RiemannianMetric V₄ M)
    (ha : PositiveAtlas b₄ M) (hm : MetricCoefficientsSmooth b₄ g) :
    Submodule ℂ (ComplexForm V₄ M 1) where
  carrier := {A | A.IsSmooth ∧ A.HasBidegree J 1 0 ∧
    complexFormReal A ∈ nativeHarmonicOneSubmodule b₄ g ha hm ∧
    complexFormImag A ∈ nativeHarmonicOneSubmodule b₄ g ha hm}
  zero_mem' := by
    have hr : complexFormReal (0 : ComplexForm V₄ M 1) = 0 := coordinate_zero Complex.reCLM
    have hi : complexFormImag (0 : ComplexForm V₄ M 1) = 0 := coordinate_zero Complex.imCLM
    exact ⟨nativeComplexForm_zero_smooth,nativeComplexHasBidegree_zero J 1 0 rfl,
      hr.symm ▸ (nativeHarmonicOneSubmodule b₄ g ha hm).zero_mem,
      hi.symm ▸ (nativeHarmonicOneSubmodule b₄ g ha hm).zero_mem⟩
  add_mem' := by
    rintro A B ⟨hA,hTA,hRA,hIA⟩ ⟨hB,hTB,hRB,hIB⟩
    have hr : complexFormReal (A+B) = complexFormReal A + complexFormReal B :=
      coordinate_add Complex.reCLM A B
    have hi : complexFormImag (A+B) = complexFormImag A + complexFormImag B :=
      coordinate_add Complex.imCLM A B
    exact ⟨nativeComplexForm_add_smooth A B hA hB,nativeComplexHasBidegree_add J 1 0 A B hTA hTB,
      hr.symm ▸ (nativeHarmonicOneSubmodule b₄ g ha hm).add_mem hRA hRB,
      hi.symm ▸ (nativeHarmonicOneSubmodule b₄ g ha hm).add_mem hIA hIB⟩
  smul_mem' := by
    rintro c A ⟨hA,hT,hR,hI⟩
    let H := nativeHarmonicOneSubmodule b₄ g ha hm
    refine ⟨nativeComplexForm_smul_smooth c A hA,nativeComplexHasBidegree_smul J 1 0 c A hT,?_,?_⟩
    · exact (real_smul c A).symm ▸ H.sub_mem (H.smul_mem c.re hR) (H.smul_mem c.im hI)
    · exact (imag_smul c A).symm ▸ H.add_mem (H.smul_mem c.re hI) (H.smul_mem c.im hR)

theorem nativeComplexHarmonicOneZero_deRhamClosed (J : AlmostComplexStructure V₄ M)
    (g : RiemannianMetric V₄ M) (ha : PositiveAtlas b₄ M) (hm : MetricCoefficientsSmooth b₄ g)
    (A : nativeComplexHarmonicOneZero J g ha hm) : A.val.exteriorDerivative = 0 := by
  have hr : complexFormReal A.val.exteriorDerivative = 0 :=
    (complexFormCoordinate_exteriorDerivative Complex.reCLM A.val A.property.1).trans A.property.2.2.1.2.1
  have hi : complexFormImag A.val.exteriorDerivative = 0 :=
    (complexFormCoordinate_exteriorDerivative Complex.imCLM A.val A.property.1).trans A.property.2.2.2.2.1
  rw [← complexFormOfRealPair_real_imag A.val.exteriorDerivative,hr,hi]
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = 0
  simp

private abbrev Cy (J : AlmostComplexStructure V₄ M) := dolbeaultCocycles J 1 0
private abbrev Bd (J : AlmostComplexStructure V₄ M) :=
  (dolbeaultBoundaries J 1 0).comap (Cy J).subtype

theorem nativeDolbeaultOneZero_inside_boundaries_eq_bot (J : AlmostComplexStructure V₄ M) :
    Bd J = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  have h₀ : a.val ∈ (⊥ : Submodule ℂ (ComplexForm V₄ M 1)) := ha
  exact (Submodule.mem_bot ℂ).mpr (Subtype.ext ((Submodule.mem_bot ℂ).mp h₀))

/-- Explicit quotient carrier, with the genuine cycle and boundary subtypes. -/
abbrev nativeDolbeaultOneZeroQuotientType (J : AlmostComplexStructure V₄ M) :=
  @literalQuotient ↥(Cy J) (Cy J).addCommGroup (Cy J).module (Bd J)

theorem nativeDolbeaultOneZero_literal_quotient_carrier (J : AlmostComplexStructure V₄ M) :
    nativeDolbeaultOneZeroQuotientType J = DolbeaultCohomology J 1 0 := rfl

variable [T2Space M] [CompactSpace M]

/-- Equality of the original cycle span to ordinary harmonic pure (1,0) forms.
One inclusion is the actual self-dual Stokes closure; the other is d=0. -/
theorem nativeDolbeaultCocycles_oneZero_eq_harmonic
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form) (ha : PositiveAtlas b₄ M) :
    let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
    Cy J = nativeComplexHarmonicOneZero J g.metric ha hm := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
  let H := nativeComplexHarmonicOneZero J g.metric ha hm
  change Submodule.span ℂ {A : ComplexForm V₄ M 1 | A.IsSmooth ∧
    A.HasBidegree J 1 0 ∧ IsDelBar (r:=1) (s:=0) J A 0} = H
  have hs : {A : ComplexForm V₄ M 1 | A.IsSmooth ∧
    A.HasBidegree J 1 0 ∧ IsDelBar (r:=1) (s:=0) J A 0} = (H : Set (ComplexForm V₄ M 1)) := by
    ext A
    constructor
    · rintro ⟨hA,hT,hC⟩
      obtain ⟨_,hR,hI⟩ := nativeDolbeaultClosedOneZero_harmonicCoefficients b₄ w g J hJ hg ho ha A hA hT hC
      exact ⟨hA,hT,hR,hI⟩
    · intro hA
      let a : H := ⟨A,hA⟩
      refine ⟨a.property.1,a.property.2.1,?_⟩
      change A.exteriorDerivative.IsComponent J (1 : Fin 3) 0
      have hd : A.exteriorDerivative = 0 := nativeComplexHarmonicOneZero_deRhamClosed J g.metric ha hm a
      rw [hd]
      exact nativeComplexComponent_zero J (1 : Fin 3)
  rw [hs,Submodule.span_eq]

/-- The canonical complex-linear class map is an equivalence to literal
Dolbeault H^{1,0}, identified via the actual zero boundary and equal cycles. -/
def nativeComplexHarmonicOneZero_equiv_Dolbeault
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form) (ha : PositiveAtlas b₄ M) :
    let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
    nativeComplexHarmonicOneZero J g.metric ha hm ≃ₗ[ℂ] nativeDolbeaultOneZeroQuotientType J := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
  let H := nativeComplexHarmonicOneZero J g.metric ha hm
  let e : H ≃ₗ[ℂ] Cy J :=
    LinearEquiv.ofEq H (Cy J) (nativeDolbeaultCocycles_oneZero_eq_harmonic w g J hJ hg ho ha).symm
  let q : Cy J ≃ₗ[ℂ] nativeDolbeaultOneZeroQuotientType J :=
    @quotientZeroClassEquiv ↥(Cy J) (Cy J).addCommGroup (Cy J).module (Bd J)
      (nativeDolbeaultOneZero_inside_boundaries_eq_bot J)
  exact e.trans q

end Four
end CannasHarness.Smooth.Ch17NativeDolbeaultHarmonicOneZeroComparison
