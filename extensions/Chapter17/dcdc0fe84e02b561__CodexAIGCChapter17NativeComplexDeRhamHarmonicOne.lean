import CannasHarness.CodexAIGCChapter17NativeComplexDeRhamOneKernelRange
import CannasHarness.CodexAIGCChapter17NativeHistoricalScalarOperatorBridge

/-! Actual complex de Rham H¹ on the established compact connected four-model
is canonically represented by pairs of ordinary real harmonic one-forms.
No almost-complex structure is used for this comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch17NativeComplexDeRhamHarmonic
open Ch17DolbeaultCoefficients Ch17NativeDolbeaultKernelRange Ch17NativeDolbeaultSquareZero
  Ch17NativeComplexDeRhamKernelRange Ch17NativeDeRhamOneFinite Ch17NativeHarmonicOneFinite
  Ch17HodgeOverlap Ch17NativeHistoricalScalarOperatorBridge Ch17NativeScalarPoissonEnergy
  Ch17EuclideanStokes Ch17VariableHodgeStar Ch17TopFormLinearity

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
  rw [Complex.mul_im]

end Coefficients

section ClassAlgebra
variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

private abbrev rawQuotient {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : Submodule ℂ V) := V ⧸ P

private def quotientEquivOf (P : Submodule ℂ V) (I : U →ₗ[ℂ] V)
    (hzero : ∀ a : U, I a ∈ P → a=0) (hrep : ∀ a : V, ∃ b : U, I b-a ∈ P) :
    U ≃ₗ[ℂ] rawQuotient P := by
  let L := P.mkQ.comp I
  apply LinearEquiv.ofBijective L
  constructor
  · intro a b h
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub]
    exact (Submodule.quotientRel_def P).mp (Quotient.exact h)
  · intro q
    induction q using Quotient.inductionOn with
    | h a =>
      obtain ⟨b,hb⟩ := hrep a
      exact ⟨b,Quotient.sound ((Submodule.quotientRel_def P).mpr hb)⟩

end ClassAlgebra

section Four
local notation "V₄" => L2Coordinates 3
local notation "b₄" => l2Frame 3
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold 𝓘(ℝ,V₄) ∞ M]

/-- The native complex harmonic space, with independent ordinary real
harmonic coefficient forms. This is not a span or an abstract placeholder. -/
def nativeComplexHarmonicOne (g : RiemannianMetric V₄ M) (ha : PositiveAtlas b₄ M)
    (hm : MetricCoefficientsSmooth b₄ g) : Submodule ℂ (ComplexForm V₄ M 1) where
  carrier := {A | A.IsSmooth ∧ complexFormReal A ∈ nativeHarmonicOneSubmodule b₄ g ha hm ∧
    complexFormImag A ∈ nativeHarmonicOneSubmodule b₄ g ha hm}
  zero_mem' := by
    refine ⟨nativeComplexForm_zero_smooth,?_,?_⟩
    · rw [show complexFormReal (0 : ComplexForm V₄ M 1) = 0 from coordinate_zero Complex.reCLM]
      exact (nativeHarmonicOneSubmodule b₄ g ha hm).zero_mem
    · rw [show complexFormImag (0 : ComplexForm V₄ M 1) = 0 from coordinate_zero Complex.imCLM]
      exact (nativeHarmonicOneSubmodule b₄ g ha hm).zero_mem
  add_mem' := by
    rintro A B ⟨hA,hRA,hIA⟩ ⟨hB,hRB,hIB⟩
    let H := nativeHarmonicOneSubmodule b₄ g ha hm
    refine ⟨nativeComplexForm_add_smooth A B hA hB,?_,?_⟩
    · change complexFormCoordinate Complex.reCLM (A+B) ∈ H
      rw [coordinate_add]
      exact H.add_mem hRA hRB
    · change complexFormCoordinate Complex.imCLM (A+B) ∈ H
      rw [coordinate_add]
      exact H.add_mem hIA hIB
  smul_mem' := by
    rintro c A ⟨hA,hR,hI⟩
    let H := nativeHarmonicOneSubmodule b₄ g ha hm
    refine ⟨nativeComplexForm_smul_smooth c A hA,?_,?_⟩
    · exact (real_smul c A).symm ▸ H.sub_mem (H.smul_mem c.re hR) (H.smul_mem c.im hI)
    · exact (imag_smul c A).symm ▸ H.add_mem (H.smul_mem c.re hI) (H.smul_mem c.im hR)

/-- The underlying real coefficient decomposition is independent of a
complex structure on the manifold. -/
def nativeComplexHarmonicOne_coefficients (g : RiemannianMetric V₄ M) (ha : PositiveAtlas b₄ M)
    (hm : MetricCoefficientsSmooth b₄ g) :
    nativeComplexHarmonicOne g ha hm ≃ₗ[ℝ]
      (nativeHarmonicOneSubmodule b₄ g ha hm × nativeHarmonicOneSubmodule b₄ g ha hm) where
  toFun A := (⟨complexFormReal A.val,A.property.2.1⟩,⟨complexFormImag A.val,A.property.2.2⟩)
  invFun A := ⟨complexFormOfRealPair A.1.val A.2.val,
    complexFormOfRealPair_smooth _ _ A.1.property.1 A.2.property.1,
    (complexFormReal_ofRealPair A.1.val A.2.val).symm ▸ A.1.property,
    (complexFormImag_ofRealPair A.1.val A.2.val).symm ▸ A.2.property⟩
  left_inv A := Subtype.ext (complexFormOfRealPair_real_imag A.val)
  right_inv A := Prod.ext (Subtype.ext (complexFormReal_ofRealPair _ _))
    (Subtype.ext (complexFormImag_ofRealPair _ _))
  map_add' A B := Prod.ext (Subtype.ext (coordinate_add Complex.reCLM A.val B.val))
    (Subtype.ext (coordinate_add Complex.imCLM A.val B.val))
  map_smul' c A := by
    apply Prod.ext
    · apply Subtype.ext
      funext p
      apply ContinuousAlternatingMap.ext
      intro v
      change (c • A.val p v).re = c • (A.val p v).re
      exact Complex.smul_re _ _
    · apply Subtype.ext
      funext p
      apply ContinuousAlternatingMap.ext
      intro v
      change (c • A.val p v).im = c • (A.val p v).im
      exact Complex.smul_im _ _

private abbrev Cy (M : Type*) [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold 𝓘(ℝ,V₄) ∞ M] :=
  complexDeRhamCocycles (E:=V₄) (M:=M) 1
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold 𝓘(ℝ,V₄) ∞ M] :=
  (complexDeRhamBoundaries (E:=V₄) (M:=M) 1).comap (Cy M).subtype

/-- This concrete quotient is definitionally the original complex de Rham H¹. -/
abbrev nativeComplexDeRhamOneQuotientType (M : Type*) [TopologicalSpace M]
    [ChartedSpace V₄ M] [IsManifold 𝓘(ℝ,V₄) ∞ M] :=
  @rawQuotient ↥(Cy M) (Cy M).addCommGroup (Cy M).module (Bd M)

theorem nativeComplexDeRhamOne_literal_quotient_carrier :
    nativeComplexDeRhamOneQuotientType M = ComplexDeRhamCohomology (E:=V₄) (M:=M) 1 := rfl

/-- Actual harmonic forms are smooth closed complex forms. -/
def nativeComplexHarmonicOneCyclesInclusion
    (g : RiemannianMetric V₄ M) (ha : PositiveAtlas b₄ M) (hm : MetricCoefficientsSmooth b₄ g) :
    nativeComplexHarmonicOne g ha hm →ₗ[ℂ] Cy M where
  toFun A := ⟨A.val,(mem_nativeComplexDeRhamCocycles 1 _).mpr
    ⟨A.property.1,(nativeComplexDeRham_closed_iff_coefficients_closed A.val A.property.1).mpr
      ⟨A.property.2.1.2.1,A.property.2.2.2.1⟩⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable [T2Space M] [CompactSpace M]

private theorem harmonic_exact_real_eq_zero (g : RiemannianMetric V₄ M) (ha : PositiveAtlas b₄ M)
    (hm : MetricCoefficientsSmooth b₄ g) (A : nativeHarmonicOneSubmodule b₄ g ha hm)
    (f : Form V₄ M 0) (hs : f.IsSmooth) (hf : f.exteriorDerivative=A.val) : A.val=0 := by
  let Z := nativeHarmonicOneClosedInclusion b₄ g ha hm A
  have hr : Z ∈ nativeExactOneInClosed M :=
    (mem_nativeExactOneInClosed Z).mpr ⟨f,hs,hf⟩
  have hz : nativeHarmonicOneClass b₄ g ha hm A = 0 := (nativeDeRhamOneClass_eq_zero_iff Z).mpr hr
  have h : A = 0 := (nativeHarmonicOneClass_injective b₄ g ha hm) (hz.trans (map_zero _).symm)
  exact congrArg Subtype.val h

theorem nativeComplexHarmonicOne_exact_eq_zero (g : RiemannianMetric V₄ M)
    (ha : PositiveAtlas b₄ M) (hm : MetricCoefficientsSmooth b₄ g)
    (A : nativeComplexHarmonicOne g ha hm)
    (hA : A.val ∈ complexDeRhamBoundaries 1) : A = 0 := by
  obtain ⟨f,hs,hf⟩ := (mem_nativeComplexDeRhamBoundaries 0 A.val).mp hA
  apply Subtype.ext
  apply nativeComplexForm_eq_of_coefficients
  · have h := (complexFormCoordinate_exteriorDerivative Complex.reCLM f hs).symm
    rw [hf] at h
    exact (harmonic_exact_real_eq_zero g ha hm ⟨_,A.property.2.1⟩
      (complexFormReal f) (complexFormCoordinate_smooth _ _ hs) h).trans
      (coordinate_zero Complex.reCLM).symm
  · have h := (complexFormCoordinate_exteriorDerivative Complex.imCLM f hs).symm
    rw [hf] at h
    exact (harmonic_exact_real_eq_zero g ha hm ⟨_,A.property.2.2⟩
      (complexFormImag f) (complexFormCoordinate_smooth _ _ hs) h).trans
      (coordinate_zero Complex.imCLM).symm

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

private theorem real_representative (G : NativeScalarEnergyData M) (A : nativeClosedOne M) :
    ∃ h : nativeHarmonicOneSubmodule b₄ G.metric G.positiveAtlas G.metricSmooth,
      ∃ f : SmoothForms (E:=V₄) (M:=M) 0, f.val.exteriorDerivative=h.val-A.val := by
  obtain ⟨h,hh⟩ := nativeHistoricalHarmonicOneClass_surjective G (nativeDeRhamOneClass A)
  let Z := nativeHarmonicOneClosedInclusion b₄ G.metric G.positiveAtlas G.metricSmooth h
  have hz : nativeDeRhamOneClass Z = nativeDeRhamOneClass A := hh
  have hzero : nativeDeRhamOneClass (Z-A) = 0 :=
    (map_sub nativeDeRhamOneClass Z A).trans (sub_eq_zero.mpr hz)
  obtain ⟨f,hs,hf⟩ := (mem_nativeExactOneInClosed (Z-A)).mp
    ((nativeDeRhamOneClass_eq_zero_iff (Z-A)).mp hzero)
  exact ⟨h,⟨f,hs⟩,hf⟩

/-- Every original complex cocycle is corrected to an actual harmonic
representative by a genuine smooth exact complex form. -/
theorem nativeComplexDeRhamOne_hasHarmonicRepresentative (G : NativeScalarEnergyData M) (A : Cy M) :
    ∃ h : nativeComplexHarmonicOne G.metric G.positiveAtlas G.metricSmooth,
      h.val-A.val ∈ complexDeRhamBoundaries 1 := by
  obtain ⟨hs,hd⟩ := (mem_nativeComplexDeRhamCocycles 1 A.val).mp A.property
  obtain ⟨hCr,hCi⟩ := (nativeComplexDeRham_closed_iff_coefficients_closed A.val hs).mp hd
  obtain ⟨R,fr,hr⟩ := real_representative G
    ⟨complexFormReal A.val,complexFormCoordinate_smooth _ _ hs,hCr⟩
  obtain ⟨I,fi,hi⟩ := real_representative G
    ⟨complexFormImag A.val,complexFormCoordinate_smooth _ _ hs,hCi⟩
  let h := (nativeComplexHarmonicOne_coefficients G.metric G.positiveAtlas G.metricSmooth).symm (R,I)
  let f := complexFormOfRealPair fr.val fi.val
  refine ⟨h,(mem_nativeComplexDeRhamBoundaries 0 _).mpr
    ⟨f,complexFormOfRealPair_smooth _ _ fr.property fi.property,?_⟩⟩
  rw [show f.exteriorDerivative = complexFormOfRealPair fr.val.exteriorDerivative fi.val.exteriorDerivative
    from nativeComplexD_of_real_pair _ _ fr.property fi.property,hr,hi]
  apply nativeComplexForm_eq_of_coefficients
  · rw [complexFormReal_ofRealPair]
    change _ = complexFormCoordinate Complex.reCLM (h.val - A.val)
    rw [complexFormCoordinate_sub]
    change R.val-complexFormReal A.val =
      complexFormReal (complexFormOfRealPair R.val I.val)-complexFormReal A.val
    rw [complexFormReal_ofRealPair]
  · rw [complexFormImag_ofRealPair]
    change _ = complexFormCoordinate Complex.imCLM (h.val - A.val)
    rw [complexFormCoordinate_sub]
    change I.val-complexFormImag A.val =
      complexFormImag (complexFormOfRealPair R.val I.val)-complexFormImag A.val
    rw [complexFormImag_ofRealPair]

set_option backward.isDefEq.respectTransparency true

/-- Canonical class equivalence on the literal original complex de Rham H¹. -/
def nativeComplexHarmonicOne_equiv_complexDeRhamOne (G : NativeScalarEnergyData M) :
    nativeComplexHarmonicOne G.metric G.positiveAtlas G.metricSmooth ≃ₗ[ℂ]
      nativeComplexDeRhamOneQuotientType M := by
  let H := nativeComplexHarmonicOne G.metric G.positiveAtlas G.metricSmooth
  let I : H →ₗ[ℂ] Cy M := nativeComplexHarmonicOneCyclesInclusion G.metric G.positiveAtlas G.metricSmooth
  let P : Submodule ℂ ↥(Cy M) := Bd M
  have hzero (A : H) (hA : I A ∈ P) : A=0 :=
    nativeComplexHarmonicOne_exact_eq_zero G.metric G.positiveAtlas G.metricSmooth A hA
  have hrep (A : Cy M) : ∃ b : H, I b - A ∈ P :=
    nativeComplexDeRhamOne_hasHarmonicRepresentative G A
  exact @quotientEquivOf ↥H ↥(Cy M) H.addCommGroup H.module (Cy M).addCommGroup
    (Cy M).module P I hzero hrep

end Four
end CannasHarness.Smooth.Ch17NativeComplexDeRhamHarmonic
