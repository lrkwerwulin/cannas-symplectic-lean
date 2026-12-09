import CannasHarness.CodexAIGCChapter17NativeDolbeaultHarmonicZeroOne
import CannasHarness.CodexAIGCChapter17NativeDolbeaultOneKernelRange

/-! Actual complex-linear harmonic comparison with the existing degree
(0,1) Dolbeault quotient in the compact connected positive Kähler four-model.
The source's coefficient forms are members of the genuine native real
harmonic submodules. No Hodge-number or general bidegree claim. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch17NativeDolbeaultHarmonicQuotientOne
open Ch17DolbeaultCoefficients Ch17NativeDolbeaultKernelRange Ch17NativeDolbeaultSquareZero
  Ch17NativeDolbeaultHarmonicOne Ch17DolbeaultScalarCorrection Ch17KahlerSurfaceAlgebra
  Ch17HodgeOverlap Ch17VariableHodgeStar Ch17EuclideanStokes Ch17NativeHarmonicOneFinite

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

section QuotientAlgebra
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem coefficientQuotientRel_iff_sub (P : Submodule ℂ V) (a b : V) :
    P.quotientRel a b ↔ a-b ∈ P := Submodule.quotientRel_def P

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

private theorem quotientClassOf_injective (P : Submodule ℂ V) (I : U →ₗ[ℂ] V)
    (hzero : ∀ a : U, I a ∈ P → a = 0) :
    Function.Injective (fun a : U => (Quotient.mk'' (I a) : Quotient P.quotientRel)) := by
  intro a b h
  have he : I a - I b ∈ P :=
    (coefficientQuotientRel_iff_sub P (I a) (I b)).mp (Quotient.exact h)
  exact sub_eq_zero.mp (hzero (a-b) (by rw [map_sub]; exact he))

private theorem quotientClassOf_surjective (P : Submodule ℂ V) (I : U →ₗ[ℂ] V)
    (hrep : ∀ a : V, ∃ b : U, I b - a ∈ P) :
    Function.Surjective (fun a : U => (Quotient.mk'' (I a) : Quotient P.quotientRel)) := by
  intro q
  induction q using Quotient.inductionOn with
  | h a =>
    obtain ⟨b,hb⟩ := hrep a
    exact ⟨b,Quotient.sound ((coefficientQuotientRel_iff_sub P (I b) a).mpr hb)⟩

private abbrev rawQuotientType (P : Submodule ℂ V) := V ⧸ P

private def quotientClassMapOf (P : Submodule ℂ V) (I : U →ₗ[ℂ] V) :
    U →ₗ[ℂ] rawQuotientType P where
  toFun a := Quotient.mk'' (I a)
  map_add' a b := by
    change (Quotient.mk'' (I (a+b)) : Quotient P.quotientRel) = Quotient.mk'' (I a + I b)
    exact congrArg Quotient.mk'' (map_add I a b)
  map_smul' c a := by
    change (Quotient.mk'' (I (c • a)) : Quotient P.quotientRel) = Quotient.mk'' (c • I a)
    exact congrArg Quotient.mk'' (map_smul I c a)

private def quotientClassEquivOf (P : Submodule ℂ V) (I : U →ₗ[ℂ] V)
    (hzero : ∀ a : U, I a ∈ P → a = 0)
    (hrep : ∀ a : V, ∃ b : U, I b - a ∈ P) :
    U ≃ₗ[ℂ] rawQuotientType P :=
  LinearEquiv.ofBijective (quotientClassMapOf P I)
    ⟨quotientClassOf_injective P I hzero,quotientClassOf_surjective P I hrep⟩

end QuotientAlgebra

section Four
local notation "V₄" => L2Coordinates 3
local notation "b₄" => l2Frame 3
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold 𝓘(ℝ,V₄) ∞ M]

/-- Ordinary de Rham harmonic complex forms of pure type (0,1),
with both coefficient forms in the already checked real harmonic space. -/
def nativeComplexHarmonicZeroOne (J : AlmostComplexStructure V₄ M) (g : RiemannianMetric V₄ M)
    (ha : PositiveAtlas b₄ M) (hm : MetricCoefficientsSmooth b₄ g) :
    Submodule ℂ (ComplexForm V₄ M 1) where
  carrier := {A | A.IsSmooth ∧ A.HasBidegree J 0 1 ∧
    complexFormReal A ∈ nativeHarmonicOneSubmodule b₄ g ha hm ∧
    complexFormImag A ∈ nativeHarmonicOneSubmodule b₄ g ha hm}
  zero_mem' := by
    have hr : complexFormReal (0 : ComplexForm V₄ M 1) = 0 := coordinate_zero Complex.reCLM
    have hi : complexFormImag (0 : ComplexForm V₄ M 1) = 0 := coordinate_zero Complex.imCLM
    exact ⟨nativeComplexForm_zero_smooth,nativeComplexHasBidegree_zero J 0 1 rfl,
      hr.symm ▸ (nativeHarmonicOneSubmodule b₄ g ha hm).zero_mem,
      hi.symm ▸ (nativeHarmonicOneSubmodule b₄ g ha hm).zero_mem⟩
  add_mem' := by
    rintro A B ⟨hA,hTA,hRA,hIA⟩ ⟨hB,hTB,hRB,hIB⟩
    have hr : complexFormReal (A+B) = complexFormReal A + complexFormReal B :=
      coordinate_add Complex.reCLM A B
    have hi : complexFormImag (A+B) = complexFormImag A + complexFormImag B :=
      coordinate_add Complex.imCLM A B
    exact ⟨nativeComplexForm_add_smooth A B hA hB,nativeComplexHasBidegree_add J 0 1 A B hTA hTB,
      hr.symm ▸ (nativeHarmonicOneSubmodule b₄ g ha hm).add_mem hRA hRB,
      hi.symm ▸ (nativeHarmonicOneSubmodule b₄ g ha hm).add_mem hIA hIB⟩
  smul_mem' := by
    rintro c A ⟨hA,hT,hR,hI⟩
    let H := nativeHarmonicOneSubmodule b₄ g ha hm
    refine ⟨nativeComplexForm_smul_smooth c A hA,nativeComplexHasBidegree_smul J 0 1 c A hT,?_,?_⟩
    · exact (real_smul c A).symm ▸ H.sub_mem (H.smul_mem c.re hR) (H.smul_mem c.im hI)
    · exact (imag_smul c A).symm ▸ H.add_mem (H.smul_mem c.re hI) (H.smul_mem c.im hR)

theorem nativeComplexHarmonicZeroOne_deRhamClosed (J : AlmostComplexStructure V₄ M)
    (g : RiemannianMetric V₄ M) (ha : PositiveAtlas b₄ M) (hm : MetricCoefficientsSmooth b₄ g)
    (A : nativeComplexHarmonicZeroOne J g ha hm) : A.val.exteriorDerivative = 0 := by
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

theorem nativeComplexHarmonicZeroOne_le_DolbeaultCocycles
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (g : RiemannianMetric V₄ M)
    (ha : PositiveAtlas b₄ M) (hm : MetricCoefficientsSmooth b₄ g) :
    nativeComplexHarmonicZeroOne J g ha hm ≤ dolbeaultCocycles J 0 1 := by
  intro A hA
  refine (mem_nativeProjectDolbeaultCocycles_zeroOne J hJ A).mpr ⟨hA.1,hA.2.1,?_⟩
  change A.exteriorDerivative.IsComponent J (0 : Fin 3) 0
  rw [nativeComplexHarmonicZeroOne_deRhamClosed J g ha hm ⟨A,hA⟩]
  exact nativeComplexComponent_zero J (0 : Fin 3)

private abbrev Cy (J : AlmostComplexStructure V₄ M) := dolbeaultCocycles J 0 1
private abbrev Bd (J : AlmostComplexStructure V₄ M) :=
  (dolbeaultBoundaries J 0 1).comap (Cy J).subtype

/-- Inclusion of actual harmonic pure forms into the project cocycles. -/
def nativeComplexHarmonicZeroOneCyclesInclusion
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (g : RiemannianMetric V₄ M)
    (ha : PositiveAtlas b₄ M) (hm : MetricCoefficientsSmooth b₄ g) :
    nativeComplexHarmonicZeroOne J g ha hm →ₗ[ℂ] Cy J where
  toFun A := ⟨A.val,nativeComplexHarmonicZeroOne_le_DolbeaultCocycles J hJ g ha hm A.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- The canonical actual class map to the existing native quotient. -/
def nativeComplexHarmonicZeroOneClass
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (g : RiemannianMetric V₄ M)
    (ha : PositiveAtlas b₄ M) (hm : MetricCoefficientsSmooth b₄ g) :
    nativeComplexHarmonicZeroOne J g ha hm →ₗ[ℂ] DolbeaultCohomology J 0 1 := by
  let H := nativeComplexHarmonicZeroOne J g ha hm
  let Z : H →ₗ[ℂ] Cy J := nativeComplexHarmonicZeroOneCyclesInclusion J hJ g ha hm
  let Q (a : Cy J) : DolbeaultCohomology J 0 1 := Quotient.mk'' a
  refine { toFun := fun A => Q (Z A), map_add' := ?_, map_smul' := ?_ }
  · intro A B
    change Q (Z (A+B)) = Q (Z A + Z B)
    exact congrArg Q (map_add Z A B)
  · intro c A
    change Q (Z (c • A)) = Q (c • Z A)
    exact congrArg Q (map_smul Z c A)

variable [T2Space M] [CompactSpace M]

set_option backward.isDefEq.respectTransparency true

theorem nativeHarmonicZeroOne_boundary_eq_zero
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hg : IsCompatibleTriple w g J)
    (ha : PositiveAtlas b₄ M) (ho : HasSymplecticTangentOrientationFour b₄ w.form)
    (A : nativeComplexHarmonicZeroOne J g.metric ha (kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg))
    (hA : A.val ∈ dolbeaultBoundaries J 0 1) : A = 0 := by
  rw [nativeDolbeaultBoundaries_zeroOne_eq_range] at hA
  obtain ⟨f,hf⟩ := hA
  have hb : IsDelBar (r:=0) (s:=0) J f.val A.val := hf ▸ nativeDelBarZeroLinear_spec J f
  have hr : manifoldMetricCodifferential b₄ (by decide : 1≤4) g.metric (complexFormReal A.val) = 0 :=
    A.property.2.2.1.2.2
  have hi : manifoldMetricCodifferential b₄ (by decide : 1≤4) g.metric (complexFormImag A.val) = 0 :=
    A.property.2.2.2.2.2
  apply Subtype.ext
  exact nativeDolbeaultOne_coclosed_boundary_eq_zero w g J hg ho ha f.val f.property A.val hb hr hi

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

theorem nativeZeroOneCocycle_sub_harmonic_mem_boundaries
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ha : PositiveAtlas b₄ M) (ho : HasSymplecticTangentOrientationFour b₄ w.form)
    (a : Cy J) :
    let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
    ∃ b : nativeComplexHarmonicZeroOne J g.metric ha hm,
      b.val - a.val ∈ dolbeaultBoundaries J 0 1 := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
  let H := nativeComplexHarmonicZeroOne J g.metric ha hm
  obtain ⟨hA,hT,hC⟩ := (mem_nativeProjectDolbeaultCocycles_zeroOne J hJ a.val).mp a.property
  obtain ⟨f,B,hf,hB,hS,hT',_,hR,hI⟩ :=
    nativeDolbeaultClosedZeroOne_hasHarmonicRepresentative w g J hJ hg ho ha a.val hA hT hC
  let b : H := ⟨a.val-B,hS,hT',hR,hI⟩
  have he : B ∈ dolbeaultBoundaries J 0 1 := by
    rw [nativeDolbeaultBoundaries_zeroOne_eq_range]
    exact ⟨⟨f,hf⟩,((Ch17DolbeaultOneProjection.isDelBar_zero_iff_projectZeroOne J f B).mp hB).symm⟩
  refine ⟨b,?_⟩
  change a.val - B - a.val ∈ dolbeaultBoundaries J 0 1
  rw [show a.val - B - a.val = -B by abel]
  exact (dolbeaultBoundaries J 0 1).neg_mem he

abbrev nativeDolbeaultZeroOneQuotientType (J : AlmostComplexStructure V₄ M) :=
  @rawQuotientType ↥(Cy J) (Cy J).addCommGroup (Cy J).module (Bd J)

/-- This explicit quotient carrier is literally the existing project
Dolbeault cohomology, with no mathematical transport or new quotient. -/
theorem nativeDolbeaultZeroOne_literal_quotient_carrier (J : AlmostComplexStructure V₄ M) :
    nativeDolbeaultZeroOneQuotientType J = DolbeaultCohomology J 0 1 :=
  rfl

set_option maxHeartbeats 1000000 in
/-- Canonical complex-linear equivalence to the literal pre-existing
Dolbeault cohomology quotient (0,1), by its actual smooth kernel and range. -/
def nativeComplexHarmonicZeroOne_equiv_Dolbeault
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ha : PositiveAtlas b₄ M) (ho : HasSymplecticTangentOrientationFour b₄ w.form) :
    let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
    nativeComplexHarmonicZeroOne J g.metric ha hm ≃ₗ[ℂ] nativeDolbeaultZeroOneQuotientType J := by
  let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
  let H := nativeComplexHarmonicZeroOne J g.metric ha hm
  let I : H →ₗ[ℂ] Cy J := nativeComplexHarmonicZeroOneCyclesInclusion J hJ g.metric ha hm
  let D : Submodule ℂ ↥(Cy J) := Bd J
  have hz (a : H) (hA : I a ∈ D) : a = 0 := by
    have hb : a.val ∈ dolbeaultBoundaries J 0 1 := hA
    exact nativeHarmonicZeroOne_boundary_eq_zero w g J hg ha ho a hb
  have hrep (a : Cy J) : ∃ b : H, I b - a ∈ D := by
    obtain ⟨b,hb⟩ := nativeZeroOneCocycle_sub_harmonic_mem_boundaries w g J hJ hg ha ho a
    exact ⟨b,hb⟩
  exact @quotientClassEquivOf ↥(Cy J) (Cy J).addCommGroup (Cy J).module
    ↥H H.addCommGroup H.module D I hz hrep

end Four
end CannasHarness.Smooth.Ch17NativeDolbeaultHarmonicQuotientOne
