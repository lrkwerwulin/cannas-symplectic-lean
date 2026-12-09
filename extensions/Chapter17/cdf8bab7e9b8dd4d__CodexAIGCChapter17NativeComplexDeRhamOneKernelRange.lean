import CannasHarness.CodexAIGCChapter17NativeDolbeaultOneKernelRange

/-! Actual smooth complex de Rham differential and its literal kernel/range,
without Kähler, compactness or integrability assumptions. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch17NativeComplexDeRhamKernelRange
open Ch17DolbeaultCoefficients Ch17NativeDolbeaultKernelRange Ch17NativeDolbeaultSquareZero
  Ch15ChartNaturality

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual chartwise complex de Rham differential on the smooth subtype. -/
def nativeSmoothComplexD (k : ℕ) :
    nativeSmoothComplexForms (E:=E) (M:=M) k →ₗ[ℂ]
    nativeSmoothComplexForms (E:=E) (M:=M) (k+1) where
  toFun A := ⟨A.val.exteriorDerivative,exteriorDerivative_isSmooth A.val A.property⟩
  map_add' A B := Subtype.ext
    (nativeComplexExteriorDerivative_add A.val B.val A.property B.property)
  map_smul' c A := Subtype.ext (nativeComplexExteriorDerivative_smul c A.val)

theorem nativeSmoothComplexD_squared [FiniteDimensional ℝ E] (k : ℕ)
    (A : nativeSmoothComplexForms (E:=E) (M:=M) k) :
    nativeSmoothComplexD (k+1) (nativeSmoothComplexD k A) = 0 :=
  Subtype.ext (nativeComplexExteriorDerivative_squared A.val A.property)

/-- The existing cocycle span is exactly the smooth kernel mapped to the
original ambient space, not just a submodule containing the true cycles. -/
theorem nativeComplexDeRhamCocycles_eq_kernel (k : ℕ) :
    complexDeRhamCocycles (E:=E) (M:=M) k =
      (LinearMap.ker (nativeSmoothComplexD (E:=E) (M:=M) k)).map
        (nativeSmoothComplexForms (E:=E) (M:=M) k).subtype := by
  let S := nativeSmoothComplexForms (E:=E) (M:=M) k
  let D := nativeSmoothComplexD (E:=E) (M:=M) k
  let K := D.ker.map S.subtype
  have he : {A : ComplexForm E M k | A.IsSmooth ∧ A.exteriorDerivative = 0} =
      (K : Set (ComplexForm E M k)) := by
    ext A
    change (A.IsSmooth ∧ A.exteriorDerivative = 0) ↔ A ∈ K
    constructor
    · rintro ⟨hs,hD⟩
      exact ⟨⟨A,hs⟩,LinearMap.mem_ker.mpr (Subtype.ext hD),rfl⟩
    · rintro ⟨B,hB,rfl⟩
      have hB' : D B = 0 := LinearMap.mem_ker.mp hB
      exact ⟨B.property,congrArg Subtype.val hB'⟩
  change Submodule.span ℂ {A : ComplexForm E M k | A.IsSmooth ∧ A.exteriorDerivative = 0} = K
  rw [he,Submodule.span_eq]

theorem mem_nativeComplexDeRhamCocycles (k : ℕ) (A : ComplexForm E M k) :
    A ∈ complexDeRhamCocycles k ↔ A.IsSmooth ∧ A.exteriorDerivative = 0 := by
  rw [nativeComplexDeRhamCocycles_eq_kernel]
  constructor
  · rintro ⟨B,hB,rfl⟩
    have h : nativeSmoothComplexD k B = 0 := LinearMap.mem_ker.mp hB
    exact ⟨B.property,congrArg Subtype.val h⟩
  · rintro ⟨hs,hd⟩
    exact ⟨⟨A,hs⟩,LinearMap.mem_ker.mpr (Subtype.ext hd),rfl⟩

/-- The actual ambient version of the differential. -/
def nativeComplexDIntoAmbient (k : ℕ) :
    nativeSmoothComplexForms (E:=E) (M:=M) k →ₗ[ℂ] ComplexForm E M (k+1) :=
  (nativeSmoothComplexForms (E:=E) (M:=M) (k+1)).subtype.comp (nativeSmoothComplexD k)

/-- The existing boundary span is the literal range of the actual d. -/
theorem nativeComplexDeRhamBoundaries_eq_range (k : ℕ) :
    complexDeRhamBoundaries (E:=E) (M:=M) (k+1) =
      LinearMap.range (nativeComplexDIntoAmbient (E:=E) (M:=M) k) := by
  let B := LinearMap.range (nativeComplexDIntoAmbient (E:=E) (M:=M) k)
  have he : {A : ComplexForm E M (k+1) | ∃ f : ComplexForm E M k,
      f.IsSmooth ∧ A = f.exteriorDerivative} = (B : Set (ComplexForm E M (k+1))) := by
    ext A
    change (∃ f : ComplexForm E M k, f.IsSmooth ∧ A = f.exteriorDerivative) ↔ A ∈ B
    constructor
    · rintro ⟨f,hs,hf⟩
      exact ⟨⟨f,hs⟩,hf.symm⟩
    · rintro ⟨f,hf⟩
      exact ⟨f.val,f.property,hf.symm⟩
  change Submodule.span ℂ {A : ComplexForm E M (k+1) | ∃ f : ComplexForm E M k,
    f.IsSmooth ∧ A = f.exteriorDerivative} = B
  rw [he,Submodule.span_eq]

theorem mem_nativeComplexDeRhamBoundaries (k : ℕ) (A : ComplexForm E M (k+1)) :
    A ∈ complexDeRhamBoundaries (k+1) ↔
      ∃ f : ComplexForm E M k, f.IsSmooth ∧ f.exteriorDerivative = A := by
  rw [nativeComplexDeRhamBoundaries_eq_range]
  exact ⟨fun ⟨f,hf⟩ => ⟨f.val,f.property,hf⟩,fun ⟨f,hs,hf⟩ => ⟨⟨f,hs⟩,hf⟩⟩

theorem nativeComplexDeRhamBoundaries_le_cocycles [FiniteDimensional ℝ E] (k : ℕ) :
    complexDeRhamBoundaries (E:=E) (M:=M) (k+1) ≤
      complexDeRhamCocycles (E:=E) (M:=M) (k+1) := by
  intro A hA
  obtain ⟨f,hs,rfl⟩ := (mem_nativeComplexDeRhamBoundaries k A).mp hA
  exact (mem_nativeComplexDeRhamCocycles (k+1) _).mpr
    ⟨exteriorDerivative_isSmooth f hs,nativeComplexExteriorDerivative_squared f hs⟩

/-- A pair of coefficient equalities implies equality of actual forms. -/
theorem nativeComplexForm_eq_of_coefficients {k : ℕ} (A B : ComplexForm E M k)
    (hr : complexFormReal A = complexFormReal B)
    (hi : complexFormImag A = complexFormImag B) : A = B :=
  (complexFormOfRealPair_real_imag A).symm.trans
    ((congrArg₂ complexFormOfRealPair hr hi).trans (complexFormOfRealPair_real_imag B))

/-- Real/imaginary assembly commutes with the actual differential. -/
theorem nativeComplexD_of_real_pair [FiniteDimensional ℝ E] {k : ℕ} (A B : Form E M k)
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (complexFormOfRealPair A B).exteriorDerivative =
      complexFormOfRealPair A.exteriorDerivative B.exteriorDerivative := by
  have hs := complexFormOfRealPair_smooth A B hA hB
  apply nativeComplexForm_eq_of_coefficients
  · have hr : complexFormReal (complexFormOfRealPair A B).exteriorDerivative =
        (complexFormReal (complexFormOfRealPair A B)).exteriorDerivative :=
        complexFormCoordinate_exteriorDerivative Complex.reCLM _ hs
    rw [hr,complexFormReal_ofRealPair,complexFormReal_ofRealPair]
  · have hi : complexFormImag (complexFormOfRealPair A B).exteriorDerivative =
        (complexFormImag (complexFormOfRealPair A B)).exteriorDerivative :=
        complexFormCoordinate_exteriorDerivative Complex.imCLM _ hs
    rw [hi,complexFormImag_ofRealPair,complexFormImag_ofRealPair]

theorem nativeComplexDeRham_closed_iff_coefficients_closed [FiniteDimensional ℝ E] {k : ℕ}
    (A : ComplexForm E M k) (hA : A.IsSmooth) :
    A.exteriorDerivative = 0 ↔
      (complexFormReal A).exteriorDerivative = 0 ∧
      (complexFormImag A).exteriorDerivative = 0 := by
  have hr : complexFormReal (0 : ComplexForm E M (k+1)) = 0 := by
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    exact map_zero Complex.reCLM
  have hi : complexFormImag (0 : ComplexForm E M (k+1)) = 0 := by
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    exact map_zero Complex.imCLM
  constructor
  · intro h
    exact ⟨(complexFormCoordinate_exteriorDerivative Complex.reCLM A hA).symm.trans
      ((congrArg complexFormReal h).trans hr),
      (complexFormCoordinate_exteriorDerivative Complex.imCLM A hA).symm.trans
      ((congrArg complexFormImag h).trans hi)⟩
  · rintro ⟨hR,hI⟩
    apply nativeComplexForm_eq_of_coefficients
    · exact (complexFormCoordinate_exteriorDerivative Complex.reCLM A hA).trans (hR.trans hr.symm)
    · exact (complexFormCoordinate_exteriorDerivative Complex.imCLM A hA).trans (hI.trans hi.symm)

end CannasHarness.Smooth.Ch17NativeComplexDeRhamKernelRange
