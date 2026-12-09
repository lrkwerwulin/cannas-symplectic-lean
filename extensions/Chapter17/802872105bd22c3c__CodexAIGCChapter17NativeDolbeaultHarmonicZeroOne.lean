import CannasHarness.CodexAIGCChapter17NativeDolbeaultOneSquareZero

/-! A literal smooth coclosed (0,1) Dolbeault cocycle in the compact
Kähler four-model is d-closed. The two actual real exact derivatives
are primitive (1,1), so compact Stokes kills both. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch17NativeDolbeaultHarmonicOne
open Ch17DolbeaultCoefficients Ch17NativeIntegrableDolbeaultOne Ch17NativeDolbeaultSquareZero
  Ch17HodgeCovector Ch17KahlerSurfaceAlgebra Ch17EuclideanStokes Ch17HodgeStar Ch17HodgeOverlap
  Ch17VariableHodgeStar Ch17IntegratedAdjoint Ch17ManifoldHodgeLaplacian Ch17NativeCompactStokes
  Ch17NativeHarmonicOneFinite Ch30CartanPrincipal Ch15ChartNaturality

section TypeAlgebra
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem pair_update_left (u v x : E) :
    Function.update (![u,v] : Fin 2 → E) 0 x = ![x,v] := by
  funext i
  fin_cases i <;> simp [Function.update]

private theorem pair_update_right (u v x : E) :
    Function.update (![u,v] : Fin 2 → E) 1 x = ![u,x] := by
  funext i
  fin_cases i <;> simp [Function.update]

/-- In the actual two-slot definition of type (1,1), the sum of slots
vanishes. Evaluating at (Ju,v) proves J-invariance in both arguments. -/
theorem complexEleven_bothJ_eq (J : AlmostComplexStructure E M)
    (A : ComplexForm E M 2) (hA : A.HasBidegree J 1 1) (p : M) (u v : E) :
    A p ![J.endomorphism p u,J.endomorphism p v] = A p ![u,v] := by
  let K : E [⋀^Fin 2]→L[ℝ] ℂ := A p
  let j := J.endomorphism p
  have h := hA.2 p ![j u,v]
  rw [Fin.sum_univ_two] at h
  change K (Function.update (![j u,v] : Fin 2 → E) 0 (j (j u))) +
    K (Function.update (![j u,v] : Fin 2 → E) 1 (j v)) =
      Complex.I * (((1 : ℕ) : ℂ)-((1 : ℕ) : ℂ)) * K ![j u,v] at h
  rw [pair_update_left,pair_update_right,show j (j u) = -u from J.square_neg p u] at h
  have hn := K.map_update_smul ![u,v] 0 (-1 : ℝ) u
  rw [neg_one_smul,neg_one_smul,pair_update_left,pair_update_left] at hn
  rw [hn] at h
  norm_num at h
  change K ![j u,j v] = K ![u,v]
  linear_combination h

theorem complexEleven_real_imag_type (J : AlmostComplexStructure E M)
    (A : ComplexForm E M 2) (hA : A.HasBidegree J 1 1) :
    IsRealElevenForm J (complexFormReal A) ∧ IsRealElevenForm J (complexFormImag A) := by
  constructor
  · intro p u v
    exact congrArg Complex.re (complexEleven_bothJ_eq J A hA p u v)
  · intro p u v
    exact congrArg Complex.im (complexEleven_bothJ_eq J A hA p u v)

private theorem realEleven_neg (J : AlmostComplexStructure E M) (A : Form E M 2)
    (hA : IsRealElevenForm J A) : IsRealElevenForm J (-A) := by
  intro p u v
  exact congrArg Neg.neg (hA p u v)

private theorem realExteriorDerivative_neg {k : ℕ} (A : Form E M k) :
    (-A).exteriorDerivative = -A.exteriorDerivative := by
  have he {l : ℕ} (B : Form E M l) : (-1 : ℝ) • B = -B := by
    funext p
    exact neg_one_smul ℝ (show AlternatingFiber E l from B p)
  simpa only [he] using nativeExteriorDerivative_smul (-1 : ℝ) A

end TypeAlgebra

section Compact
local notation "V₄" => L2Coordinates 3
local notation "b₄" => l2Frame 3
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
  [IsManifold 𝓘(ℝ,V₄) ∞ M] [T2Space M] [CompactSpace M]

/-- The same native Stokes adjoint kills any actual exact primitive
real (1,1) two-form; its one-form primitive need not be d-closed. -/
theorem nativeExactPrimitiveRealEleven_eq_zero (b : Basis (Fin 4) ℝ V₄)
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b w.form) (ha : PositiveAtlas b M)
    (B : Form V₄ M 1) (hB : B.IsSmooth)
    (hType : IsRealElevenForm J B.exteriorDerivative)
    (hPrim : formWedge b B.exteriorDerivative w.form = 0) : B.exteriorDerivative = 0 := by
  let T := B.exteriorDerivative
  have hm := kahler_metricCoefficientsSmooth_of_compatible b w g J hg
  have hT : T.IsSmooth := realExteriorDerivative_isSmooth _ hB
  have hdT : T.exteriorDerivative = 0 := nativeExteriorDerivative_squared B hB
  have hStar := manifold_kahler_primitive_eleven_star b w g J hg ho T hType hPrim
  have hz : (manifoldHodgeStar b (rfl : 2+2=4) g.metric T).exteriorDerivative = 0 := by
    rw [hStar,realExteriorDerivative_neg,hdT,neg_zero]
  have hz' : manifoldHodgeStar b (rfl : 3+1=4) g.metric (0 : Form V₄ M 3) = 0 := by
    funext p
    rw [manifoldHodgeStar_at_actualTangentFrameFour]
    change coordinateHodgeStar (actualTangentFrameFour b p) (rfl : 3+1=4)
      (gramOfMetric (actualTangentFrameFour b p) (g.metric p)) (0 : AlternatingFiber V₄ 3) = 0
    simp [coordinateHodgeStar]
  have hδT : manifoldMetricCodifferential b (by decide : 2≤4) g.metric T = 0 := by
    unfold manifoldMetricCodifferential
    rw [hz,hz']
    funext p
    exact smul_zero _
  exact nativeCompact_exact_coclosed_eq_zero (k:=1) (l:=2) b ha rfl g.metric hm T B hT hB rfl hδT

/-- A smooth actual (0,1) Dolbeault cocycle annihilated by both metric
codifferentials is ordinary d-closed. This is the anti-self-dual Stokes
argument applied separately to its two actual real coefficient forms. -/
theorem nativeDolbeaultCoclosedZeroOne_deRhamClosed
    (b : Basis (Fin 4) ℝ V₄) (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b w.form) (ha : PositiveAtlas b M)
    (A : ComplexForm V₄ M 1) (hA : A.IsSmooth) (hType : A.HasBidegree J 0 1)
    (hClosed : IsDelBar (r:=0) (s:=1) J A 0)
    (hδR : manifoldMetricCodifferential b (by decide : 1≤4) g.metric (complexFormReal A) = 0)
    (hδI : manifoldMetricCodifferential b (by decide : 1≤4) g.metric (complexFormImag A) = 0) :
    A.exteriorDerivative = 0 := by
  let R := complexFormReal A
  let I₁ := complexFormImag A
  have hR : R.IsSmooth := complexFormCoordinate_smooth _ A hA
  have hI : I₁.IsSmooth := complexFormCoordinate_smooth _ A hA
  have hIR : I₁ = pullOneManifold J R := complexFormImag_equiv_rotate_zeroOne J A hType
  have hRI : pullOneManifold J I₁ = -R := by
    rw [hIR]
    exact kahlerJstarOneLinear_square J R
  have hd : A.exteriorDerivative.HasBidegree J 1 1 :=
    nativeDolbeaultClosedZeroOne_derivative_isEleven J hJ A hA hType hClosed
  obtain ⟨hT₁,hT₂⟩ := complexEleven_real_imag_type J A.exteriorDerivative hd
  have heR : complexFormReal A.exteriorDerivative = R.exteriorDerivative :=
    complexFormCoordinate_exteriorDerivative _ A hA
  have heI : complexFormImag A.exteriorDerivative = I₁.exteriorDerivative :=
    complexFormCoordinate_exteriorDerivative _ A hA
  rw [heR] at hT₁
  rw [heI] at hT₂
  have hTwR := kahler_Jstar_d_primitive_of_coclosed b w g J hg ho ha R hR hδR
  have hTwI := kahler_Jstar_d_primitive_of_coclosed b w g J hg ho ha I₁ hI hδI
  have hZeroI : (pullOneManifold J R).exteriorDerivative = 0 :=
    nativeExactPrimitiveRealEleven_eq_zero b w g J hg ho ha _ (pullOneManifold_isSmooth J R hR)
      (hIR ▸ hT₂) hTwR
  have hNeg : (pullOneManifold J I₁).exteriorDerivative = -R.exteriorDerivative :=
    (congrArg Form.exteriorDerivative hRI).trans (realExteriorDerivative_neg R)
  have hZeroR : (pullOneManifold J I₁).exteriorDerivative = 0 :=
    nativeExactPrimitiveRealEleven_eq_zero b w g J hg ho ha _ (pullOneManifold_isSmooth J I₁ hI)
      (hNeg.symm ▸ realEleven_neg J _ hT₁) hTwI
  have hR' : complexFormReal A.exteriorDerivative = 0 := heR.trans (neg_eq_zero.mp (hNeg.symm.trans hZeroR))
  have hI' : complexFormImag A.exteriorDerivative = 0 :=
    heI.trans ((congrArg Form.exteriorDerivative hIR).trans hZeroI)
  rw [← complexFormOfRealPair_real_imag A.exteriorDerivative,hR',hI']
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = 0
  simp

variable [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]

/-- The actual compact scalar correction represents any smooth (0,1)
Dolbeault cocycle by a same-type ordinary Hodge harmonic representative,
canonically witnessed by the two previously checked real harmonic submodules. -/
theorem nativeDolbeaultClosedZeroOne_hasHarmonicRepresentative
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b₄ w.form) (ha : PositiveAtlas b₄ M)
    (A : ComplexForm V₄ M 1) (hA : A.IsSmooth) (hType : A.HasBidegree J 0 1)
    (hClosed : IsDelBar (r:=0) (s:=1) J A 0) :
    let hm := kahler_metricCoefficientsSmooth_of_compatible b₄ w g J hg
    ∃ (f : ComplexForm V₄ M 0) (B : ComplexForm V₄ M 1),
      f.IsSmooth ∧ IsDelBar (r:=0) (s:=0) J f B ∧ (A-B).IsSmooth ∧ (A-B).HasBidegree J 0 1 ∧
      (A-B).exteriorDerivative = 0 ∧
      complexFormReal (A-B) ∈ nativeHarmonicOneSubmodule b₄ g.metric ha hm ∧
      complexFormImag (A-B) ∈ nativeHarmonicOneSubmodule b₄ g.metric ha hm := by
  dsimp only
  obtain ⟨f,B,hf,_,hB,hS,hT,hC,hδr,hδi⟩ :=
    nativeDolbeaultClosedZeroOne_coclosed_representative w g J hJ hg ho ha A hA hType hClosed
  have hd := nativeDolbeaultCoclosedZeroOne_deRhamClosed b₄ w g J hJ hg ho ha _ hS hT hC hδr hδi
  have hr : (complexFormReal (A-B)).exteriorDerivative = 0 := by
    rw [← complexFormCoordinate_exteriorDerivative Complex.reCLM (A-B) hS,hd]
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    exact map_zero Complex.reCLM
  have hi : (complexFormImag (A-B)).exteriorDerivative = 0 := by
    rw [← complexFormCoordinate_exteriorDerivative Complex.imCLM (A-B) hS,hd]
    funext p
    apply ContinuousAlternatingMap.ext
    intro v
    exact map_zero Complex.imCLM
  exact ⟨f,B,hf,hB,hS,hT,hd,
    ⟨complexFormCoordinate_smooth _ _ hS,hr,hδr⟩,⟨complexFormCoordinate_smooth _ _ hS,hi,hδi⟩⟩

end Compact
end CannasHarness.Smooth.Ch17NativeDolbeaultHarmonicOne
