import CannasHarness.CodexAIGCChapter17NativeDolbeaultHarmonicQuotientOne

/-! Real J-anti-invariant two-forms are self-dual in the actual positive
unitary four-frame. Compact Stokes therefore kills the actual (2,0)
derivative of a smooth holomorphic (1,0)-form. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch17NativeDolbeaultHolomorphicOneClosure
open Ch17KahlerSurfaceAlgebra Ch17HodgeStar Ch17HodgeCovector Ch17HodgeBasisTools Ch17HodgeFrameFour
  Ch17HodgeOverlap Ch17VariableHodgeStar Ch17IntegratedAdjoint Ch17EuclideanStokes
  Ch17NativeCompactStokes Ch17NativeHarmonicOneFinite Ch17TopFormLinearity Ch30CartanPrincipal
  Ch17DolbeaultCoefficients Ch17NativeIntegrableDolbeaultOne Ch15GlobalPointwise Ch15ChartNaturality

section Frame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In the actual positive unitary frame, the J-anti-invariant two-plane
is self-dual, not the primitive (1,1) anti-self-dual three-plane. -/
theorem frame_antiInvariant_two_star (b : Basis (Fin 4) ℝ E)
    (J : E →L[ℝ] E) (h0 : J (b 0)=b 1) (h1 : J (b 1)= -b 0)
    (h2 : J (b 2)=b 3) (h3 : J (b 3)= -b 2) (A : AlternatingFiber E 2)
    (hA : ∀ u v, A ![J u,J v] = -A ![u,v]) :
    starCAM b (rfl : 2+2=4) A = A := by
  have t01 := hA (b 0) (b 1)
  rw [h0,h1,pair_neg_right,pair_swap A (b 0) (b 1)] at t01
  have h01 : A ![b 0,b 1] = 0 := by linarith
  have t23 := hA (b 2) (b 3)
  rw [h2,h3,pair_neg_right,pair_swap A (b 2) (b 3)] at t23
  have h23 : A ![b 2,b 3] = 0 := by linarith
  have h13 := hA (b 0) (b 2)
  rw [h0,h2] at h13
  have t12 := hA (b 0) (b 3)
  rw [h0,h3,pair_neg_right] at t12
  have h12 : A ![b 1,b 2] = A ![b 0,b 3] := neg_inj.mp t12
  rw [expand_two b A]
  simp only [map_add,map_smul,starCAM_basisCovector,complement01,complement02,complement03,
    complement12,complement13,complement23,sign01,sign02,sign03,sign12,sign13,sign23,one_smul]
  rw [h01,h23,h13,h12]
  module

/-- The same self-duality for the exact oriented metric Hodge star. -/
theorem kahlerMetric_antiInvariant_two_star (d : Basis (Fin 4) ℝ E)
    (g : PositiveInnerProduct E) (J : E →L[ℝ] E) (W : AlternatingFiber E 2)
    (hJ : ∀ u, J (J u) = -u) (hg : ∀ u v, g.bilinear u v = W ![u,J v])
    (ho : 0 < wedgeCAM d W W d) (A : AlternatingFiber E 2)
    (hA : ∀ u v, A ![J u,J v] = -A ![u,v]) :
    coordinateHodgeStar d (rfl : 2+2=4) (gramOfMetric d g) A = A := by
  obtain ⟨b,hb,hor,h0,h2,_⟩ := exists_oriented_metric_unitary_frame d g J W hJ hg ho
  have h1 : J (b 1) = -b 0 := by rw [←h0,hJ]
  have h3 : J (b 3) = -b 2 := by rw [←h2,hJ]
  rw [coordinateHodgeStar_eq_of_orthonormal_reference d b _ g hb hor]
  exact frame_antiInvariant_two_star b J h0 h1 h2 h3 A hA

end Frame

section ComplexType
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

private theorem altPair_neg_left (A : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) :
    A ![-u,v] = -A ![u,v] := by
  have h := A.map_update_smul ![u,v] 0 (-1 : ℝ) u
  rwa [neg_one_smul,neg_one_smul,pair_update_left,pair_update_left] at h

private theorem altPair_neg_right (A : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) :
    A ![u,-v] = -A ![u,v] := by
  have h := A.map_update_smul ![u,v] 1 (-1 : ℝ) v
  rwa [neg_one_smul,neg_one_smul,pair_update_right,pair_update_right] at h

/-- A true complex (2,0) two-form is J-anti-invariant in both slots;
its real and imaginary coefficients thus satisfy the genuine self-dual test. -/
theorem complexTwenty_bothJ_eq_neg (J : AlmostComplexStructure E M)
    (A : ComplexForm E M 2) (hA : A.HasBidegree J 2 0) (p : M) (u v : E) :
    A p ![J.endomorphism p u,J.endomorphism p v] = -A p ![u,v] := by
  let T : E [⋀^Fin 2]→L[ℝ] ℂ := A p
  let j : E →L[ℝ] E := J.endomorphism p
  have h (x y : E) : T ![j x,y] + T ![x,j y] = Complex.I * 2 * T ![x,y] := by
    have he := hA.2 p ![x,y]
    rw [Fin.sum_univ_two] at he
    change T (Function.update (![x,y] : Fin 2 → E) 0 (j x)) +
      T (Function.update (![x,y] : Fin 2 → E) 1 (j y)) =
        Complex.I * (((2 : ℕ) : ℂ)-((0 : ℕ) : ℂ)) * T ![x,y] at he
    rwa [pair_update_left,pair_update_right,Nat.cast_ofNat,Nat.cast_zero,sub_zero] at he
  have h₁ := h (j u) v
  have h₂ := h u (j v)
  rw [show j (j u) = -u from J.square_neg p u,altPair_neg_left T] at h₁
  rw [show j (j v) = -v from J.square_neg p v,altPair_neg_right T] at h₂
  change T ![j u,j v] = -T ![u,v]
  linear_combination (1/2 : ℂ) * h₁ + (1/2 : ℂ) * h₂ + Complex.I * h u v +
    (2 * T ![u,v]) * Complex.I_mul_I

/-- Under true integrability, literal (1,0) Dolbeault-closedness leaves
only the (2,0) component of the genuine exterior derivative. -/
theorem nativeDolbeaultClosedOneZero_derivative_isTwenty [FiniteDimensional ℝ E]
    (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable)
    (A : ComplexForm E M 1) (hA : A.IsSmooth) (hT : A.HasBidegree J 1 0)
    (hC : IsDelBar (r:=1) (s:=0) J A 0) : A.exteriorDerivative.HasBidegree J 2 0 := by
  obtain ⟨B,C,hs,hB,hC'⟩ := integrable_d_oneZero_splits J hJ A hA hT
  have hb := (complexForm_twoComponents J (1 : Fin 3) (2 : Fin 3) (by decide) hB hC' hs).1
  have hz : B = 0 := complexForm_isComponent_unique J hb hC
  rw [hz,zero_add] at hs
  rwa [hs]

end ComplexType

section Compact
local notation "V₄" => L2Coordinates 3
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
  [IsManifold 𝓘(ℝ,V₄) ∞ M] [T2Space M] [CompactSpace M]

theorem manifold_kahler_antiInvariant_two_star (b : Basis (Fin 4) ℝ V₄)
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b w.form) (A : Form V₄ M 2)
    (hA : ∀ (p : M) (u v : V₄), A p ![J.endomorphism p u,J.endomorphism p v] = -A p ![u,v]) :
    manifoldHodgeStar b (rfl : 2+2=4) g.metric A = A := by
  funext p
  rw [manifoldHodgeStar_at_actualTangentFrameFour]
  exact kahlerMetric_antiInvariant_two_star (actualTangentFrameFour b p) (g.metric p)
    (J.endomorphism p) (w.form p) (J.square_neg p) (hg p) (ho p) (A p) (hA p)

theorem nativeExactRealAntiInvariantTwo_eq_zero (b : Basis (Fin 4) ℝ V₄)
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b w.form) (ha : PositiveAtlas b M)
    (B : Form V₄ M 1) (hB : B.IsSmooth)
    (hType : ∀ (p : M) (u v : V₄),
      B.exteriorDerivative p ![J.endomorphism p u,J.endomorphism p v] = -B.exteriorDerivative p ![u,v]) :
    B.exteriorDerivative = 0 := by
  let T := B.exteriorDerivative
  have hm := kahler_metricCoefficientsSmooth_of_compatible b w g J hg
  have hT : T.IsSmooth := realExteriorDerivative_isSmooth _ hB
  have hdT : T.exteriorDerivative = 0 := nativeExteriorDerivative_squared B hB
  have hStar := manifold_kahler_antiInvariant_two_star b w g J hg ho T hType
  have hz : (manifoldHodgeStar b (rfl : 2+2=4) g.metric T).exteriorDerivative = 0 :=
    congrArg Form.exteriorDerivative hStar |>.trans hdT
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

/-- The literal holomorphic (1,0) cocycle on the compact Kähler four-model
is ordinary d-closed and both actual real coefficient forms are harmonic. -/
theorem nativeDolbeaultClosedOneZero_harmonicCoefficients (b : Basis (Fin 4) ℝ V₄)
    (w : SymplecticForm V₄ M) (g : SmoothRiemannianMetric V₄ M)
    (J : AlmostComplexStructure V₄ M) (hJ : J.IsIntegrable) (hg : IsCompatibleTriple w g J)
    (ho : HasSymplecticTangentOrientationFour b w.form) (ha : PositiveAtlas b M)
    (A : ComplexForm V₄ M 1) (hA : A.IsSmooth) (hT : A.HasBidegree J 1 0)
    (hC : IsDelBar (r:=1) (s:=0) J A 0) :
    let hm := kahler_metricCoefficientsSmooth_of_compatible b w g J hg
    A.exteriorDerivative = 0 ∧
      complexFormReal A ∈ nativeHarmonicOneSubmodule b g.metric ha hm ∧
      complexFormImag A ∈ nativeHarmonicOneSubmodule b g.metric ha hm := by
  let R := complexFormReal A
  let I₁ := complexFormImag A
  have hR : R.IsSmooth := complexFormCoordinate_smooth _ A hA
  have hI : I₁.IsSmooth := complexFormCoordinate_smooth _ A hA
  have hTwenty := nativeDolbeaultClosedOneZero_derivative_isTwenty J hJ A hA hT hC
  have re (p : M) (u v : V₄) : (A.exteriorDerivative p ![u,v]).re = R.exteriorDerivative p ![u,v] :=
    congrArg (fun B : Form V₄ M 2 => B p ![u,v])
      (complexFormCoordinate_exteriorDerivative Complex.reCLM A hA)
  have im (p : M) (u v : V₄) : (A.exteriorDerivative p ![u,v]).im = I₁.exteriorDerivative p ![u,v] :=
    congrArg (fun B : Form V₄ M 2 => B p ![u,v])
      (complexFormCoordinate_exteriorDerivative Complex.imCLM A hA)
  have hDR : R.exteriorDerivative = 0 :=
    nativeExactRealAntiInvariantTwo_eq_zero b w g J hg ho ha R hR (by
      intro p u v
      have ht := congrArg Complex.re (complexTwenty_bothJ_eq_neg J A.exteriorDerivative hTwenty p u v)
      simpa only [re,Complex.neg_re] using ht)
  have hDI : I₁.exteriorDerivative = 0 :=
    nativeExactRealAntiInvariantTwo_eq_zero b w g J hg ho ha I₁ hI (by
      intro p u v
      have ht := congrArg Complex.im (complexTwenty_bothJ_eq_neg J A.exteriorDerivative hTwenty p u v)
      simpa only [im,Complex.neg_im] using ht)
  have hIR : I₁ = -pullOneManifold J R := complexFormImag_equiv_rotate_oneZero J A hT
  have hRI : pullOneManifold J I₁ = R := by
    change kahlerJstarOneLinear J I₁ = R
    rw [show I₁ = -kahlerJstarOneLinear J R from hIR,map_neg,kahlerJstarOneLinear_square,neg_neg]
  have hNeg : pullOneManifold J (-R) = I₁ := by
    change kahlerJstarOneLinear J (-R) = I₁
    exact (map_neg (kahlerJstarOneLinear J) R).trans hIR.symm
  have hSm : (-R).IsSmooth :=
    (smoothFormSubmodule (E:=V₄) (M:=M) 1).neg_mem hR
  have hCl : (-R).exteriorDerivative = 0 := by
    have he {k : ℕ} (T : Form V₄ M k) : (-1 : ℝ) • T = -T := by
      funext p
      exact neg_one_smul ℝ (show AlternatingFiber V₄ k from T p)
    simpa only [he,hDR,neg_zero] using nativeExteriorDerivative_smul (-1 : ℝ) R
  have δR := kahler_Jstar_coclosed_of_closed b w g J hg ho I₁ hI hDI
  have δI := kahler_Jstar_coclosed_of_closed b w g J hg ho (-R) hSm hCl
  rw [hRI] at δR
  rw [hNeg] at δI
  have hR' : complexFormReal A.exteriorDerivative = 0 :=
    (complexFormCoordinate_exteriorDerivative Complex.reCLM A hA).trans hDR
  have hI' : complexFormImag A.exteriorDerivative = 0 :=
    (complexFormCoordinate_exteriorDerivative Complex.imCLM A hA).trans hDI
  refine ⟨?_,⟨hR,hDR,δR⟩,⟨hI,hDI,δI⟩⟩
  rw [←complexFormOfRealPair_real_imag A.exteriorDerivative,hR',hI']
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  change ((0 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = 0
  simp

end Compact
end CannasHarness.Smooth.Ch17NativeDolbeaultHolomorphicOneClosure
