import CannasHarness.CodexAIGCChapter17NativeIntegrableRealOneRotation
import CannasHarness.CodexAIGCChapter17NativeDolbeaultComplexCoefficients

/-! Genuine forbidden components of d for smooth pure one-forms on an
arbitrary integrable real-model complex manifold. The actual induced
complex chart is used through the real differential rotation identity. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch17NativeIntegrableDolbeaultOne
open Ch17DolbeaultCoefficients Ch17KahlerSurfaceAlgebra Ch17NativeIntegrableRotation
  Ch30CartanPrincipal Ch15GlobalPointwise Ch17HodgeCovector

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem oneTuple_eq {V : Type*} (v : Fin 1 → V) : ![v 0] = v := by
  funext i
  fin_cases i
  rfl

private theorem twoTuple_eq {V : Type*} (v : Fin 2 → V) : ![v 0,v 1] = v := by
  funext i
  fin_cases i <;> rfl

private theorem oneType_pair (J : AlmostComplexStructure E M) (r s : ℕ)
    (A : ComplexForm E M 1) (hA : A.HasBidegree J r s) (p : M) (u : E) :
    A p ![J.endomorphism p u] = Complex.I * ((r : ℂ)-(s : ℂ)) * A p ![u] := by
  have hh := hA.2 p ![u]
  rw [Fin.sum_univ_one] at hh
  have he : Function.update (![u] : Fin 1 → E) 0 (J.endomorphism p u) =
      ![J.endomorphism p u] := by
    funext i
    fin_cases i
    simp
  change A p (Function.update (![u] : Fin 1 → E) 0 (J.endomorphism p u)) = _ at hh
  simpa only [he] using hh

theorem complexFormImag_equiv_rotate_zeroOne (J : AlmostComplexStructure E M)
    (A : ComplexForm E M 1) (hA : A.HasBidegree J 0 1) :
    complexFormImag A = pullOneManifold J (complexFormReal A) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have h := congrArg Complex.re (oneType_pair J 0 1 A hA p (v 0))
  simp only [Nat.cast_zero,Nat.cast_one,zero_sub,mul_neg,mul_one,neg_mul,Complex.neg_re,
    Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_neg] at h
  rw [← oneTuple_eq v]
  change (A p ![v 0]).im = (A p (fun i => J.endomorphism p (![v 0] i))).re
  have he : (fun i => J.endomorphism p (![v 0] i)) =
      (![J.endomorphism p (v 0)] : Fin 1 → E) := by
    funext i
    fin_cases i
    rfl
  rw [he]
  exact h.symm

theorem complexFormImag_equiv_rotate_oneZero (J : AlmostComplexStructure E M)
    (A : ComplexForm E M 1) (hA : A.HasBidegree J 1 0) :
    complexFormImag A = -pullOneManifold J (complexFormReal A) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have h := congrArg Complex.re (oneType_pair J 1 0 A hA p (v 0))
  simp only [Nat.cast_zero,Nat.cast_one,sub_zero,mul_one,Complex.mul_re,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] at h
  rw [← oneTuple_eq v]
  change (A p ![v 0]).im = -(A p (fun i => J.endomorphism p (![v 0] i))).re
  have he : (fun i => J.endomorphism p (![v 0] i)) =
      (![J.endomorphism p (v 0)] : Fin 1 → E) := by
    funext i
    fin_cases i
    rfl
  rw [he,h,neg_neg]

private theorem altPair_neg_left (A : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) :
    A ![-u,v] = - A ![u,v] := by
  have h := A.map_update_smul ![u,v] 0 (-1 : ℝ) u
  rw [neg_one_smul,neg_one_smul] at h
  have hu : Function.update (![u,v] : Fin 2 → E) 0 (-u) = ![-u,v] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hv : Function.update (![u,v] : Fin 2 → E) 0 u = ![u,v] := by
    funext i
    fin_cases i <;> simp [Function.update]
  rwa [hu,hv] at h

private theorem altPair_neg_right (A : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) :
    A ![u,-v] = - A ![u,v] := by
  have h := A.map_update_smul ![u,v] 1 (-1 : ℝ) v
  rw [neg_one_smul,neg_one_smul] at h
  have hu : Function.update (![u,v] : Fin 2 → E) 1 (-v) = ![u,-v] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have hv : Function.update (![u,v] : Fin 2 → E) 1 v = ![u,v] := by
    funext i
    fin_cases i <;> simp [Function.update]
  rwa [hu,hv] at h

/-- The actual J action on both covector slots of a complex two-form. -/
def bothJTwo (J : AlmostComplexStructure E M) (A : ComplexForm E M 2) :
    ComplexForm E M 2 := fun p => (A p).compContinuousLinearMap (J.endomorphism p)

/-- The actual sum of applying J in the two possible single slots. -/
def slotsJTwo (J : AlmostComplexStructure E M) (A : ComplexForm E M 2)
    (p : M) (u v : E) : ℂ :=
  A p ![J.endomorphism p u,v] + A p ![u,J.endomorphism p v]

private theorem bothJTwo_pair (J : AlmostComplexStructure E M) (A : ComplexForm E M 2)
    (p : M) (u v : E) :
    bothJTwo J A p ![u,v] = A p ![J.endomorphism p u,J.endomorphism p v] := by
  apply congrArg (A p)
  funext i
  fin_cases i <;> rfl

private theorem slotsJTwo_both (J : AlmostComplexStructure E M) (A : ComplexForm E M 2)
    (p : M) (u v : E) :
    slotsJTwo J (bothJTwo J A) p u v = -slotsJTwo J A p u v := by
  simp only [slotsJTwo,bothJTwo_pair,J.square_neg]
  let K : E [⋀^Fin 2]→L[ℝ] ℂ := A p
  change K ![-u,J.endomorphism p v] + K ![J.endomorphism p u,-v] =
    -(K ![J.endomorphism p u,v] + K ![u,J.endomorphism p v])
  rw [altPair_neg_left K,altPair_neg_right K]
  ring

private theorem twoType_of_slots (J : AlmostComplexStructure E M) (r s : ℕ)
    (h : r+s=2) (A : ComplexForm E M 2)
    (hA : ∀ (p : M) (u v : E),
      slotsJTwo J A p u v = Complex.I * ((r : ℂ)-(s : ℂ)) * A p ![u,v]) :
    A.HasBidegree J r s := by
  refine ⟨h,fun p v => ?_⟩
  rw [Fin.sum_univ_two]
  have h₁ : Function.update v 0 (J.endomorphism p (v 0)) =
      (![J.endomorphism p (v 0),v 1] : Fin 2 → E) := by
    funext i
    fin_cases i <;> simp [Function.update]
  have h₂ : Function.update v 1 (J.endomorphism p (v 1)) =
      (![v 0,J.endomorphism p (v 1)] : Fin 2 → E) := by
    funext i
    fin_cases i <;> simp [Function.update]
  rw [h₁,h₂,← twoTuple_eq v]
  exact hA p (v 0) (v 1)

private theorem derivative_neg (A : Form E M 1) :
    (-A).exteriorDerivative = -A.exteriorDerivative := by
  have he {k : ℕ} (B : Form E M k) : (-1 : ℝ) • B = -B := by
    funext p
    exact neg_one_smul ℝ (show AlternatingFiber E k from B p)
  simpa only [he] using nativeExteriorDerivative_smul (-1 : ℝ) A

/-- The complex type identity derived from the actual real integrability
identity and the checked real/imaginary commutation with d. For (0,1)
the sign is +1, for (1,0) it is −1. -/
theorem slotsJTwo_d_of_rotatedCoefficients [FiniteDimensional ℝ E]
    (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable) (A : ComplexForm E M 1)
    (hA : A.IsSmooth) (s : ℝ) (hsq : s*s=1)
    (hs : complexFormImag A = s • pullOneManifold J (complexFormReal A))
    (p : M) (u v : E) :
    slotsJTwo J A.exteriorDerivative p u v =
      (s : ℂ) * Complex.I * (bothJTwo J A.exteriorDerivative p ![u,v] -
        A.exteriorDerivative p ![u,v]) := by
  let R := complexFormReal A
  let I₁ := complexFormImag A
  let B := pullOneManifold J R
  have hR : R.IsSmooth := complexFormCoordinate_smooth _ _ hA
  have hI : I₁.IsSmooth := complexFormCoordinate_smooth _ _ hA
  have hB : I₁.exteriorDerivative = s • B.exteriorDerivative :=
    (congrArg Form.exteriorDerivative hs).trans (nativeExteriorDerivative_smul s B)
  have hRot : pullOneManifold J I₁ = s • (-R) := by
    change kahlerJstarOneLinear J I₁ = _
    rw [show I₁ = s • kahlerJstarOneLinear J R from hs,map_smul,kahlerJstarOneLinear_square]
  have hRotD : (pullOneManifold J I₁).exteriorDerivative = s • (-R.exteriorDerivative) := by
    rw [hRot,nativeExteriorDerivative_smul,derivative_neg]
  have a := integrable_d_pullOne_difference J hJ R hR p u v
  have b := integrable_d_pullOne_difference J hJ I₁ hI p u v
  rw [hRotD] at b
  have re (x y : E) : (A.exteriorDerivative p ![x,y]).re = R.exteriorDerivative p ![x,y] :=
    congrArg (fun W : Form E M 2 => W p ![x,y])
      (complexFormCoordinate_exteriorDerivative Complex.reCLM A hA)
  have im (x y : E) : (A.exteriorDerivative p ![x,y]).im = I₁.exteriorDerivative p ![x,y] :=
    congrArg (fun W : Form E M 2 => W p ![x,y])
      (complexFormCoordinate_exteriorDerivative Complex.imCLM A hA)
  rw [bothJTwo_pair]
  apply Complex.ext
  · simp only [slotsJTwo,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,mul_one,sub_zero,add_zero,zero_sub,re,im]
    rw [hB]
    change _ = -(s * (s * B.exteriorDerivative p ![J.endomorphism p u,J.endomorphism p v] -
      s * B.exteriorDerivative p ![u,v]))
    rw [← mul_sub,← mul_assoc,hsq,one_mul]
    linarith
  · simp only [slotsJTwo,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.sub_re,
      Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,mul_one,sub_zero,zero_add,re,im]
    change s * (-(R.exteriorDerivative p ![J.endomorphism p u,J.endomorphism p v])) -
      s * (-(R.exteriorDerivative p ![u,v])) = _ at b
    linear_combination b


private def evenTwo (J : AlmostComplexStructure E M) (T : ComplexForm E M 2) :
    ComplexForm E M 2 := (2 : ℂ)⁻¹ • (T + bothJTwo J T)

private def oddTwo (J : AlmostComplexStructure E M) (T : ComplexForm E M 2) :
    ComplexForm E M 2 := (2 : ℂ)⁻¹ • (T - bothJTwo J T)

private theorem evenTwo_pair (J : AlmostComplexStructure E M) (T : ComplexForm E M 2)
    (p : M) (u v : E) :
    evenTwo J T p ![u,v] = (2 : ℂ)⁻¹ *
      (T p ![u,v] + bothJTwo J T p ![u,v]) := rfl

private theorem oddTwo_pair (J : AlmostComplexStructure E M) (T : ComplexForm E M 2)
    (p : M) (u v : E) :
    oddTwo J T p ![u,v] = (2 : ℂ)⁻¹ *
      (T p ![u,v] - bothJTwo J T p ![u,v]) := rfl

private theorem evenOddTwo_sum (J : AlmostComplexStructure E M) (T : ComplexForm E M 2) :
    T = evenTwo J T + oddTwo J T := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rw [← twoTuple_eq v]
  change T p ![v 0,v 1] = evenTwo J T p ![v 0,v 1] + oddTwo J T p ![v 0,v 1]
  rw [evenTwo_pair,oddTwo_pair]
  ring

private theorem evenTwo_bidegree (J : AlmostComplexStructure E M) (T : ComplexForm E M 2) :
    (evenTwo J T).HasBidegree J 1 1 := by
  apply twoType_of_slots J 1 1 rfl
  intro p u v
  have h := slotsJTwo_both J T p u v
  simp only [slotsJTwo] at h
  simp only [slotsJTwo,evenTwo_pair,Nat.cast_one,sub_self,mul_zero,zero_mul]
  linear_combination ((2 : ℂ)⁻¹) * h

private theorem oddTwo_slots (J : AlmostComplexStructure E M) (T : ComplexForm E M 2)
    (p : M) (u v : E) :
    slotsJTwo J (oddTwo J T) p u v = slotsJTwo J T p u v := by
  have h := slotsJTwo_both J T p u v
  simp only [slotsJTwo] at h
  simp only [slotsJTwo,oddTwo_pair]
  linear_combination (-(2 : ℂ)⁻¹) * h

/-- The native derivative of a smooth (0,1) form on any actual integrable
real model is the sum of a genuine (1,1) and (0,2) form. -/
theorem integrable_d_zeroOne_splits [FiniteDimensional ℝ E]
    (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable)
    (A : ComplexForm E M 1) (hA : A.IsSmooth) (hType : A.HasBidegree J 0 1) :
    ∃ B C : ComplexForm E M 2, A.exteriorDerivative = B+C ∧
      B.HasBidegree J 1 1 ∧ C.HasBidegree J 0 2 := by
  let T := A.exteriorDerivative
  refine ⟨evenTwo J T,oddTwo J T,evenOddTwo_sum J T,evenTwo_bidegree J T,?_⟩
  apply twoType_of_slots J 0 2 rfl
  intro p u v
  have h := slotsJTwo_d_of_rotatedCoefficients J hJ A hA 1 (by norm_num)
    (by simpa only [one_smul] using complexFormImag_equiv_rotate_zeroOne J A hType) p u v
  rw [oddTwo_slots,oddTwo_pair]
  change slotsJTwo J A.exteriorDerivative p u v = _
  rw [h]
  norm_num
  ring

/-- The conjugate native statement, with a genuine (2,0) and (1,1)
derivative and no (0,2) component. -/
theorem integrable_d_oneZero_splits [FiniteDimensional ℝ E]
    (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable)
    (A : ComplexForm E M 1) (hA : A.IsSmooth) (hType : A.HasBidegree J 1 0) :
    ∃ B C : ComplexForm E M 2, A.exteriorDerivative = B+C ∧
      B.HasBidegree J 1 1 ∧ C.HasBidegree J 2 0 := by
  let T := A.exteriorDerivative
  refine ⟨evenTwo J T,oddTwo J T,evenOddTwo_sum J T,evenTwo_bidegree J T,?_⟩
  apply twoType_of_slots J 2 0 rfl
  intro p u v
  have hs : complexFormImag A = (-1 : ℝ) • pullOneManifold J (complexFormReal A) := by
    rw [complexFormImag_equiv_rotate_oneZero J A hType]
    funext x
    exact (neg_one_smul ℝ (show AlternatingFiber E 1 from
      (pullOneManifold J (complexFormReal A)) x)).symm
  have h := slotsJTwo_d_of_rotatedCoefficients J hJ A hA (-1) (by norm_num) hs p u v
  rw [oddTwo_slots,oddTwo_pair]
  change slotsJTwo J A.exteriorDerivative p u v = _
  rw [h]
  norm_num
  ring

theorem nativeNoTwentyComponentOnZeroOne_of_integrable [FiniteDimensional ℝ E]
    (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable) : NoTwentyComponentOnZeroOne J := by
  intro A
  obtain ⟨B,C,h,hB,hC⟩ := integrable_d_zeroOne_splits J hJ A.val A.property.1 A.property.2
  exact (complexForm_twoComponents J (1 : Fin 3) (0 : Fin 3) (by decide) hB hC h).2.2
    (2 : Fin 3) (by decide) (by decide)

theorem nativeNoZeroTwoComponentOnOneZero_of_integrable [FiniteDimensional ℝ E]
    (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable)
    (A : ComplexForm E M 1) (hA : A.IsSmooth) (hType : A.HasBidegree J 1 0) :
    A.exteriorDerivative.IsComponent J (0 : Fin 3) 0 := by
  obtain ⟨B,C,h,hB,hC⟩ := integrable_d_oneZero_splits J hJ A hA hType
  exact (complexForm_twoComponents J (1 : Fin 3) (2 : Fin 3) (by decide) hB hC h).2.2
    (0 : Fin 3) (by decide) (by decide)

theorem nativeDolbeaultClosedZeroOne_derivative_isEleven [FiniteDimensional ℝ E]
    (J : AlmostComplexStructure E M) (hJ : J.IsIntegrable)
    (A : ComplexForm E M 1) (hA : A.IsSmooth) (hType : A.HasBidegree J 0 1)
    (hclosed : IsDelBar (r:=0) (s:=1) J A 0) :
    A.exteriorDerivative.HasBidegree J 1 1 := by
  obtain ⟨B,C,h,hB,hC⟩ := integrable_d_zeroOne_splits J hJ A hA hType
  have hc := (complexForm_twoComponents J (1 : Fin 3) (0 : Fin 3) (by decide) hB hC h).2.1
  have hz : C = 0 := complexForm_isComponent_unique J hc hclosed
  rw [hz,add_zero] at h
  rw [h]
  exact hB

end CannasHarness.Smooth.Ch17NativeIntegrableDolbeaultOne
