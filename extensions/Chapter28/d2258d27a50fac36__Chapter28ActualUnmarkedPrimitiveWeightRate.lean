import CannasHarness.Chapter28ActualUnmarkedPrimitiveChartDifferential
import CannasHarness.Chapter28ActualPrimitiveCircleWeightRate
import CannasHarness.Chapter28ActualOriginalWholeHaarLagrangianDual

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualUnmarkedPrimitiveWeightRate
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullHaarOrbitRightInverse
open CannasHarness.Chapter28ActualOriginalWholeHaarLagrangianDual
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualPrimitiveCircleWeightRate
open CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner
open CannasHarness.Chapter28ActualUnmarkedPrimitiveChartDifferential

section Scalar
variable {K V : Type} [Fintype K] [AddCommGroup V] [Module ℝ V]

/-- Basis rotations determine the action on whole complex lines.
The true quarter-period rotates the basis vector to J of it. The
group law then determines the action on J of it, so no extra
complex-linearity hypothesis or ambient complement is required. -/
theorem actualUnmarkedCoordinateRep_scalar
    (P : NativeCompatibleHermitianData V) (R : (K → Circle) →* (V ≃ₗ[ℝ] V)) :
    letI : Module ℂ V := nativeJComplexModule P.J P.square_neg
    ∀ b : Basis K ℂ V,
      (∀ (j : K) (t : K → Circle), R t (b j) = (t j : ℂ) • b j) →
      ∀ (j : K) (t : K → Circle) (z : ℂ),
        R t (z • b j) = (t j : ℂ) • (z • b j) := by
  letI : Module ℂ V := nativeJComplexModule P.J P.square_neg
  intro b hb j t z
  let q := actualOriginalStockCircleLine (Pi.basisFun ℝ K j) (1/4 : ℝ)
  have hq : (q j : ℂ) = Complex.I := by
    change (actualOriginalStockCircleLine (Pi.basisFun ℝ K j) (1/4 : ℝ) j : ℂ) = _
    rw [actualUnmarkedPrimitiveCoordinate_period_same,Circle.coe_exp,
      show (2 : ℝ)*Real.pi*(1/4)=Real.pi/2 by ring]
    rw [Complex.ofReal_div,Complex.ofReal_ofNat]
    exact Complex.exp_pi_div_two_mul_I
  have hJ : R q (b j) = P.J (b j) := by rw [hb,hq,nativeJComplex_I_smul]
  have hJc : R t (P.J (b j)) = P.J (R t (b j)) := by
    rw [←hJ]
    change (R t * R q) (b j) = _
    rw [←map_mul,hb,←nativeJComplex_I_smul]
    change ((t j : ℂ)*(q j : ℂ)) • b j = Complex.I • R t (b j)
    rw [hq,hb,smul_smul,mul_comm]
  calc
    R t (z • b j) = z • R t (b j) := by
      rw [nativeJComplex_smul_formula,nativeJComplex_smul_formula,map_add,map_smul,map_smul,hJc]
    _ = (t j : ℂ) • (z • b j) := by rw [hb,smul_smul,smul_smul,mul_comm]
end Scalar

variable {K N E M : Type} [Fintype K] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- The original unmarked primitive direction has true positive
2π angular rate on its own complex line, and zero native rate
on every other line of the same original slice. -/
theorem actualUnmarkedPrimitiveCircleLinearization_weight_lines
    (ψ : SmoothAction D G E M) (p : M) (a : K → N → ℤ)
    (hp : ∀ t : T, ψ.action (actualIntegerArrayMonomial a t) p = p)
    (χ : (ψ.stabilizer p) ≃ₜ* T)
    (hInv : ∀ t : T, (χ.symm t).val = actualIntegerArrayMonomial a t)
    (Ω : SymplecticForm E M) (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω)
    (P : NativeCompatibleHermitianData S.W) :
    letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
    ∀ b : Basis K ℂ S.W,
      (∀ (t : T) (j : K), (mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p : E →L[ℝ] E)
        (b j).val = ((t j : ℂ) • b j).val) →
      ∀ k : K,
        (∀ z : ℂ, actualUnmarkedPrimitiveCircleLinearization ψ p a k (z • b k : S.W).val =
          (2*Real.pi) • (P.J (z • b k)).val) ∧
        ∀ j : K, j ≠ k → ∀ z : ℂ, actualUnmarkedPrimitiveCircleLinearization ψ p a k (z • b j : S.W).val = 0 := by
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  intro b hb k
  let Q := actualOriginalFullHaarSliceRep ψ p Ω S
  let R : T →* (S.W ≃ₗ[ℝ] S.W) :=
    { toFun := fun t ↦ (Q (χ.symm t)).toLinearEquiv
      map_one' := by rw [map_one,map_one]; rfl
      map_mul' := fun t u ↦ by rw [map_mul,map_mul]; rfl }
  have hR (j : K) (t : T) : R t (b j) = (t j : ℂ) • b j := by
    apply Subtype.ext
    change (Q (χ.symm t) (b j)).val = _
    rw [actualOriginalFullHaarSliceRep_apply,hInv]
    exact hb t j
  let g := actualOriginalStockCircleLine (realIntegerLatticePoint (a k))
  let u := actualOriginalStockCircleLine (Pi.basisFun ℝ K k)
  let Der (t : ℝ) : E →L[ℝ] E := mfderiv Iₘ Iₘ (ψ.action (g t)) p
  have hRates (j : K) (z : ℂ) (t : ℝ) : Der t (z • b j : S.W).val =
      ((u t j : ℂ) • (z • b j) : S.W).val := by
    have h := congrArg Subtype.val (actualUnmarkedCoordinateRep_scalar P R b hR j (u t) z)
    change (Q (χ.symm (u t)) (z • b j : S.W)).val = _ at h
    rw [actualOriginalFullHaarSliceRep_apply,hInv] at h
    change (mfderiv Iₘ Iₘ (ψ.action
      (actualIntegerArrayMonomial a (actualOriginalStockCircleLine (Pi.basisFun ℝ K k) t))) p : E →L[ℝ] E)
      (z • b j : S.W).val = _ at h
    rw [actualUnmarkedPrimitiveMonomial_period_line] at h
    exact h
  constructor
  · intro z
    let w : S.W := z • b k
    let ev : ℂ →L[ℝ] E := (Complex.reCLM.smulRight w.val)+(Complex.imCLM.smulRight (P.J w).val)
    have hf : (fun t : ℝ ↦ Der t w.val) = fun t : ℝ ↦ ev (Circle.exp (2*Real.pi*t) : ℂ) := by
      funext t
      have hS := hRates k z t
      change Der t w.val = ((actualOriginalStockCircleLine (Pi.basisFun ℝ K k) t k : ℂ) • w : S.W).val at hS
      rw [actualUnmarkedPrimitiveCoordinate_period_same,nativeJComplex_smul_formula] at hS
      exact hS
    have h1 := actualUnmarkedPrimitiveCircleLinearization_hasDerivAt ψ p a hp k w.val
    change HasDerivAt (fun t : ℝ ↦ Der t w.val)
      (actualUnmarkedPrimitiveCircleLinearization ψ p a k w.val) 0 at h1
    have h2 := ev.hasFDerivAt.comp_hasDerivAt (0 : ℝ) actualPeriodRay_complex_derivative
    have hm : ev (((2*Real.pi : ℝ) : ℂ)*Complex.I) = (2*Real.pi) • (P.J w).val := by
      simp [ev,Complex.mul_re,Complex.mul_im]
    rw [hf] at h1
    exact h1.deriv.symm.trans (h2.deriv.trans hm)
  · intro j hj z
    let w : S.W := z • b j
    have hf : (fun t : ℝ ↦ Der t w.val) = fun _ : ℝ ↦ w.val := by
      funext t
      have hS := hRates j z t
      change Der t w.val = ((actualOriginalStockCircleLine (Pi.basisFun ℝ K k) t j : ℂ) • w : S.W).val at hS
      simpa only [actualUnmarkedPrimitiveCoordinate_period_other hj,Circle.coe_one,one_smul] using hS
    have h1 := actualUnmarkedPrimitiveCircleLinearization_hasDerivAt ψ p a hp k w.val
    change HasDerivAt (fun t : ℝ ↦ Der t w.val)
      (actualUnmarkedPrimitiveCircleLinearization ψ p a k w.val) 0 at h1
    rw [hf] at h1
    exact h1.deriv.symm.trans (hasDerivAt_const (0 : ℝ) w.val).deriv

/-- All of the true symplectic orthogonal W^ω is fixed by the actual
whole stabilizer by the previously constructed original dual
Lagrangians. Hence the genuine primitive derivative vanishes there. -/
theorem actualUnmarkedPrimitiveCircleLinearization_zero_on_sliceOrthogonal
    (ψ : SmoothAction D G E M) (p : M) (a : K → N → ℤ)
    (hp : ∀ t : T, ψ.action (actualIntegerArrayMonomial a t) p = p)
    (Ω : SymplecticForm E M) (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω)
    (k : K) (x : E) (hx : x ∈ actualOriginalFullHaarSliceOrthogonal ψ p Ω S) :
    actualUnmarkedPrimitiveCircleLinearization ψ p a k x = 0 := by
  obtain ⟨_,-,-,-,-,-,-,-,-,-,-,hZF,-⟩ := exists_actualOriginalWholeHaarLagrangianDual ψ p Ω S hω
  have hEq : (fun r : ℝ ↦ (mfderiv Iₘ Iₘ
      (ψ.action (actualOriginalStockCircleLine (realIntegerLatticePoint (a k)) r)) p : E →L[ℝ] E) x) =
      fun _ : ℝ ↦ x := by
    funext r
    let t := actualOriginalStockCircleLine (Pi.basisFun ℝ K k) r
    let h : ψ.stabilizer p := ⟨actualIntegerArrayMonomial a t,hp t⟩
    have hh := hZF h ⟨x,hx⟩
    rw [actualUnmarkedFullStabilizerDerivative_apply] at hh
    change (mfderiv Iₘ Iₘ (ψ.action
      (actualIntegerArrayMonomial a (actualOriginalStockCircleLine (Pi.basisFun ℝ K k) r))) p : E →L[ℝ] E)
      x = x at hh
    rw [actualUnmarkedPrimitiveMonomial_period_line] at hh
    exact hh
  have h1 := actualUnmarkedPrimitiveCircleLinearization_hasDerivAt ψ p a hp k x
  rw [hEq] at h1
  exact h1.deriv.symm.trans (hasDerivAt_const (0 : ℝ) x).deriv

#print axioms actualUnmarkedCoordinateRep_scalar
#print axioms actualUnmarkedPrimitiveCircleLinearization_weight_lines
#print axioms actualUnmarkedPrimitiveCircleLinearization_zero_on_sliceOrthogonal
end CannasHarness.Chapter28ActualUnmarkedPrimitiveWeightRate
