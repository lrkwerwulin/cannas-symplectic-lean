import CannasHarness.Chapter11HoferNativeBishopFrozenCRFactorization
import CannasHarness.Chapter11HoferNativeStandardCREnergyIdentity

/-! A quadratic energy invariant under an arbitrary frozen complex
operator: sum of squares in a genuine real basis, symmetrized by
that operator. The original norm is retained and compared explicitly. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]

def nativeBishopCRCoord (b : Module.Basis ι ℝ F) (i : ι) : F→L[ℝ]ℝ :=
  (b.coord i).toContinuousLinearMap

def nativeBishopCRMetricTerm (ℓ : F→L[ℝ]ℝ) (K : F→L[ℝ]F) (v : F) : ℝ :=
  (ℓ v)^2+(ℓ (K v))^2

def nativeBishopCRMetricSquare (b : Module.Basis ι ℝ F) (K : F→L[ℝ]F) (v : F) : ℝ :=
  ∑ i,nativeBishopCRMetricTerm (nativeBishopCRCoord b i) K v

def nativeBishopCRMetricLower (b : Module.Basis ι ℝ F) : ℝ :=
  1+(∑ i,‖b i‖)^2

def nativeBishopCRMetricUpper (b : Module.Basis ι ℝ F) (K : F→L[ℝ]F) : ℝ :=
  1+∑ i,‖nativeBishopCRCoord b i‖^2*(1+‖K‖^2)

theorem native_bishop_CR_frozen_metric_nonneg (b : Module.Basis ι ℝ F) (K : F→L[ℝ]F) (v : F) :
    0≤nativeBishopCRMetricSquare b K v := by
  unfold nativeBishopCRMetricSquare nativeBishopCRMetricTerm
  exact Finset.sum_nonneg (fun _ _=>add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem native_bishop_CR_frozen_metric_continuous (b : Module.Basis ι ℝ F) (K : F→L[ℝ]F) :
    Continuous (nativeBishopCRMetricSquare b K) := by
  unfold nativeBishopCRMetricSquare nativeBishopCRMetricTerm
  exact continuous_finsetSum _ fun i _=>
    ((nativeBishopCRCoord b i).continuous.pow 2).add
      (((nativeBishopCRCoord b i).continuous.comp K.continuous).pow 2)

theorem native_bishop_CR_frozen_metric_positive_constants (b : Module.Basis ι ℝ F) (K : F→L[ℝ]F) :
    0<nativeBishopCRMetricLower b ∧ 0<nativeBishopCRMetricUpper b K := by
  unfold nativeBishopCRMetricLower nativeBishopCRMetricUpper
  constructor
  · positivity
  · have h : 0≤∑ i,‖nativeBishopCRCoord b i‖^2*(1+‖K‖^2) :=
      Finset.sum_nonneg (fun _ _=>by positivity)
    linarith

theorem native_bishop_CR_frozen_metric_bounds (b : Module.Basis ι ℝ F) (K : F→L[ℝ]F) (v : F) :
    ‖v‖^2≤nativeBishopCRMetricLower b*nativeBishopCRMetricSquare b K v ∧
      nativeBishopCRMetricSquare b K v≤nativeBishopCRMetricUpper b K*‖v‖^2 := by
  classical
  let Q := nativeBishopCRMetricSquare b K v
  let S := ∑ i,‖b i‖
  have hQ : 0≤Q := native_bishop_CR_frozen_metric_nonneg b K v
  have hS : 0≤S := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have hBound (i : ι) : |nativeBishopCRCoord b i v|≤Real.sqrt Q := by
    have h₁ : (nativeBishopCRCoord b i v)^2≤
        nativeBishopCRMetricTerm (nativeBishopCRCoord b i) K v := by
      unfold nativeBishopCRMetricTerm
      linarith [sq_nonneg (nativeBishopCRCoord b i (K v))]
    have h₂ : nativeBishopCRMetricTerm (nativeBishopCRCoord b i) K v≤Q := by
      unfold Q nativeBishopCRMetricSquare
      exact Finset.single_le_sum
        (fun j _=>add_nonneg (sq_nonneg (nativeBishopCRCoord b j v))
          (sq_nonneg (nativeBishopCRCoord b j (K v)))) (Finset.mem_univ i)
    have hp := h₁.trans h₂
    rw [←sq_abs (nativeBishopCRCoord b i v),←Real.sq_sqrt hQ] at hp
    exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg Q)).mp hp
  have hRepr : (∑ i,(nativeBishopCRCoord b i v) • b i)=v := by
    simpa only [nativeBishopCRCoord,LinearMap.coe_toContinuousLinearMap',Module.Basis.coord_apply]
      using b.sum_repr v
  have hN : ‖v‖≤Real.sqrt Q*S := by
    calc
      ‖v‖ = ‖∑ i,(nativeBishopCRCoord b i v) • b i‖ := congrArg norm hRepr.symm
      _ ≤ ∑ i,‖(nativeBishopCRCoord b i v) • b i‖ := norm_sum_le _ _
      _ ≤ ∑ i,Real.sqrt Q*‖b i‖ := by
        exact Finset.sum_le_sum (fun i _=>by
          rw [norm_smul,Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hBound i) (norm_nonneg _))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hN 2
  rw [mul_pow,Real.sq_sqrt hQ] at hSq
  constructor
  · change ‖v‖^2≤(1+S^2)*Q
    nlinarith only [hQ,hSq]
  · unfold nativeBishopCRMetricSquare nativeBishopCRMetricUpper
    have hTerm (i : ι) : nativeBishopCRMetricTerm (nativeBishopCRCoord b i) K v≤
        (‖nativeBishopCRCoord b i‖^2*(1+‖K‖^2))*‖v‖^2 := by
      let L := nativeBishopCRCoord b i
      have hV : |L v|≤‖L‖*‖v‖ := by simpa only [←Real.norm_eq_abs] using L.le_opNorm v
      have hK : |L (K v)|≤‖L‖*(‖K‖*‖v‖) := by
        rw [←Real.norm_eq_abs]
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (K.le_opNorm v) (norm_nonneg _))
      have hV₂ := pow_le_pow_left₀ (abs_nonneg _) hV 2
      have hK₂ := pow_le_pow_left₀ (abs_nonneg _) hK 2
      simp only [sq_abs,mul_pow] at hV₂ hK₂
      change (L v)^2+(L (K v))^2≤_
      calc
        _ ≤ ‖L‖^2*‖v‖^2+‖L‖^2*(‖K‖^2*‖v‖^2) := add_le_add hV₂ hK₂
        _ = _ := by change _=‖L‖^2*(1+‖K‖^2)*‖v‖^2; ring
    calc
      _ ≤ ∑ i,(‖nativeBishopCRCoord b i‖^2*(1+‖K‖^2))*‖v‖^2 :=
        Finset.sum_le_sum (fun i _=>hTerm i)
      _ ≤ _ := by rw [←Finset.sum_mul,add_mul,one_mul]; linarith [sq_nonneg ‖v‖]

theorem native_bishop_CR_frozen_metric_add_le
    (b : Module.Basis ι ℝ F) (K : F→L[ℝ]F) (v w : F) :
    nativeBishopCRMetricSquare b K (v+w)≤
      2*nativeBishopCRMetricSquare b K v+2*nativeBishopCRMetricSquare b K w := by
  unfold nativeBishopCRMetricSquare
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let L := nativeBishopCRCoord b i
  change nativeBishopCRMetricTerm L K (v+w)≤
    2*nativeBishopCRMetricTerm L K v+2*nativeBishopCRMetricTerm L K w
  simp only [nativeBishopCRMetricTerm,map_add]
  nlinarith only [sq_nonneg (L v-L w),sq_nonneg (L (K v)-L (K w))]

#print axioms native_bishop_CR_frozen_metric_bounds
#print axioms native_bishop_CR_frozen_metric_add_le
end CannasHarness.Smooth.Ch11HoferNativeBubble
