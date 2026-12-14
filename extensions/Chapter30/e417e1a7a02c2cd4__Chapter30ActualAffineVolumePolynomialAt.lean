import CannasHarness.Chapter30ActualNativeOrientedTopRatio
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-! Explicit pointwise coefficients of the true normalized top tensor.
The normalization is exactly the previous paired alternatization
1/(2^m m!), not an independently chosen orientation or polynomial. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Topology Manifold Module Polynomial
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Smooth.Ch30NativeVolume
open Ch30ActualTopWedge

variable {m : ℕ} {Q : Type*} [TopologicalSpace Q]
  [ChartedSpace (RealCoordinates (2*m)) Q] [IsManifold 𝓘(ℝ,RealCoordinates (2*m)) ∞ Q]
local notation "ES" => RealCoordinates (2*m)

def actualNativeAffineTopPairs (w : SymplecticForm ES Q) (β : Form ES Q 2) (q : Q)
    (σ : Equiv.Perm (Fin m×Bool)) (i : Fin m) : Polynomial ℝ :=
  let b := actualLiouvilleOrderedBasis m ∘ actualPairedChartOrder m
  C (w.form q ![b (σ (i,false)),b (σ (i,true))]) -
    X * C (β q ![b (σ (i,false)),b (σ (i,true))])

/-- An actual polynomial at a genuine native point. For a symplectic
affine member its evaluation is the intrinsic signed volume ratio,
as identified below. -/
def actualNativeAffineNormalizedVolumePolynomialAt
    (w : SymplecticForm ES Q) (β : Form ES Q 2) (q : Q) : Polynomial ℝ :=
  let D := actualOriginalSmoothSymplecticVolume w q (actualLiouvilleOrderedBasis m)
  let K : ℝ := (((2:ℝ)^(Fintype.card (Fin m))) *
    (Nat.factorial (Fintype.card (Fin m)) : ℝ))⁻¹
  C (K / D) * ∑ σ : Equiv.Perm (Fin m×Bool),
    C (((Equiv.Perm.sign σ : ℤ) : ℝ)) * ∏ i : Fin m,actualNativeAffineTopPairs w β q σ i

local notation "Ppt" => actualNativeAffineNormalizedVolumePolynomialAt

theorem actual_native_affine_top_point_polynomial_degree
    (w : SymplecticForm ES Q) (β : Form ES Q 2) (q : Q) :
    (Ppt w β q).natDegree≤m := by
  have hL (σ : Equiv.Perm (Fin m×Bool)) (i : Fin m) :
      (actualNativeAffineTopPairs w β q σ i).natDegree≤1 := by
    unfold actualNativeAffineTopPairs
    dsimp only
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simp)
  unfold actualNativeAffineNormalizedVolumePolynomialAt
  dsimp only
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _=> ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin m,(1:ℕ) := Finset.sum_le_sum fun i _=>hL σ i
    _ = m := by simp

theorem actual_native_affine_top_point_polynomial_eval
    (w : SymplecticForm ES Q) (β : Form ES Q 2) (q : Q) (t : ℝ)
    (h : (w.form-t • β).IsSymplectic) :
    (Ppt w β q).eval t =
      actualOrientedTopRatio w (actualOriginalSmoothSymplecticVolume
        (⟨w.form-t • β,h⟩ : SymplecticForm ES Q)) q := by
  let A : SymplecticForm ES Q := ⟨w.form-t • β,h⟩
  let B := actualLiouvilleOrderedBasis m
  let b : Fin m×Bool→ES := B ∘ actualPairedChartOrder m
  let D := actualOriginalSmoothSymplecticVolume w q B
  let K : ℝ := (((2:ℝ)^(Fintype.card (Fin m))) *
    (Nat.factorial (Fintype.card (Fin m)) : ℝ))⁻¹
  have hR : actualOriginalSmoothSymplecticVolume A q B = K *
      ∑ σ : Equiv.Perm (Fin m×Bool), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin m,A.form q ![b (σ (i,false)),b (σ (i,true))] := by
    change (actualOriginalSmoothSymplecticVolume A q).toAlternatingMap B = _
    rw [actual_original_symplectic_volume_exact_intrinsic]
    change actualNormalizedPairedTopWedge
      (actualAlternatingTwoBilin (A.form q).toAlternatingMap) b = _
    rw [actual_normalized_paired_top_wedge_sum]
    simp only [K,actual_alternating_two_bilin_apply,Units.smul_def,zsmul_eq_mul]
    rfl
  have hK : (Ppt w β q).eval t = (K/D) *
      ∑ σ : Equiv.Perm (Fin m×Bool), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin m,A.form q ![b (σ (i,false)),b (σ (i,true))] := by
    unfold actualNativeAffineNormalizedVolumePolynomialAt
    simp only [eval_mul,eval_C,eval_finsetSum,eval_prod]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp [actualNativeAffineTopPairs,A,b,B,Pi.sub_apply,Pi.smul_apply,
      ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
    ring
  change (Ppt w β q).eval t=actualOriginalSmoothSymplecticVolume A q B / D
  rw [hR,hK]
  ring

/-- The flat curvature specialization is literally the constant
polynomial 1 at every genuine point, including m=0. -/
theorem actual_native_zero_curvature_top_point_polynomial
    (w : SymplecticForm ES Q) (q : Q) :
    Ppt w (0:Form ES Q 2) q=1 := by
  apply Polynomial.funext
  intro t
  have h : (w.form-t • (0:Form ES Q 2)).IsSymplectic := by
    simpa only [smul_zero,sub_zero] using w.isSymplectic
  rw [actual_native_affine_top_point_polynomial_eval w 0 q t h,eval_one]
  have hw : (⟨w.form-t • (0:Form ES Q 2),h⟩ : SymplecticForm ES Q)=w := by
    cases w
    congr
    simp
  rw [hw,actual_oriented_top_ratio_reference]

#print axioms actual_native_affine_top_point_polynomial_degree
#print axioms actual_native_affine_top_point_polynomial_eval
#print axioms actual_native_zero_curvature_top_point_polynomial
end CannasHarness.Smooth.Ch30NativeVolume
