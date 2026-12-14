import CannasHarness.Chapter16ActualKahlerTopExteriorExpansion
import CannasHarness.Chapter16ActualKahlerPositiveDeterminant

/-! The actual canonical complex first/second slot frame and the
literal h determinant. No Pfaffian-square argument is used: both
the determinant and the orientation sign are computed directly. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2100000

noncomputable section
open Set Function Matrix Equiv
open scoped Manifold ContDiff BigOperators Matrix ComplexConjugate

namespace CannasHarness.Ch16KahlerTop
open Chapter14ActualComplexification Ch17ActualKahlerChart Ch17ActualKahlerProduct

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
local notation "V" => KahlerCoord n
local notation "Slots" => KahlerPairSlots n
local notation "HMat" => Matrix (Fin n) (Fin n) ℂ

def kahlerPairCoefficientMatrix (H : HMat) : Matrix Slots Slots ℂ :=
  fun r s => if r.2 then (if s.2 then H s.1 r.1 else 0)
    else (if s.2 then 0 else (1 : HMat) r.1 s.1)

def kahlerPairSlotsSplit (n : ℕ) : KahlerPairSlots n ≃ Fin n ⊕ Fin n where
  toFun s := if s.2 then Sum.inr s.1 else Sum.inl s.1
  invFun s := s.elim (fun j => (j,false)) (fun j => (j,true))
  left_inv := by rintro ⟨j,b⟩; cases b <;> rfl
  right_inv := by intro s; cases s <;> rfl

theorem kahlerPairCoefficientMatrix_det (H : HMat) :
    (kahlerPairCoefficientMatrix H).det = H.det := by
  let e := (kahlerPairSlotsSplit n).symm
  have hex : (kahlerPairCoefficientMatrix H).submatrix e e =
      Matrix.fromBlocks (1 : HMat) 0 0 H.transpose := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [← Matrix.det_submatrix_equiv_self e,hex,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,one_mul,Matrix.det_transpose]

theorem kahler_weighted_covector_matrix (H : HMat) (x : Slots → Cx V) :
    cxCovectorMatrix (kahlerInterleavedCovectors kahlerTopDz (kahlerTopWeightedDbar H)) x =
      cxCovectorMatrix (kahlerInterleavedCovectors kahlerTopDz kahlerTopDbar) x *
        kahlerPairCoefficientMatrix H := by
  ext i s
  rcases s with ⟨j,b⟩
  cases b
  · simp [cxCovectorMatrix,kahlerInterleavedCovectors,Matrix.mul_apply,
      Fintype.sum_prod_type,kahlerPairCoefficientMatrix,Matrix.one_apply]
  · simp [cxCovectorMatrix,kahlerInterleavedCovectors,kahlerTopWeightedDbar,kahlerWeightedCovector_eval,Matrix.mul_apply,
      Fintype.sum_prod_type,kahlerPairCoefficientMatrix,mul_comm]

theorem nativeKahlerTrueTopExterior_printed_formula (K : NativeKahlerTensor V M) (a : M) (z : V) :
    nativeKahlerTrueTopExterior K a z =
      ((Nat.factorial n : ℂ) * (Complex.I / 2)^n * (nativeBookHermitian K a z).det) •
        cxDetWedge (kahlerInterleavedCovectors kahlerTopDz kahlerTopDbar) := by
  apply AlternatingMap.ext
  intro x
  rw [nativeKahlerTrueTopExterior_weighted_det]
  simp only [AlternatingMap.smul_apply,smul_eq_mul,cx_det_wedge_apply,
    kahler_weighted_covector_matrix,Matrix.det_mul,kahlerPairCoefficientMatrix_det]
  ring

def kahlerChartInterleavedRealFrame (s : Slots) : V :=
  if s.2 then Complex.I • kahlerCoordinate s.1 else kahlerCoordinate s.1

def kahlerChartInterleavedCoordinates (n : ℕ) : KahlerCoord n ≃ₗ[ℝ] (KahlerPairSlots n → ℝ) where
  toFun z s := if s.2 then (z s.1).im else (z s.1).re
  invFun x j := ⟨x (j,false),x (j,true)⟩
  left_inv z := funext fun _ => rfl
  right_inv x := by funext s; obtain ⟨j,b⟩ := s; cases b <;> rfl
  map_add' z w := by
    funext s; obtain ⟨j,b⟩ := s; cases b <;> rfl
  map_smul' r z := by
    funext s
    obtain ⟨j,b⟩ := s
    cases b <;> simp

def kahlerChartComplexOrientationBasis (n : ℕ) : Module.Basis (KahlerPairSlots n) ℝ (KahlerCoord n) :=
  (Pi.basisFun ℝ (KahlerPairSlots n)).map (kahlerChartInterleavedCoordinates n).symm

theorem kahlerChartComplexOrientationBasis_is_frame (s : Slots) :
    kahlerChartComplexOrientationBasis n s = kahlerChartInterleavedRealFrame s := by
  rw [kahlerChartComplexOrientationBasis,Module.Basis.map_apply,Pi.basisFun_apply]
  obtain ⟨j,b⟩ := s
  funext i
  by_cases hi : i = j
  · subst i
    cases b <;> apply Complex.ext <;>
      simp [kahlerChartInterleavedCoordinates,kahlerChartInterleavedRealFrame,
        kahlerCoordinate]
  · cases b <;> apply Complex.ext <;>
      simp [kahlerChartInterleavedCoordinates,kahlerChartInterleavedRealFrame,
        kahlerCoordinate,hi]

def kahlerFrameNormalizationBlock : Matrix Bool Bool ℂ :=
  fun a b => if a then if b then -Complex.I else Complex.I else 1

theorem kahlerFrameNormalizationBlock_det : kahlerFrameNormalizationBlock.det = -2 * Complex.I := by
  have h : kahlerFrameNormalizationBlock.submatrix finTwoEquiv finTwoEquiv =
      !![(1 : ℂ),1;Complex.I,-Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv,h,Matrix.det_fin_two_of]
  ring

theorem kahler_native_dz_dbar_frame_det :
    cxDetWedge (kahlerInterleavedCovectors kahlerTopDz kahlerTopDbar)
      (realLift V ∘ kahlerChartInterleavedRealFrame) = (-2 * Complex.I)^n := by
  rw [cx_det_wedge_apply]
  let e := Equiv.prodComm Bool (Fin n)
  have he : (cxCovectorMatrix (kahlerInterleavedCovectors kahlerTopDz kahlerTopDbar)
        (realLift V ∘ kahlerChartInterleavedRealFrame)).submatrix e e =
      Matrix.blockDiagonal (fun _ : Fin n => kahlerFrameNormalizationBlock) := by
    ext s t
    obtain ⟨b,i⟩ := s
    obtain ⟨c,j⟩ := t
    by_cases h : i = j
    · subst j
      cases b <;> cases c <;>
        simp [e,cxCovectorMatrix,kahlerInterleavedCovectors,kahlerFrameNormalizationBlock,
          kahlerChartInterleavedRealFrame,kahlerTopDz,kahlerTopDbar,
          nativeKahlerDz_realValue,nativeKahlerDzbar_realValue,kahlerCoordinate]
    · cases b <;> cases c <;>
        simp [e,cxCovectorMatrix,kahlerInterleavedCovectors,
          kahlerChartInterleavedRealFrame,kahlerTopDz,kahlerTopDbar,
          nativeKahlerDz_realValue,nativeKahlerDzbar_realValue,kahlerCoordinate,
          h,Ne.symm h,Matrix.blockDiagonal_apply]
  rw [← Matrix.det_submatrix_equiv_self e,he,Matrix.det_blockDiagonal]
  simp [kahlerFrameNormalizationBlock_det,Finset.prod_const]

theorem nativeKahlerTrueTopExterior_frame_value (K : NativeKahlerTensor V M) (a : M) (z : V) :
    nativeKahlerTrueTopExterior K a z (realLift V ∘ kahlerChartInterleavedRealFrame) =
      (Nat.factorial n : ℂ) * (nativeBookHermitian K a z).det := by
  rw [nativeKahlerTrueTopExterior_printed_formula,AlternatingMap.smul_apply,smul_eq_mul,
    kahler_native_dz_dbar_frame_det]
  have h : (Complex.I/2) * (-2 * Complex.I) = 1 := calc
    _ = -(Complex.I * Complex.I) := by ring
    _ = _ := by rw [Complex.I_mul_I,neg_neg]
  calc
    _ = (Nat.factorial n : ℂ) * (nativeBookHermitian K a z).det *
        ((Complex.I/2) * (-2 * Complex.I))^n := by
      rw [mul_pow (Complex.I/2) (-2 * Complex.I) n]
      ac_rfl
    _ = _ := by rw [h,one_pow,mul_one]

/-- The same top tensor restricted to the actual real model, with
the real-valued alternating-map type (not only an evaluation formula). -/
def kahlerTopRealRestriction (F : KahlerTopAlt n (Cx V)) : V [⋀^Slots]→ₗ[ℝ] ℝ where
  toFun v := (F (realLift V ∘ v)).re
  map_update_add' := by
    intro _ v i x y
    have hc (z : V) : realLift V ∘ update v i z = update (realLift V ∘ v) i (realLift V z) := by
      funext j
      by_cases h : j = i <;> simp [h]
    change (F (realLift V ∘ update v i (x+y))).re =
      (F (realLift V ∘ update v i x)).re + (F (realLift V ∘ update v i y)).re
    rw [hc,hc,hc,map_add,F.map_update_add,Complex.add_re]
  map_update_smul' := by
    intro _ v i c x
    have hc (z : V) : realLift V ∘ update v i z = update (realLift V ∘ v) i (realLift V z) := by
      funext j
      by_cases h : j = i <;> simp [h]
    have hs : (c : ℂ) • realLift V x = c • realLift V x := by
      change (algebraMap ℝ ℂ c) • realLift V x = c • realLift V x
      exact algebraMap_smul ℂ c _
    change (F (realLift V ∘ update v i (c • x))).re =
      c * (F (realLift V ∘ update v i x)).re
    rw [hc,hc,map_smul,← hs,F.map_update_smul]
    change ((c : ℂ) * F (update (realLift V ∘ v) i (realLift V x))).re = _
    simp [Complex.mul_re]
  map_eq_zero_of_eq' := by
    intro v i j h hne
    have hF := F.map_eq_zero_of_eq (realLift V ∘ v) (congrArg (realLift V) h) hne
    change (F (realLift V ∘ v)).re = 0
    simp [hF]

def nativeKahlerRealTopExterior (K : NativeKahlerTensor V M) (a : M) (z : V) :
    V [⋀^Slots]→ₗ[ℝ] ℝ := kahlerTopRealRestriction (nativeKahlerTrueTopExterior K a z)

theorem nativeKahlerRealTopExterior_frame_value (K : NativeKahlerTensor V M) (a : M) (z : V) :
    nativeKahlerRealTopExterior K a z (kahlerChartComplexOrientationBasis n) =
      (Nat.factorial n : ℝ) * (nativeBookHermitian K a z).det.re := by
  have h : (kahlerChartComplexOrientationBasis n : Slots → V) = kahlerChartInterleavedRealFrame :=
    funext kahlerChartComplexOrientationBasis_is_frame
  rw [h]
  change (nativeKahlerTrueTopExterior K a z (realLift V ∘ kahlerChartInterleavedRealFrame)).re = _
  rw [nativeKahlerTrueTopExterior_frame_value]
  simp [Complex.mul_re]

theorem nativeKahlerRealTopExterior_positive_orientation (K : NativeKahlerTensor V M) (a : M) (z : V)
    (hz : z ∈ (chartAt V a).target) :
    0 < nativeKahlerRealTopExterior K a z (kahlerChartComplexOrientationBasis n) := by
  rw [nativeKahlerRealTopExterior_frame_value]
  exact mul_pos (by exact_mod_cast Nat.factorial_pos n)
    (nativeKahler_printed_det_real_positive K a z hz).2

#print axioms kahlerPairCoefficientMatrix_det
#print axioms kahler_weighted_covector_matrix
#print axioms nativeKahlerTrueTopExterior_printed_formula
#print axioms kahlerChartComplexOrientationBasis_is_frame
#print axioms kahlerFrameNormalizationBlock_det
#print axioms kahler_native_dz_dbar_frame_det
#print axioms nativeKahlerTrueTopExterior_frame_value
#print axioms nativeKahlerRealTopExterior_frame_value
#print axioms nativeKahlerRealTopExterior_positive_orientation

end CannasHarness.Ch16KahlerTop
