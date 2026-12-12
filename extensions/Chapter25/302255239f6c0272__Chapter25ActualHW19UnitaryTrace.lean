import CannasHarness.Chapter25ActualHW19UnitaryLinear
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The real positive trace identification, and the distinction between the
literal printed matrix and the sign required by the printed Hamiltonians. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator BigOperators
open ContinuousLinearMap
namespace CannasHarness.Smooth.Ch25HW19Unitary
open scoped CannasHarness.Smooth.Ch25HW19Unitary
attribute [local instance] matrixFiniteReal

variable {ι : Type} [Fintype ι]
local notation "M" => Matrix ι ι ℂ
local notation "V" => (ι → ℂ)
local notation "K" => UnitaryModel ι

local notation "D" => (K →L[ℝ] ℝ)
local instance : NormedAddCommGroup K :=
  (skewAdjoint.submodule ℝ M).normedAddCommGroup
local instance : NormedSpace ℝ K :=
  inferInstanceAs (NormedSpace ℝ ↥(skewAdjoint.submodule ℝ M))
local instance : NormedAddCommGroup D :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ D :=
  ContinuousLinearMap.toNormedSpace


def tracePositive (A B : M) : ℝ := (Matrix.trace (Aᴴ * B)).re

theorem tracePositive_is_real_on_skew (X Y : K) :
    (Matrix.trace ((X:M)ᴴ * (Y:M))).im = 0 := by
  have h : star (Matrix.trace ((X:M)ᴴ * (Y:M))) = Matrix.trace ((X:M)ᴴ * (Y:M)) := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      skew_coe_adj X,skew_coe_adj Y,Matrix.trace_mul_comm,Matrix.mul_neg,Matrix.neg_mul]
  have he := congrArg Complex.im h
  simp only [Complex.star_def,Complex.conj_im] at he
  linarith

theorem tracePositive_symmetric (X Y : K) : tracePositive (X:M) (Y:M) = tracePositive (Y:M) (X:M) := by
  unfold tracePositive
  rw [skew_coe_adj X,skew_coe_adj Y,Matrix.neg_mul,Matrix.neg_mul,
    Matrix.trace_neg,Matrix.trace_neg,Matrix.trace_mul_comm]

def traceBilinear : K →ₗ[ℝ] K →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => tracePositive (X:M) (Y:M)
      map_add' := by
        intro Y Z
        change tracePositive (X:M) ((Y:M)+(Z:M)) =
          tracePositive (X:M) (Y:M) + tracePositive (X:M) (Z:M)
        simp only [tracePositive,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
      map_smul' := by
        intro c Y
        change tracePositive (X:M) (c • (Y:M)) = c * tracePositive (X:M) (Y:M)
        simp only [tracePositive,Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re,smul_eq_mul] }
  map_add' := by
    intro X Y
    apply LinearMap.ext
    intro Z
    change tracePositive ((X:M)+(Y:M)) (Z:M) = tracePositive (X:M) (Z:M) + tracePositive (Y:M) (Z:M)
    simp only [tracePositive,Matrix.conjTranspose_add,Matrix.add_mul,Matrix.trace_add,Complex.add_re]
  map_smul' := by
    intro c X
    apply LinearMap.ext
    intro Y
    change tracePositive (c • (X:M)) (Y:M) = c * tracePositive (X:M) (Y:M)
    simp only [tracePositive,Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,
      Matrix.trace_smul,Complex.smul_re,smul_eq_mul]

/-- The actual map to the continuous dual induced by trace(A*B). -/
def traceDual : K →L[ℝ] (K →L[ℝ] ℝ) := by
  let E : (K →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (K →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let L : K →ₗ[ℝ] (K →L[ℝ] ℝ) := E.toLinearMap.comp (traceBilinear (ι := ι))
  exact (LinearMap.toContinuousLinearMap :
    (K →ₗ[ℝ] (K →L[ℝ] ℝ)) ≃ₗ[ℝ] (K →L[ℝ] (K →L[ℝ] ℝ))) L

@[simp] theorem traceDual_apply (X Y : K) : traceDual X Y = tracePositive (X:M) (Y:M) := rfl

theorem tracePositive_self_eq_sum (A : M) :
    tracePositive A A = ∑ i, ∑ j, Complex.normSq (A j i) := by
  simp only [tracePositive,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]

theorem tracePositive_self_eq_zero (A : M) (h : tracePositive A A = 0) : A = 0 := by
  rw [tracePositive_self_eq_sum] at h
  have hcol i : (∑ j, Complex.normSq (A j i)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
      Complex.normSq_nonneg (A j i))).mp h i (Finset.mem_univ i)
  ext i j
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (A k j))).mp
      (hcol j) i (Finset.mem_univ i))

theorem tracePositive_self_pos {A : M} (hA : A ≠ 0) : 0 < tracePositive A A := by
  apply lt_of_le_of_ne
  · rw [tracePositive_self_eq_sum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A j i)
  · intro h
    exact hA (tracePositive_self_eq_zero _ h.symm)

theorem traceDual_bijective : Function.Bijective (traceDual (ι := ι)) := by
  have hi : Function.Injective (traceDual (ι := ι)) := by
    intro X Y h
    have h0 : traceDual (X-Y) = 0 := by rw [map_sub,h,sub_self]
    have he : tracePositive ((X-Y:K):M) ((X-Y:K):M) = 0 :=
      by simpa only [traceDual_apply,_root_.zero_apply] using
        congrArg (fun A : K →L[ℝ] ℝ => A (X-Y)) h0
    have hh : X-Y = 0 := Subtype.ext (tracePositive_self_eq_zero _ he)
    exact sub_eq_zero.mp hh
  have heq : Module.finrank ℝ K = Module.finrank ℝ (K →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (K →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (K →L[ℝ] ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq : Module.finrank ℝ (Module.Dual ℝ K) = _).symm
  let f : K →ₗ[ℝ] (K →L[ℝ] ℝ) := (traceDual (ι := ι)).toLinearMap
  have hf : Function.Injective f := hi
  have hfs' : Function.Injective f ↔ Function.Surjective f :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq (f := f)
  have hfs : Function.Surjective f := hfs'.mp hf
  exact ⟨hi,hfs⟩

def traceDualEquiv : K ≃L[ℝ] (K →L[ℝ] ℝ) := by
  let e : K ≃ₗ[ℝ] (K →L[ℝ] ℝ) := LinearEquiv.ofBijective (traceDual (ι := ι)).toLinearMap
    (traceDual_bijective (ι := ι))
  exact e.toContinuousLinearEquiv

def vectorOuterBilin : V →L[ℝ] V →L[ℝ] M := by
  let L : V →ₗ[ℝ] V →ₗ[ℝ] M :=
    { toFun := fun z =>
        { toFun := Matrix.vecMulVec z
          map_add' := Matrix.vecMulVec_add z
          map_smul' := fun c w => Matrix.vecMulVec_smul c z w }
      map_add' := fun z w => LinearMap.ext (fun v => Matrix.add_vecMulVec z w v)
      map_smul' := fun c z => LinearMap.ext (fun v => Matrix.smul_vecMulVec c z v) }
  exact ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] M) ≃ₗ[ℝ] (V →L[ℝ] M)).toLinearMap.comp
    L).toContinuousLinearMap

def vectorOuter (z : V) : M := Matrix.vecMulVec z (star z)

omit [Fintype ι] in
theorem vectorOuter_selfAdjoint (z : V) : (vectorOuter z)ᴴ = vectorOuter z := by
  unfold vectorOuter
  rw [Matrix.conjTranspose_vecMulVec,star_star]

theorem vectorOuter_smooth : ContDiff ℝ ∞ (vectorOuter (ι := ι)) := by
  let s : V →L[ℝ] V := (starL' ℝ : V ≃L[ℝ] V).toContinuousLinearMap
  exact vectorOuterBilin.contDiff.clm_apply s.contDiff

theorem trace_vectorOuter_mul (z : V) (X : M) :
    Matrix.trace (vectorOuter z * X) = vectorHerm z (X *ᵥ z) := by
  rw [vectorOuter,Matrix.vecMulVec_mul,Matrix.trace_vecMulVec,vectorHerm,Matrix.dotProduct_mulVec,
    dotProduct_comm]

def matrixRankMoment (c : ℝ) (z : V) : K :=
  ⟨((c:ℂ)*Complex.I) • vectorOuter z,by
    change star (((c:ℂ)*Complex.I) • vectorOuter z) = -(((c:ℂ)*Complex.I) • vectorOuter z)
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,vectorOuter_selfAdjoint]
    have hc : star ((c:ℂ)*Complex.I) = -((c:ℂ)*Complex.I) := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [hc,neg_smul]⟩

theorem matrixRankMoment_coe (c : ℝ) (z : V) :
    (matrixRankMoment c z : M) = ((c:ℂ)*Complex.I) • vectorOuter z := rfl

theorem matrixRankMoment_trace (c : ℝ) (z : V) (X : K) :
    Matrix.trace ((matrixRankMoment c z : M)ᴴ * (X:M)) =
      (-((c:ℂ)*Complex.I)) * vectorHerm z ((X:M) *ᵥ z) := by
  rw [← Matrix.star_eq_conjTranspose,skew_coe_star,matrixRankMoment_coe,← neg_smul,
    Matrix.smul_mul,Matrix.trace_smul,trace_vectorOuter_mul]
  rfl

/-- Real nondegenerate trace identification yields +c times the displayed
imaginary part, not its negative. -/
theorem traceDual_rankMoment_apply (c : ℝ) (z : V) (X : K) :
    traceDual (matrixRankMoment c z) X = c * (vectorHerm z ((X:M) *ᵥ z)).im := by
  rw [traceDual_apply,tracePositive,matrixRankMoment_trace]
  simp only [Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem matrixRankMoment_smooth (c : ℝ) : ContDiff ℝ ∞ (matrixRankMoment c (ι := ι)) := by
  have hm : ContDiff ℝ ∞ (fun z : V => ((c:ℂ)*Complex.I) • vectorOuter z) :=
    (contDiff_const : ContDiff ℝ ∞ (fun _ : V => (c:ℂ)*Complex.I)).smul vectorOuter_smooth
  have he : (skewProject ι) ∘ (fun z : V => ((c:ℂ)*Complex.I) • vectorOuter z) =
      matrixRankMoment c := funext (fun z => skewProject_of_skew (matrixRankMoment c z))
  rw [←he]
  exact (skewProject ι).contDiff.comp hm

section equivariance
variable [DecidableEq ι]
local notation "U" => Matrix.unitaryGroup ι ℂ

theorem matrixRankMoment_conjugation (c : ℝ) (g : U) (z : V) :
    (matrixRankMoment c ((g:M) *ᵥ z) : M) = (g:M) * (matrixRankMoment c z : M) * (g:M)ᴴ := by
  simp only [matrixRankMoment_coe,vectorOuter,Matrix.star_mulVec,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]

theorem tracePositive_conjugation (g : U) (A B : M) :
    tracePositive ((g:M)*A*(g:M)ᴴ) B = tracePositive A ((g:M)ᴴ * B * (g:M)) := by
  unfold tracePositive
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (g:M)]
  simp only [Matrix.mul_assoc]
end equivariance

#print axioms tracePositive_is_real_on_skew
#print axioms tracePositive_symmetric
#print axioms tracePositive_self_pos
#print axioms traceDual_bijective
#print axioms vectorOuter_smooth
#print axioms trace_vectorOuter_mul
#print axioms traceDual_rankMoment_apply
#print axioms matrixRankMoment_smooth
#print axioms matrixRankMoment_conjugation
#print axioms tracePositive_conjugation
end CannasHarness.Smooth.Ch25HW19Unitary
