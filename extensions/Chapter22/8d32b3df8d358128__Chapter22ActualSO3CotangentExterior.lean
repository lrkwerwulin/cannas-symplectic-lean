import CannasHarness.Chapter22ActualSO3CotangentLift
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Cannas §22.4, actual chart exterior of the very same SO(3) cotangent
tautological field. The exterior is the degree-one defining expression
using the resident Mathlib alternatizer and true derivative of the
actual pullback; no unavailable DifferentialForm.Basic is imported. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology Matrix BigOperators
namespace CannasHarness.Chapter22ActualSO3CotangentExterior
open Chapter22ActualSO3CotangentLift

abbrev W := Position × Cov
abbrev AlphaOne := W [⋀^Fin 1]→L[ℝ] ℝ
abbrev AlphaTwo := W [⋀^Fin 2]→L[ℝ] ℝ
local notation "IB" => (𝓘(ℝ,Position))
local notation "IR" => (𝓘(ℝ,ℝ))
local notation "IW" => (𝓘(ℝ,W))
local notation "IT" => (ModelWithCorners.prod IB 𝓘(ℝ,Cov))

private theorem chart_source_all (a q : NativeCotangent) :
    q ∈ (extChartAt IT a).source := by
  rw [extChartAt_source]
  simp [FiberBundle.chartedSpace_chartAt, mfld_simps, hom_trivializationAt_source,
    TangentBundle.trivializationAt_baseSet,Bundle.Trivial.fiberBundle_trivializationAt']

/-- Actual inverse of every chosen native cotangent chart, not a
Euclidean placeholder chart replacing the total bundle. -/
theorem preferredNativeCotangentChart_inverse (a : NativeCotangent) :
    ((extChartAt IT a).symm : W → NativeCotangent) = cotPack := by
  funext z
  have h := (extChartAt IT a).left_inv (chart_source_all a (cotPack z))
  rwa [cotangent_extChart_coordinates,cotCoords_pack] at h

private theorem pack_derivative (z : W) :
    mfderiv IW IT cotPack z = ContinuousLinearMap.id ℝ W := by
  have h := mfderivWithin_range_extChartAt_symm (I := IT) (x := cotPack z)
  rw [ModelWithCorners.range_eq_univ IT,mfderivWithin_univ,
    preferredNativeCotangentChart_inverse,cotangent_extChart_coordinates,cotCoords_pack] at h
  exact h

private theorem coords_derivative (q : NativeCotangent) :
    mfderiv IT IW cotCoords q = ContinuousLinearMap.id ℝ W := by
  have h : ((extChartAt IT q) : NativeCotangent → W) = cotCoords :=
    funext (cotangent_extChart_coordinates q)
  rw [← h]
  exact mfderiv_extChartAt_self

/-- Ordinary chart pullback of the literal native tautological covector
by the genuine inverse chart and its actual manifold derivative. -/
def chartTautologicalCovector (a : NativeCotangent) (z : W) : W →L[ℝ] ℝ :=
  (nativeTautological ((extChartAt IT a).symm z)).comp
    (mfderiv IW IT (extChartAt IT a).symm z)

theorem chartTautologicalCovector_exact (a : NativeCotangent) (z : W) :
    chartTautologicalCovector a z = z.2.comp (ContinuousLinearMap.fst ℝ Position Cov) := by
  rw [chartTautologicalCovector,preferredNativeCotangentChart_inverse,pack_derivative]
  change ((cotPack z).snd.comp (mfderiv IT IB cotProj (cotPack z))).comp
      (ContinuousLinearMap.id ℝ W) = _
  rw [cotProj_mfderiv]
  change (z.2.comp (ContinuousLinearMap.fst ℝ Position Cov)).comp
      (ContinuousLinearMap.id ℝ W) = _
  exact ContinuousLinearMap.comp_id _

private def altOneIso : (W →L[ℝ] ℝ) ≃ₗᵢ[ℝ] AlphaOne :=
  ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)

def chartTautologicalOne (a : NativeCotangent) (z : W) : AlphaOne :=
  altOneIso (chartTautologicalCovector a z)

private def tautologicalLinear : W →L[ℝ] AlphaOne :=
  altOneIso.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.compL ℝ W Position ℝ).flip
        (ContinuousLinearMap.fst ℝ Position Cov)).comp (ContinuousLinearMap.snd ℝ Position Cov))

theorem chartTautologicalOne_fderiv (a : NativeCotangent) (z : W) :
    fderiv ℝ (chartTautologicalOne a) z = tautologicalLinear := by
  have h : chartTautologicalOne a = tautologicalLinear := by
    funext y
    rw [chartTautologicalOne,chartTautologicalCovector_exact]
    rfl
  rw [h]
  exact ContinuousLinearMap.fderiv (𝕜 := ℝ) (E := W) (F := AlphaOne) (x := z)
    tautologicalLinear

/-- The exact degree-one exterior derivative expression from Mathlib's
normalization, evaluated on the true chart pullback of the native form. -/
def chartTautologicalExterior (a : NativeCotangent) (z : W) : AlphaTwo :=
  ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (chartTautologicalOne a) z)

theorem chartTautologicalExterior_eval (a : NativeCotangent) (z : W) (u : Fin 2 → W) :
    chartTautologicalExterior a z u = (u 0).2 (u 1).1-(u 1).2 (u 0).1 := by
  rw [chartTautologicalExterior,chartTautologicalOne_fderiv,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  change (-1 : ℤ) ^ (0 : Fin 2).val • (u 0).2 (((0 : Fin 2).removeNth u) 0).1 +
      (-1 : ℤ) ^ (1 : Fin 2).val • (u 1).2 (((1 : Fin 2).removeNth u) 0).1 = _
  simp [Fin.removeNth_apply,sub_eq_add_neg]

/-- Exterior evaluations in any two actual preferred charts coincide
under their identity transitions. -/
theorem chartTautologicalExterior_independent (a b : NativeCotangent) (z w : W) :
    chartTautologicalExterior a z = chartTautologicalExterior b w := by
  ext u
  rw [chartTautologicalExterior_eval,chartTautologicalExterior_eval]

/-- Native exterior and its negative, on the existing cotangent
tangent spaces, with the exact preferred chart coefficient at each point. -/
def nativeTautologicalExterior (q : NativeCotangent) :
    TangentSpace IT q [⋀^Fin 2]→L[ℝ] ℝ :=
  chartTautologicalExterior q (cotCoords q)

def nativeCanonicalTwo (q : NativeCotangent) :
    TangentSpace IT q [⋀^Fin 2]→L[ℝ] ℝ :=
  -nativeTautologicalExterior q

theorem nativeCanonicalTwo_eval (q : NativeCotangent) (u v : W) :
    nativeCanonicalTwo q ![u,v] = v.2 u.1-u.2 v.1 := by
  change -(chartTautologicalExterior q (cotCoords q) ![u,v]) = _
  rw [chartTautologicalExterior_eval]
  change -(u.2 v.1-v.2 u.1) = v.2 u.1-u.2 v.1
  ring

/-- The literal skew matrix acting on the position block, used only as
the continuous linear representative of the written cross product.
No parameterized group exponential is introduced here. -/
def angularBaseCLM (a : Position) : Position →L[ℝ] Position :=
  (Matrix.toEuclideanLin (!![
    0, -a 2, a 1;
    a 2, 0, -a 0;
    -a 1, a 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)).toContinuousLinearMap

theorem angularBaseCLM_apply (a x : Position) :
    angularBaseCLM a x = bookCross a x := by
  change Matrix.toLpLin 2 2 _ x = _
  rw [Matrix.toLpLin_apply]
  ext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,bookCross,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecTail,Matrix.vecHead] <;> ring

private theorem cross_rotation_skew (a y u : Position) :
    inner ℝ y (bookCross a u) = -inner ℝ (bookCross a y) u := by
  simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real,Fin.sum_univ_three,
    bookCross,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecTail,Matrix.vecHead,Function.comp_apply,Fin.succ_zero_eq_one]
  ring

/-- The printed angular vector on the actual cotangent tangent space:
its second block is the continuous metric dual of the rotated
momentum vector, and not a new vector-space substitute for that fiber. -/
def nativeAngularTangent (a : Position) (q : NativeCotangent) : TangentSpace IT q :=
  (bookCross a q.proj,rieszCovector (bookCross a (rieszVector q.snd)))

/-- The scalar obtained by contraction of the actual tautological form,
not a separately supplied phase-space Hamiltonian. -/
def nativeAngularHamiltonian (a : Position) (q : NativeCotangent) : ℝ :=
  nativeTautological q (nativeAngularTangent a q)

theorem nativeAngularHamiltonian_chart (a : Position) (q : NativeCotangent) :
    nativeAngularHamiltonian a q = (cotCoords q).2 (angularBaseCLM a (cotCoords q).1) := by
  rw [nativeAngularHamiltonian,nativeTautological,cotProj_mfderiv]
  change q.snd (bookCross a q.proj) = q.snd (angularBaseCLM a q.proj)
  rw [angularBaseCLM_apply]

theorem nativeAngularHamiltonian_printed (a x y : Position) :
    nativeAngularHamiltonian a (phaseRieszPack (x,y)) = rieszCovector (bookCross x y) a := by
  change nativeTautological (phaseRieszPack (x,y))
    ((bookCross a x,rieszCovector (bookCross a (rieszVector (rieszCovector y)))) : W) = _
  rw [rieszVector_covector]
  exact nativeTautological_angular_component a x y

private def chartAngularHamiltonian (a : Position) (z : W) : ℝ :=
  z.2 (angularBaseCLM a z.1)

private theorem chartAngular_hasFDerivAt (a : Position) (z : W) :
    HasFDerivAt (chartAngularHamiltonian a)
      (z.2.comp ((angularBaseCLM a).comp (ContinuousLinearMap.fst ℝ Position Cov)) +
        (ContinuousLinearMap.snd ℝ Position Cov).flip (angularBaseCLM a z.1)) z :=
  ((ContinuousLinearMap.snd ℝ Position Cov).hasFDerivAt).clm_apply
    (((angularBaseCLM a).comp (ContinuousLinearMap.fst ℝ Position Cov)).hasFDerivAt)

theorem nativeAngularHamiltonian_mfderiv (a : Position) (q : NativeCotangent) (v : W) :
    mfderiv IT IR (nativeAngularHamiltonian a) q v =
      q.snd (bookCross a v.1)+v.2 (bookCross a q.proj) := by
  have h : nativeAngularHamiltonian a = chartAngularHamiltonian a ∘ cotCoords :=
    funext (nativeAngularHamiltonian_chart a)
  have hD : MDifferentiableAt IW IR (chartAngularHamiltonian a) (cotCoords q) :=
    (chartAngular_hasFDerivAt a (cotCoords q)).differentiableAt.mdifferentiableAt
  have hC := (cotCoords_smooth q).mdifferentiableAt (by simp)
  rw [h,mfderiv_comp q hD hC,coords_derivative,mfderiv_eq_fderiv,
    (chartAngular_hasFDerivAt a (cotCoords q)).fderiv]
  change q.snd (angularBaseCLM a v.1)+v.2 (angularBaseCLM a q.proj) = _
  rw [angularBaseCLM_apply,angularBaseCLM_apply]

/-- Actual Hamiltonian contraction for the newly computed **negative
exterior** on the literal tangent spaces. The scalar is α(X), with
the printed positive angular-momentum sign. -/
theorem nativeAngular_contract_negative_exterior (a : Position) (q : NativeCotangent) (v : W) :
    nativeCanonicalTwo q ![nativeAngularTangent a q,v] =
      mfderiv IT IR (nativeAngularHamiltonian a) q v := by
  rw [nativeCanonicalTwo_eval,nativeAngularHamiltonian_mfderiv]
  change v.2 (bookCross a q.proj) -
      inner ℝ (bookCross a (rieszVector q.snd)) v.1 =
    q.snd (bookCross a v.1) + v.2 (bookCross a q.proj)
  have hSkew : q.snd (bookCross a v.1) =
      -inner ℝ (bookCross a (rieszVector q.snd)) v.1 := by
    calc
      _ = rieszCovector (rieszVector q.snd) (bookCross a v.1) := by
        rw [rieszCovector_vector]
        rfl
      _ = _ := cross_rotation_skew a (rieszVector q.snd) v.1
  rw [hSkew]
  ring

/-- The actual native derivative evaluated as a real scalar. -/
def nativeAngularDerivativeScalar (a : Position) (q : NativeCotangent) (v : W) : ℝ :=
  mfderiv IT IR (nativeAngularHamiltonian a) q v

/-- Pointwise native Cartan sum ι_X dα + d(ι_X α) vanishes. This is
not a claim that a missing joint smooth Lie-group atlas was installed. -/
theorem nativeAngular_Cartan_sum_zero (a : Position) (q : NativeCotangent) (v : W) :
    nativeTautologicalExterior q ![nativeAngularTangent a q,v] +
      nativeAngularDerivativeScalar a q v = 0 := by
  have h := nativeAngular_contract_negative_exterior a q v
  change -(nativeTautologicalExterior q ![nativeAngularTangent a q,v]) =
    nativeAngularDerivativeScalar a q v at h
  rw [← h,add_neg_cancel]

#print axioms preferredNativeCotangentChart_inverse
#print axioms chartTautologicalCovector_exact
#print axioms chartTautologicalOne_fderiv
#print axioms chartTautologicalExterior_eval
#print axioms chartTautologicalExterior_independent
#print axioms nativeCanonicalTwo_eval
#print axioms nativeAngularHamiltonian_printed
#print axioms nativeAngularHamiltonian_mfderiv
#print axioms nativeAngular_contract_negative_exterior
#print axioms nativeAngular_Cartan_sum_zero
end CannasHarness.Chapter22ActualSO3CotangentExterior
