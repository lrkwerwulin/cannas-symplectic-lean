import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.NormNum

/-! The printed scalar Euclidean Hodge Laplacian exercise.
The volume is the determinant in the ordered Euclidean frame.
The degree-one Hodge star is true contraction by the metric dual;
exterior differentiation is actual signed Fréchet differentiation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section
open Function
open scoped BigOperators ContDiff

namespace CannasHarness.Ch17ScalarHodge

def euclideanAxis {d : ℕ} (i : Fin d) : Fin d → ℝ := (1 : Matrix (Fin d) (Fin d) ℝ) i

def euclideanCoordPartial {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (euclideanAxis i)

theorem euclideanCoordPartial_deriv_line {d : ℕ} (i : Fin d)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (hf : DifferentiableAt ℝ f x) :
    euclideanCoordPartial i f x =
      deriv (fun t : ℝ => f (x + t • euclideanAxis i)) 0 := by
  let L : ℝ →L[ℝ] (Fin d → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (euclideanAxis i)
  let γ : ℝ → (Fin d → ℝ) := fun t => x + L t
  have hγ : HasFDerivAt γ L 0 := L.hasFDerivAt.const_add x
  have h0 : γ 0 = x := by simp [γ]
  have hf' : HasFDerivAt f (fderiv ℝ f x) (γ 0) := by rw [h0]; exact hf.hasFDerivAt
  have h : HasDerivAt (fun t : ℝ => f (x + t • euclideanAxis i))
      (((fderiv ℝ f x).comp L) 1) 0 := (hf'.comp 0 hγ).hasDerivAt
  rw [h.deriv]
  change fderiv ℝ f x (euclideanAxis i) =
    fderiv ℝ f x ((1 : ℝ) • euclideanAxis i)
  rw [one_smul]

variable {n : ℕ}
local notation "E" => Fin (n+1) → ℝ
local notation "Cov" => E →L[ℝ] ℝ
local notation "A" k => E [⋀^Fin k]→L[ℝ] ℝ

/-- Euclidean determinant volume in the original positive orthonormal
coordinate frame. The underlying analytic coordinate topology is the
standard finite-product topology. -/
def euclideanVolume : A (n+1) where
  toAlternatingMap := Matrix.detRowAlternating
  cont := (continuous_id : Continuous (id : Matrix (Fin (n+1)) (Fin (n+1)) ℝ → _)).matrix_det

def euclideanDot (u v : E) : ℝ := ∑ i, u i * v i

private theorem euclideanAxis_expansion (v : E) :
    (∑ i : Fin (n+1), v i • euclideanAxis i) = v := by
  funext j
  rw [Finset.sum_apply]
  calc
    _ = ∑ i : Fin (n+1), if i = j then v i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = j <;> simp [euclideanAxis,Matrix.one_apply,h]
    _ = v j := by simp

def euclideanSharp : Cov →L[ℝ] E :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ ℝ (euclideanAxis i))

theorem euclideanSharp_metric_dual (α : Cov) (v : E) :
    euclideanDot (euclideanSharp α) v = α v := by
  calc
    _ = α (∑ i : Fin (n+1), v i • euclideanAxis i) := by
      rw [map_sum]
      simp only [euclideanDot,map_smul,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      change α (euclideanAxis i) * v i = v i * α (euclideanAxis i)
      exact mul_comm _ _
    _ = _ := congrArg α (euclideanAxis_expansion v)

theorem euclideanVolume_positive_frame :
    euclideanVolume (n:=n) (fun i => euclideanAxis i) = 1 :=
  Matrix.det_one

private theorem euclideanVolume_update_axis (i : Fin (n+1)) (v : E) :
    euclideanVolume (Function.update (fun j => euclideanAxis j) i v) = v i := by
  convert Matrix.det_updateRow_sum (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) i v using 1
  · rw [show (∑ k : Fin (n+1), v k • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) k) = v
        from euclideanAxis_expansion v]
    rfl
  · rw [Matrix.det_one,smul_eq_mul,mul_one]

/-- The actual Euclidean degree-one Hodge operator is contraction of
the determinant volume by the genuine Euclidean metric dual. -/
def euclideanStarOne : Cov →L[ℝ] A n :=
  euclideanVolume.curryLeft.comp euclideanSharp

/-- The top-degree Hodge operator reads the coefficient against the
determinant volume in the actual oriented frame. -/
def euclideanStarTop (β : A (n+1)) : ℝ := β (fun i => euclideanAxis i)

theorem euclideanStarTop_volume : euclideanStarTop (euclideanVolume (n:=n)) = 1 :=
  euclideanVolume_positive_frame

theorem euclideanStarOne_on_ordered_complement (α : Cov) (i : Fin (n+1)) :
    euclideanStarOne α (i.removeNth (fun j => euclideanAxis j)) =
      (-1 : ℤ)^i.val • α (euclideanAxis i) := by
  rw [euclideanStarOne,ContinuousLinearMap.comp_apply,ContinuousAlternatingMap.curryLeft_apply_apply]
  rw [← (euclideanVolume (n:=n)).neg_one_pow_smul_map_insertNth i (euclideanSharp α)
    (i.removeNth (fun j => euclideanAxis j)),Fin.insertNth_removeNth,euclideanVolume_update_axis]
  rfl

/-- Honest exterior derivative in this Euclidean chart, formed from
the native Fréchet derivative and the signed alternating sum. -/
def euclideanExterior {k : ℕ} (α : E → A k) (x : E) : A (k+1) :=
  ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ α x)

theorem euclideanDegreeOneCodiffSign :
    (-1 : ℝ)^((n+1)*(1+1)+1) = -1 := by
  rw [show (n+1)*(1+1)+1 = 2*(n+1)+1 by omega,pow_add,pow_mul]
  simp

/-- Actual degree-one codifferential, with the original sign formula. -/
def euclideanCodifferentialOne (α : E → Cov) (x : E) : ℝ :=
  (-1 : ℝ)^((n+1)*(1+1)+1) *
    euclideanStarTop (euclideanExterior (fun y => euclideanStarOne (α y)) x)

theorem euclideanCodifferentialOne_eq_negative_trace
    (α : E → Cov) (x : E) (ha : DifferentiableAt ℝ α x) :
    euclideanCodifferentialOne α x =
      -(∑ i : Fin (n+1), fderiv ℝ α x (euclideanAxis i) (euclideanAxis i)) := by
  have hD := (euclideanStarOne.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => euclideanStarOne (α y)) x =
    euclideanStarOne.comp (fderiv ℝ α x) at hD
  rw [euclideanCodifferentialOne,euclideanDegreeOneCodiffSign,neg_one_mul]
  apply congrArg Neg.neg
  rw [euclideanStarTop,euclideanExterior,ContinuousAlternatingMap.alternatizeUncurryFin_apply,hD]
  apply Finset.sum_congr rfl
  intro i _
  change (-1 : ℤ)^i.val •
    euclideanStarOne (fderiv ℝ α x (euclideanAxis i)) (i.removeNth (fun j => euclideanAxis j)) =
    fderiv ℝ α x (euclideanAxis i) (euclideanAxis i)
  rw [euclideanStarOne_on_ordered_complement,smul_smul,← pow_add,
    show i.val + i.val = 2*i.val by omega,pow_mul]
  simp

/-- On functions the other term dδ vanishes by degree; the degree
zero dimension is the empty trace. -/
def euclideanScalarHodgeLaplacian : (d : ℕ) → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ
  | 0,_,_ => 0
  | n+1,f,x => euclideanCodifferentialOne (n:=n) (fderiv ℝ f) x

theorem euclideanPureSecondPartial_hessian {d : ℕ} (i : Fin d)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    euclideanCoordPartial i (euclideanCoordPartial i f) x =
      fderiv ℝ (fderiv ℝ f) x (euclideanAxis i) (euclideanAxis i) := by
  let B := ContinuousLinearMap.apply ℝ ℝ (euclideanAxis i)
  have h := (B.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  change fderiv ℝ (euclideanCoordPartial i f) x = B.comp (fderiv ℝ (fderiv ℝ f) x) at h
  rw [euclideanCoordPartial,h]
  rfl

theorem euclideanScalarHodgeLaplacian_negative_PurePartials {d : ℕ}
    (f : (Fin d → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) (x : Fin d → ℝ) :
    euclideanScalarHodgeLaplacian d f x =
      -(∑ i : Fin d, euclideanCoordPartial i (euclideanCoordPartial i f) x) := by
  cases d with
  | zero => simp [euclideanScalarHodgeLaplacian]
  | succ n =>
    have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    have hD : DifferentiableAt ℝ (fderiv ℝ f) x := h.contDiffAt.differentiableAt (by norm_num)
    change euclideanCodifferentialOne (fderiv ℝ f) x = _
    rw [euclideanCodifferentialOne_eq_negative_trace _ _ hD]
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl (fun i _ => (euclideanPureSecondPartial_hessian i f x hD).symm)

#print axioms euclideanCoordPartial_deriv_line
#print axioms euclideanSharp_metric_dual
#print axioms euclideanVolume_positive_frame
#print axioms euclideanStarTop_volume
#print axioms euclideanStarOne_on_ordered_complement
#print axioms euclideanDegreeOneCodiffSign
#print axioms euclideanCodifferentialOne_eq_negative_trace
#print axioms euclideanPureSecondPartial_hessian
#print axioms euclideanScalarHodgeLaplacian_negative_PurePartials
end CannasHarness.Ch17ScalarHodge
