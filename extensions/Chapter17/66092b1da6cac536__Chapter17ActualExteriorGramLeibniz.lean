import CannasHarness.Chapter17ActualArbitraryDegreeCoordinateWedge
import CannasHarness.Chapter17ActualFlatHodgeLaplacianStar

/-! Actual first-column derivative and the true signed crossing of
one inserted covector. No integration or formal adjoint. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2300000

noncomputable section
open scoped BigOperators Matrix
open Function
namespace CannasHarness.Ch17HodgeStar
open Ch17ScalarHodge

variable {d k l : ℕ}

private theorem wedge_euclideanAxis_expansion (v : CoordSpace d) :
    (∑ i : Fin d, v i • euclideanAxis i) = v := by
  funext j
  rw [Finset.sum_apply]
  calc
    _ = ∑ i : Fin d, if i=j then v i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i=j <;> simp [euclideanAxis,Matrix.one_apply,h]
    _ = _ := by simp

def actualExteriorScalarGradient (f : CoordSpace d → ℝ) (x : CoordSpace d) : CoordSpace d :=
  fun j => fderiv ℝ f x (euclideanAxis j)

theorem actualExteriorScalarGradient_dual (f : CoordSpace d → ℝ) (x v : CoordSpace d) :
    v ⬝ᵥ actualExteriorScalarGradient f x = fderiv ℝ f x v := by
  calc
    _ = fderiv ℝ f x (∑ i : Fin d, v i • euclideanAxis i) := by
      rw [map_sum]
      simp only [actualExteriorScalarGradient,dotProduct,map_smul,smul_eq_mul]
    _ = _ := congrArg (fderiv ℝ f x) (wedge_euclideanAxis_expansion v)

theorem actualExteriorScalarGradient_mul (f g : CoordSpace d → ℝ) (x : CoordSpace d)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    actualExteriorScalarGradient (f*g) x =
      f x • actualExteriorScalarGradient g x + g x • actualExteriorScalarGradient f x := by
  funext i
  change fderiv ℝ (f*g) x (euclideanAxis i) = _
  rw [fderiv_mul hf hg]
  rfl

/-- The genuine scalar derivative is the newly prepended covector.
The printed alternating signs come from actual first-column Laplace expansion. -/
theorem frameExterior_smul_constant_gram_at (f : CoordSpace d → ℝ) (x : CoordSpace d)
    (hf : DifferentiableAt ℝ f x) (u : Fin k → CoordSpace d) :
    frameExterior (fun y => f y • metricGramWedge u) x =
      metricGramWedge (Fin.cons (actualExteriorScalarGradient f x) u) := by
  apply ContinuousAlternatingMap.ext
  intro v
  have he : fderiv ℝ (fun y => f y • metricGramWedge u) x =
      (fderiv ℝ f x).smulRight (metricGramWedge u) :=
    fderiv_smul_const hf (metricGramWedge u)
  rw [frameExterior_eval,he,metricGramWedge_eval,Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.smulRight_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one,
    smul_eq_mul,metricGramWedge_eval]
  rw [← actualExteriorScalarGradient_dual f x (v i)]
  have hsub :
      (Matrix.of fun i j => v i ⬝ᵥ
        Fin.cons (α:=fun _ => CoordSpace d) (actualExteriorScalarGradient f x) u j).submatrix
        i.succAbove Fin.succ = Matrix.of (fun j h => v (i.succAbove j) ⬝ᵥ u h) := by
    ext j h
    simp only [Matrix.submatrix_apply,Matrix.of_apply,Fin.cons_succ]
  rw [hsub]
  simp only [Matrix.of_apply,Fin.cons_zero,Fin.removeNth,mul_assoc]

private theorem gram_cons_weighted_add (u : Fin k → CoordSpace d)
    (v w : CoordSpace d) (c e : ℝ) :
    metricGramWedge (Fin.cons (c • v + e • w) u) =
      c • metricGramWedge (Fin.cons v u) + e • metricGramWedge (Fin.cons w u) := by
  apply ContinuousAlternatingMap.ext
  intro t
  rw [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,
    metricGramWedge_swap (Fin.cons (c • v + e • w) u) t,
    metricGramWedge_swap (Fin.cons v u) t,metricGramWedge_swap (Fin.cons w u) t]
  let T := (metricGramWedge t).toAlternatingMap.toMultilinearMap
  change T (Fin.cons (c • v+e • w) u) = c • T (Fin.cons v u) + e • T (Fin.cons w u)
  rw [T.cons_add,T.cons_smul,T.cons_smul]

private theorem append_right_cons_eq_insert {X : Type*} (u : Fin k → X) (v : Fin l → X) (w : X) :
    Fin.append u (Fin.cons w v) =
      (Fin.natAdd k (0 : Fin (l+1))).insertNth w (Fin.append u v) := by
  let p := Fin.natAdd k (0 : Fin (l+1))
  apply Fin.eq_insertNth_iff.mpr
  refine ⟨?_,?_⟩
  · rw [Fin.append_right,Fin.cons_zero]
  · funext i
    refine Fin.addCases (m:=k) (n:=l) ?_ ?_ i
    · intro j
      have hlt : Fin.castSucc (Fin.castAdd l j) < p := j.isLt
      have he : p.succAbove (Fin.castAdd l j) = Fin.castAdd (l+1) j :=
        (Fin.succAbove_of_castSucc_lt p _ hlt).trans (Fin.ext rfl)
      change Fin.append u (Fin.cons w v) (p.succAbove (Fin.castAdd l j)) =
        Fin.append u v (Fin.castAdd l j)
      rw [he,Fin.append_left,Fin.append_left]
    · intro j
      have hle : p ≤ Fin.castSucc (Fin.natAdd k j) := by
        change k+0 ≤ k+j.val
        omega
      have he : p.succAbove (Fin.natAdd k j) = Fin.natAdd k j.succ := by
        rw [Fin.succAbove_of_le_castSucc p _ hle]
        apply Fin.ext
        change k+j.val+1 = k+(j.val+1)
        omega
      change Fin.append u (Fin.cons w v) (p.succAbove (Fin.natAdd k j)) =
        Fin.append u v (Fin.natAdd k j)
      rw [he,Fin.append_right,Fin.append_right,Fin.cons_succ]

theorem metricGramWedge_cross_right_covector (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d)
    (w : CoordSpace d) :
    metricGramWedge (Fin.append u (Fin.cons w v)) =
      (-1 : ℝ)^k • metricGramWedge (Fin.cons w (Fin.append u v)) := by
  apply ContinuousAlternatingMap.ext
  intro t
  change metricGramWedge (Fin.append u (Fin.cons w v)) t =
    (-1 : ℝ)^k • metricGramWedge (Fin.cons w (Fin.append u v)) t
  rw [metricGramWedge_swap (Fin.append u (Fin.cons w v)) t,
    metricGramWedge_swap (Fin.cons w (Fin.append u v)) t,append_right_cons_eq_insert]
  have h := (metricGramWedge t).map_insertNth (Fin.natAdd k (0 : Fin (l+1))) w (Fin.append u v)
  rw [← Int.cast_smul_eq_zsmul ℝ,Int.cast_pow,Int.cast_neg,Int.cast_one] at h
  have hp : (Fin.natAdd k (0 : Fin (l+1))).val = k := by simp
  rw [hp] at h
  exact h

private theorem hodgeJoinedFrame_cons_left
    (u : Fin k → CoordSpace (k+l+1)) (v : Fin l → CoordSpace (k+l+1)) (w : CoordSpace (k+l+1)) :
    hodgeJoinedFrame (Nat.add_right_comm k 1 l) (Fin.cons w u) v =
      Fin.cons w (Fin.append u v) := by
  rw [hodgeJoinedFrame_eq_append_cast,Fin.append_cons]
  funext i
  have he : Fin.cast (Nat.add_right_comm k 1 l) (Fin.cast (Nat.add_right_comm k 1 l).symm i) = i :=
    Fin.ext rfl
  change (Fin.cons (α:=fun _ => CoordSpace (k+l+1)) w (Fin.append u v))
    (Fin.cast (Nat.add_right_comm k 1 l) (Fin.cast (Nat.add_right_comm k 1 l).symm i)) = _
  rw [he]

/-- The exact graded identity on all scalar-multiplied determinant
generators, with arbitrary coefficient functions and actual derivatives. -/
theorem frameExterior_actualWedge_gram_product
    (f g : CoordSpace (k+l+1) → ℝ) (x : CoordSpace (k+l+1))
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (u : Fin k → CoordSpace (k+l+1)) (v : Fin l → CoordSpace (k+l+1)) :
    frameExterior (fun y => actualExteriorWedge (f y • metricGramWedge u) (g y • metricGramWedge v)) x =
      actualTopWedge (Nat.add_right_comm k 1 l)
        (frameExterior (fun y => f y • metricGramWedge u) x) (g x • metricGramWedge v) +
      (-1 : ℝ)^k • actualTopWedge (rfl : k+(l+1)=k+l+1)
        (f x • metricGramWedge u) (frameExterior (fun y => g y • metricGramWedge v) x) := by
  have hp : (fun y => actualExteriorWedge (f y • metricGramWedge u) (g y • metricGramWedge v)) =
      fun y => (f*g) y • metricGramWedge (Fin.append u v) := by
    funext y
    rw [actualExteriorWedge_smul_left,actualExteriorWedge_smul_right,actualExteriorWedge_on_gram,smul_smul]
    rfl
  have hF := frameExterior_smul_constant_gram_at f x hf u
  have hG := frameExterior_smul_constant_gram_at g x hg v
  have hFG := frameExterior_smul_constant_gram_at (f*g) x (hf.mul hg) (Fin.append u v)
  have hRight := congrArg
    (fun q : CoordAlt (k+l+1) (l+1) => (-1 : ℝ)^k • actualTopWedge (rfl : k+(l+1)=k+l+1)
      (f x • metricGramWedge u) q) hG
  rw [hp,hFG,actualExteriorScalarGradient_mul f g x hf hg,gram_cons_weighted_add,hF]
  refine Eq.trans ?_ (congrArg (fun r : CoordAlt (k+l+1) (k+l+1) =>
    actualTopWedge (Nat.add_right_comm k 1 l)
      (metricGramWedge (Fin.cons (actualExteriorScalarGradient f x) u)) (g x • metricGramWedge v) + r)
    hRight.symm)
  rw [actualTopWedge_smul_right,actualTopWedge_smul_left,actualTopWedge_on_gram,actualTopWedge_on_gram,
    hodgeJoinedFrame_cons_left]
  have hr : hodgeJoinedFrame (rfl : k+(l+1)=k+l+1) u (Fin.cons (actualExteriorScalarGradient g x) v) =
      Fin.append u (Fin.cons (actualExteriorScalarGradient g x) v) := by
    rw [hodgeJoinedFrame_eq_append_cast]
    rfl
  rw [hr,metricGramWedge_cross_right_covector]
  have he : (-1 : ℝ)^k * (f x * (-1 : ℝ)^k) = f x := by
    have hsq : (-1 : ℝ)^k * (-1 : ℝ)^k = 1 := by
      rw [← mul_pow]
      norm_num
    rw [mul_left_comm,hsq,mul_one]
  rw [smul_smul,smul_smul,mul_assoc,he]
  exact add_comm _ _

#print axioms actualExteriorScalarGradient_dual
#print axioms actualExteriorScalarGradient_mul
#print axioms frameExterior_smul_constant_gram_at
#print axioms metricGramWedge_cross_right_covector
#print axioms frameExterior_actualWedge_gram_product
end CannasHarness.Ch17HodgeStar
