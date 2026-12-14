import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Cannas §23.1, PDF page 149 b007, the coordinate calculation in the
proof of Theorem 23.1 for a circle action in dimension four. We use the
printed order θ, μ, η₁, η₂. The coordinate frame and its displayed
Hamilton equation are the inputs, not consequences of this calculation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open scoped BigOperators

namespace CannasHarness.Ch23CircleFourCoordinateReduction

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Two (n : ℕ) := V n [⋀^Fin 2]→L[ℝ] ℝ

def axis {n : ℕ} (i : Fin n) : V n := fun j ↦ if j = i then 1 else 0
def evaluate {n : ℕ} (ω : Two n) (u v : V n) : ℝ := ω ![u,v]

private theorem axis_sum {n : ℕ} (u : V n) : (∑ i : Fin n, u i • axis i) = u := by
  funext j
  simp [axis, Finset.sum_apply, Pi.smul_apply]

private theorem evaluate_left {n : ℕ} (ω : Two n) (u v : V n) :
    evaluate ω u v = ∑ i : Fin n, u i * evaluate ω (axis i) v := by
  change (ω.curryLeft u) ![v] = _
  calc
    _ = (ω.curryLeft (∑ i : Fin n, u i • axis i)) ![v] := by rw [axis_sum]
    _ = _ := by
      simp only [map_sum, map_smul, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, evaluate]
      rfl

private theorem evaluate_right {n : ℕ} (ω : Two n) (u v : V n) :
    evaluate ω u v = ∑ i : Fin n, v i * evaluate ω u (axis i) := by
  change ((ω.curryLeft u).curryLeft v) ![] = _
  calc
    _ = ((ω.curryLeft u).curryLeft (∑ i : Fin n, v i • axis i)) ![] := by rw [axis_sum]
    _ = _ := by
      simp only [map_sum, map_smul, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, evaluate]
      rfl

private theorem evaluate_matrix {n : ℕ} (ω : Two n) (u v : V n) :
    evaluate ω u v =
      ∑ i : Fin n, ∑ j : Fin n, (u i * v j) * evaluate ω (axis i) (axis j) := by
  rw [evaluate_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [evaluate_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem evaluate_self {n : ℕ} (ω : Two n) (u : V n) : evaluate ω u u = 0 :=
  ω.map_eq_zero_of_eq _ (by rfl) Fin.zero_ne_one

private theorem evaluate_skew {n : ℕ} (ω : Two n) (u v : V n) :
    evaluate ω u v = -evaluate ω v u := by
  have h := ω.toAlternatingMap.map_swap (v := ![v,u]) (by decide : (0 : Fin 2) ≠ 1)
  have e : (![v,u] : Fin 2 → V n) ∘ Equiv.swap 0 1 = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  change ω ((![v,u] : Fin 2 → V n) ∘ Equiv.swap 0 1) = -ω ![v,u] at h
  rw [e] at h
  exact h

/-- Evaluation of the actual coordinate wedge d xᵢ ∧ d xⱼ. -/
def coordinateWedge {n : ℕ} (i j : Fin n) (u v : V n) : ℝ :=
  u i * v j - u j * v i

/-- The displayed coefficients A=1 and B₁=B₂=0, with the author's sign. -/
theorem hamilton_coefficients (ω : Two 4)
    (h : ∀ v : V 4, evaluate ω (axis 0) v = v 1) :
    evaluate ω (axis 0) (axis 1) = 1 ∧
      evaluate ω (axis 0) (axis 2) = 0 ∧ evaluate ω (axis 0) (axis 3) = 0 := by
  exact ⟨(h (axis 1)).trans rfl, (h (axis 2)).trans rfl, (h (axis 3)).trans rfl⟩

def mixed₁ (ω : Two 4) : ℝ := evaluate ω (axis 1) (axis 2)
def mixed₂ (ω : Two 4) : ℝ := evaluate ω (axis 1) (axis 3)
def transverse (ω : Two 4) : ℝ := evaluate ω (axis 2) (axis 3)

/-- The printed coordinate expression, evaluated on arbitrary vectors,
not a hypothesis that the remaining coefficients take prescribed values. -/
theorem four_coordinate_normal_expression (ω : Two 4)
    (h : ∀ v : V 4, evaluate ω (axis 0) v = v 1) (u v : V 4) :
    evaluate ω u v = coordinateWedge 0 1 u v +
      mixed₁ ω * coordinateWedge 1 2 u v + mixed₂ ω * coordinateWedge 1 3 u v +
      transverse ω * coordinateWedge 2 3 u v := by
  have hA := hamilton_coefficients ω h
  rw [evaluate_matrix]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change
    ((u 0*v 0)*evaluate ω (axis 0) (axis 0) +
      ((u 0*v 1)*evaluate ω (axis 0) (axis 1) +
      ((u 0*v 2)*evaluate ω (axis 0) (axis 2) + (u 0*v 3)*evaluate ω (axis 0) (axis 3)))) +
    (((u 1*v 0)*evaluate ω (axis 1) (axis 0) +
      ((u 1*v 1)*evaluate ω (axis 1) (axis 1) +
      ((u 1*v 2)*evaluate ω (axis 1) (axis 2) + (u 1*v 3)*evaluate ω (axis 1) (axis 3)))) +
    (((u 2*v 0)*evaluate ω (axis 2) (axis 0) +
      ((u 2*v 1)*evaluate ω (axis 2) (axis 1) +
      ((u 2*v 2)*evaluate ω (axis 2) (axis 2) + (u 2*v 3)*evaluate ω (axis 2) (axis 3)))) +
    ((u 3*v 0)*evaluate ω (axis 3) (axis 0) +
      ((u 3*v 1)*evaluate ω (axis 3) (axis 1) +
      ((u 3*v 2)*evaluate ω (axis 3) (axis 2) + (u 3*v 3)*evaluate ω (axis 3) (axis 3)))))) = _
  rw [evaluate_skew ω (axis 1) (axis 0), evaluate_skew ω (axis 2) (axis 0),
    evaluate_skew ω (axis 3) (axis 0), evaluate_skew ω (axis 2) (axis 1),
    evaluate_skew ω (axis 3) (axis 1), evaluate_skew ω (axis 3) (axis 2),
    hA.1, hA.2.1, hA.2.2]
  simp only [evaluate_self, mixed₁, mixed₂, transverse, coordinateWedge]
  ring

/-- The ambient symplectic pairing forces the real printed coefficient D
to be nonzero. If D vanishes, (C₁,0,1,0) is an actual radical vector. -/
theorem transverse_ne_zero (ω : Two 4)
    (h : ∀ v : V 4, evaluate ω (axis 0) v = v 1)
    (hω : ∀ u : V 4, (∀ v : V 4, evaluate ω u v = 0) → u = 0) : transverse ω ≠ 0 := by
  intro hD
  let u : V 4 := ![mixed₁ ω,0,1,0]
  have hu : u = 0 := hω u (fun v ↦ by
    rw [four_coordinate_normal_expression ω h, hD]
    change (mixed₁ ω * v 1 - 0 * v 0) + mixed₁ ω * (0*v 2 - 1*v 1) +
      mixed₂ ω * (0*v 3 - 0*v 1) + 0 * (1*v 3 - 0*v 2) = 0
    ring)
  have hf : (1 : ℝ) = 0 := congrFun hu (2 : Fin 4)
  exact one_ne_zero hf

private def coord {n : ℕ} (i : Fin n) : V n →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- Differential of the literal zero-level inclusion in the book coordinates. -/
def includeZero : V 3 →L[ℝ] V 4 := ContinuousLinearMap.pi ![coord 0,0,coord 1,coord 2]

/-- Differential of the literal orbit projection in the book coordinates. -/
def projectEta : V 3 →L[ℝ] V 2 := ContinuousLinearMap.pi ![coord 1,coord 2]

/-- The printed transverse coordinates with θ=μ=0. -/
def includeEta : V 2 →L[ℝ] V 4 := ContinuousLinearMap.pi ![0,0,coord 0,coord 1]

/-- The native alternating tensor D·dη₁∧dη₂, obtained from the actual
ambient tensor and the actual transverse coordinate inclusion. -/
def reducedAt (ω : Two 4) : Two 2 := ω.compContinuousLinearMap includeEta

theorem reducedAt_evaluate (ω : Two 4) (h : ∀ v : V 4, evaluate ω (axis 0) v = v 1)
    (u v : V 2) : evaluate (reducedAt ω) u v = transverse ω * (u 0 * v 1 - u 1 * v 0) := by
  change ω (fun k : Fin 2 ↦ includeEta (![u,v] k)) = _
  have he : (fun k : Fin 2 ↦ includeEta (![u,v] k)) = ![includeEta u,includeEta v] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  change evaluate ω (includeEta u) (includeEta v) = _
  rw [four_coordinate_normal_expression ω h]
  change (0*0 - 0*0) + mixed₁ ω * (0*v 0-u 0*0) + mixed₂ ω * (0*v 1-u 1*0) +
    transverse ω * (u 0*v 1-u 1*v 0) = _
  ring

/-- Composing with the actual continuous map evaluates by applying it
to the two actual arguments. -/
theorem evaluate_comp {n m : ℕ} (ω : Two n) (j : V m →L[ℝ] V n) (u v : V m) :
    evaluate (ω.compContinuousLinearMap j) u v = evaluate ω (j u) (j v) := by
  change ω (fun i : Fin 2 ↦ j (![u,v] i)) = ω ![j u,j v]
  exact congrArg ω (funext (by intro i; fin_cases i <;> rfl))

/-- The actual native tensors agree under the two coordinate derivative
maps: i*ω = π*(D·dη₁∧dη₂) at the chosen linear coordinate jet. -/
theorem native_zero_level_pullback (ω : Two 4) (h : ∀ v : V 4, evaluate ω (axis 0) v = v 1) :
    ω.compContinuousLinearMap includeZero = (reducedAt ω).compContinuousLinearMap projectEta := by
  have hpoint (u v : V 3) :
      evaluate (ω.compContinuousLinearMap includeZero) u v =
        evaluate ((reducedAt ω).compContinuousLinearMap projectEta) u v := by
    rw [evaluate_comp, evaluate_comp, reducedAt_evaluate ω h, four_coordinate_normal_expression ω h]
    change (u 0*0 - 0*v 0) + mixed₁ ω * (0*v 1-u 1*0) +
      mixed₂ ω * (0*v 2-u 2*0) + transverse ω * (u 1*v 2-u 2*v 1) =
      transverse ω * (u 1*v 2-u 2*v 1)
    ring
  apply ContinuousAlternatingMap.ext
  intro z
  have hz : z = ![z 0,z 1] := funext (by intro i; fin_cases i <;> rfl)
  exact (congrArg (ω.compContinuousLinearMap includeZero) hz).trans
    ((hpoint (z 0) (z 1)).trans
      (congrArg ((reducedAt ω).compContinuousLinearMap projectEta) hz).symm)

/-- The native transverse tensor has zero radical, not merely a
coefficient declared to be nonvanishing. -/
theorem reducedAt_nondegenerate (ω : Two 4)
    (h : ∀ v : V 4, evaluate ω (axis 0) v = v 1)
    (hω : ∀ u : V 4, (∀ v : V 4, evaluate ω u v = 0) → u = 0) :
    ∀ u : V 2, (∀ v : V 2, evaluate (reducedAt ω) u v = 0) → u = 0 := by
  intro u hu
  have hD := transverse_ne_zero ω h hω
  have h0 := hu ![0,1]
  have h1 := hu ![1,0]
  rw [reducedAt_evaluate ω h] at h0 h1
  change transverse ω * (u 0*1-u 1*0) = 0 at h0
  change transverse ω * (u 0*0-u 1*1) = 0 at h1
  have hu0 : u 0 = 0 := by
    simpa only [mul_one, mul_zero, sub_zero] using (mul_eq_zero.mp h0).resolve_left hD
  have hu1 : u 1 = 0 := by
    simpa only [mul_one, mul_zero, zero_sub, neg_eq_zero] using (mul_eq_zero.mp h1).resolve_left hD
  funext i
  fin_cases i
  · exact hu0
  · exact hu1

#print axioms hamilton_coefficients
#print axioms four_coordinate_normal_expression
#print axioms transverse_ne_zero
#print axioms reducedAt_evaluate
#print axioms native_zero_level_pullback
#print axioms reducedAt_nondegenerate

end CannasHarness.Ch23CircleFourCoordinateReduction

