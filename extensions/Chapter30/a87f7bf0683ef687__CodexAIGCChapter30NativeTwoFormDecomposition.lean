import CannasHarness.CodexAIGCChapter30NativeHigherWeightSphereResidue

/-! Genuine finite-dimensional decomposition of any native two-form
into the exact normalized decomposable wedges. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000

noncomputable section
open scoped BigOperators
open Set Filter Module
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight

namespace CannasHarness.Smooth.NativeConnectionComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real dual basis as continuous covectors; norm finite-dimensionality
is used precisely here. -/
def dualCoord (b : Basis ι ℝ E) (i : ι) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap

theorem dualCoord_basis (b : Basis ι ℝ E) (i j : ι) :
    dualCoord b i (b j) = if j = i then 1 else 0 := by
  change b.repr (b j) i = _
  rw [Basis.repr_self,Finsupp.single_apply]

omit [FiniteDimensional ℝ E] in
theorem alternatingTwo_flip (A : NativeAlt E 2) (u v : E) :
    A ![v,u] = -A ![u,v] := by
  let x : Fin 2 → E := ![u,v]
  have he : (x ∘ Equiv.swap (0:Fin 2) 1) = ![v,u] := by
    funext j
    fin_cases j
    · change x (Equiv.swap (0:Fin 2) 1 0) = v
      rw [Equiv.swap_apply_left]
      rfl
    · change x (Equiv.swap (0:Fin 2) 1 1) = u
      rw [Equiv.swap_apply_right]
      rfl
  have H := A.toAlternatingMap.map_swap x (i := (0:Fin 2)) (j := 1) Fin.zero_ne_one
  rw [he] at H
  exact H

private theorem bilinearBasis_determinantEvaluation (b : Basis ι ℝ E) (A : NativeAlt E 2)
    (r s : ι) :
    (∑ i, ∑ j, A ![b i,b j] *
      (dualCoord b i (b r) * dualCoord b j (b s) -
        dualCoord b i (b s) * dualCoord b j (b r))) =
      A ![b r,b s] - A ![b s,b r] := by
  classical
  simp_rw [dualCoord_basis,mul_sub,Finset.sum_sub_distrib]
  have h (r s : ι) :
      (∑ i, ∑ j, A ![b i,b j] * ((if r = i then 1 else 0) * (if s = j then 1 else 0))) =
        A ![b r,b s] := by
    have hh (i : ι) :
        (∑ j, A ![b i,b j] * ((if r = i then 1 else 0) * (if s = j then 1 else 0))) =
          if r = i then A ![b i,b s] else 0 := by
      by_cases hi : r = i
      · simp [hi,mul_ite]
      · simp [hi]
    simp_rw [hh]
    simp
  rw [h,h]

/-- Every actual alternating two-tensor is the expected signed
half-sum of its coefficients times ordered covector wedges. -/
theorem twoForm_decompose (b : Basis ι ℝ E) (A : NativeAlt E 2) :
    A = (1/2:ℝ) • (∑ i, ∑ j, A ![b i,b j] •
      covectorVolume 2 ![dualCoord b i,dualCoord b j]) := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro v _
  let r := v 0
  let s := v 1
  have hv : (fun t => b (v t)) = ![b r,b s] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  change A ![b r,b s] = ((1/2:ℝ) • (∑ i, ∑ j, A ![b i,b j] •
      covectorVolume 2 ![dualCoord b i,dualCoord b j])) ![b r,b s]
  simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sum_apply,
    smul_eq_mul,covectorVolume_two_eval]
  rw [bilinearBasis_determinantEvaluation,alternatingTwo_flip A (b r) (b s)]
  ring

end CannasHarness.Smooth.NativeConnectionComparison
