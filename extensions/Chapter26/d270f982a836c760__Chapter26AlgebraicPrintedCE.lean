import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Tactic.Ring

/-! The original real CE differential of Cannas §26.2, before choosing any Lie group.
Double alternation uses the actual algebra bracket, and the subsequent evaluation theorem
fixes the book's signs and its order of the undeleted arguments. -/

open Finset Function
open scoped BigOperators

namespace CannasHarness.Chapter26AlgebraicCE

abbrev Cochain (𝔤 : Type*) [AddCommGroup 𝔤] [Module ℝ 𝔤] (k : ℕ) :=
  𝔤 [⋀^Fin k]→ₗ[ℝ] ℝ

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

noncomputable def bracketCurry {n : ℕ} (c : Cochain 𝔤 (n + 1)) :
    𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] Cochain 𝔤 n where
  toFun x :=
    { toFun y := c.curryLeft ⁅x, y⁆
      map_add' y z := by rw [lie_add, map_add]
      map_smul' r y := by rw [lie_smul, map_smul, RingHom.id_apply] }
  map_add' x y := LinearMap.ext fun z => by
    change c.curryLeft ⁅x + y, z⁆ = c.curryLeft ⁅x, z⁆ + c.curryLeft ⁅y, z⁆
    rw [add_lie, map_add]
  map_smul' r x := LinearMap.ext fun y => by
    change c.curryLeft ⁅r • x, y⁆ = r • c.curryLeft ⁅x, y⁆
    rw [smul_lie, map_smul]

@[simp] theorem bracketCurry_apply {n : ℕ} (c : Cochain 𝔤 (n + 1)) (x y : 𝔤) :
    bracketCurry c x y = c.curryLeft ⁅x, y⁆ := rfl

noncomputable def twiceAlternatedBracket (n : ℕ) :
    Cochain 𝔤 (n + 1) →ₗ[ℝ] Cochain 𝔤 (n + 2) where
  toFun c := AlternatingMap.alternatizeUncurryFin
    (AlternatingMap.alternatizeUncurryFinLM ∘ₗ bracketCurry c)
  map_add' c d := by
    have h : bracketCurry (c + d) = bracketCurry c + bracketCurry d :=
      LinearMap.ext fun x => LinearMap.ext fun y => rfl
    rw [h, LinearMap.comp_add, AlternatingMap.alternatizeUncurryFin_add]
  map_smul' r c := by
    have h : bracketCurry (r • c) = r • bracketCurry c :=
      LinearMap.ext fun x => LinearMap.ext fun y => rfl
    rw [h, LinearMap.comp_smul, AlternatingMap.alternatizeUncurryFin_smul, RingHom.id_apply]

/-- The real-coefficient operator. Its evaluation is the book's formula below. -/
noncomputable def delta : (k : ℕ) → Cochain 𝔤 k →ₗ[ℝ] Cochain 𝔤 (k + 1)
  | 0 => 0
  | n + 1 => (-(2 : ℝ)⁻¹) • twiceAlternatedBracket n

@[simp] theorem delta_zero (c : Cochain 𝔤 0) : delta 0 c = 0 := rfl

/-- Encode each original ordered pair of indices a < b as
a = i.castSucc, b = j.succ, i ≤ j. The second omission is in the tuple
after the first omission, so every other argument keeps its original position order. -/
theorem delta_succ_apply (n : ℕ) (c : Cochain 𝔤 (n + 1)) (v : Fin (n + 2) → 𝔤) :
    delta (n + 1) c v = ∑ i : Fin (n + 1), ∑ j ∈ Ici i,
      (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ) + 1) *
        c (Fin.cons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) := by
  change (-(2 : ℝ)⁻¹) * AlternatingMap.alternatizeUncurryFin
    (AlternatingMap.alternatizeUncurryFinLM ∘ₗ bracketCurry c) v = _
  rw [AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_apply,
    Finset.mul_sum]
  refine Fintype.sum_congr _ _ (fun i => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [bracketCurry_apply, ← lie_skew (v j.succ) (v i.castSucc), map_neg,
    AlternatingMap.neg_apply, AlternatingMap.curryLeft_apply_apply, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Matrix.vecCons, pow_succ]
  ring

end CannasHarness.Chapter26AlgebraicCE

#print axioms CannasHarness.Chapter26AlgebraicCE.delta_succ_apply
