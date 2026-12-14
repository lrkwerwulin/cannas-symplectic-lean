import CannasHarness.HW23NativeHigherExteriorInvariant

/-! Wrong-degree alternating evaluations of a pure exterior element vanish.
The same actual exterior fibre has zero pure powers in degrees above its
ambient real dimension. This legitimates a finite sum of the real exterior
derivatives without a hypothesized grading projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
noncomputable section
open ExteriorAlgebra
open scoped BigOperators
namespace CannasHarness.HW23

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem augment_positiveExterior_zero {k : ℕ} {a : EA (Module.Dual ℝ E)}
    (ha : a ∈ ⋀[ℝ]^k (Module.Dual ℝ E)) (hk : k ≠ 0) :
    algebraMapInv a = 0 := by
  induction ha using Submodule.pow_induction_on_left' with
  | algebraMap r => exact (hk rfl).elim
  | add x y k _ _ hx hy => rw [map_add,hx hk,hy hk,zero_add]
  | mem_mul x hx k z _ _ =>
    obtain ⟨w,rfl⟩ := hx
    rw [map_mul]
    simp [algebraMapInv]

theorem exteriorTuple_wrongDegree (n : ℕ) {k : ℕ} {a : EA (Module.Dual ℝ E)}
    (ha : a ∈ ⋀[ℝ]^k (Module.Dual ℝ E)) (h : n ≠ k) (v : Fin n → E) :
    evaluateExteriorTuple n v a = 0 := by
  induction n generalizing k a with
  | zero =>
    exact augment_positiveExterior_zero ha h.symm
  | succ n ih =>
    change evaluateExteriorTuple n (Fin.tail v) (fibreInsert (evalVector (v 0)) a) = 0
    cases k with
    | zero => rw [fibreInsert_zero_degree _ ha,← evaluateExteriorTupleLinear_apply,map_zero]
    | succ k =>
      exact ih (fibreInsert_degree (evalVector (v 0)) ha)
        (fun he => h (congrArg Nat.succ he)) (Fin.tail v)

variable [FiniteDimensional ℝ E]

theorem actualExteriorAboveDimension_zero {k : ℕ} {a : EA (Module.Dual ℝ E)}
    (ha : a ∈ ⋀[ℝ]^k (Module.Dual ℝ E)) (h : Module.finrank ℝ E < k) :
    a = 0 := by
  classical
  have I : IsEmpty (exteriorIndices E k) := ⟨fun s => by
    have hc := Finset.card_le_univ s.val
    simp only [Fintype.card_fin] at hc
    have he := Set.powersetCard.mem_iff.mp s.prop
    omega⟩
  rw [← realizeAlternatingExterior_evaluate k ha,realizeAlternatingExterior]
  exact Fintype.sum_empty _

#print axioms augment_positiveExterior_zero
#print axioms exteriorTuple_wrongDegree
#print axioms actualExteriorAboveDimension_zero

end CannasHarness.HW23
