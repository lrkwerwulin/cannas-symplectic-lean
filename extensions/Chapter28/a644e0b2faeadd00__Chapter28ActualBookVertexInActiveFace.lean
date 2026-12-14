import CannasHarness.Chapter28ActualBookMinimalActiveFace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Module
namespace CannasHarness.Chapter28ActualBookVertexInActiveFace
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter28ActualBookMinimalActiveFace

variable {N F : Type*} [Fintype N]
local notation "V" => ((N → ℝ) →L[ℝ] ℝ)

private noncomputable def coordinateEnergy (v : V) : ℝ := by
  classical
  exact ∑ i, (v (Pi.basisFun ℝ N i))^2

private theorem coordinateEnergy_continuous : Continuous (coordinateEnergy (N := N)) := by
  classical
  unfold coordinateEnergy
  exact continuous_finsetSum _ fun i _ ↦
    ((ContinuousLinearMap.apply ℝ ℝ (Pi.basisFun ℝ N i)).continuous).pow _

private theorem coordinateEnergy_gap (x y : V) (a b : ℝ) (hab : a+b = 1) :
    a*coordinateEnergy x + b*coordinateEnergy y - coordinateEnergy (a • x + b • y) =
      a*b*∑ i, (x (Pi.basisFun ℝ N i)-y (Pi.basisFun ℝ N i))^2 := by
  classical
  simp only [coordinateEnergy,add_apply,smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [show b = 1-a by linarith]
  ring

private theorem coordinateEnergy_gap_strict (x y : V) (h : x ≠ y) :
    ∃ i, x (Pi.basisFun ℝ N i) ≠ y (Pi.basisFun ℝ N i) := by
  classical
  by_contra! he
  apply h
  apply ContinuousLinearMap.coe_injective
  exact (Pi.basisFun ℝ N).ext he

/-- A genuine extreme point in a nonempty compact set of actual covectors.
The sum of squares in a separating coordinate basis is maximized; its
strict Jensen gap excludes every nontrivial ambient segment. -/
theorem exists_extremePoint_of_actualBookCompact (C : Set V) (hC : IsCompact C)
    (hNe : C.Nonempty) : (C.extremePoints ℝ).Nonempty := by
  classical
  obtain ⟨v,hv,hMax⟩ := hC.exists_isMaxOn hNe coordinateEnergy_continuous.continuousOn
  refine ⟨v,(mem_extremePoints_iff_left).mpr ⟨hv,?_⟩⟩
  intro x hx y hy hxy
  obtain ⟨a,b,ha,hb,hab,he⟩ := hxy
  have hx' : coordinateEnergy x ≤ coordinateEnergy v := (isMaxOn_iff.mp hMax) x hx
  have hy' : coordinateEnergy y ≤ coordinateEnergy v := (isMaxOn_iff.mp hMax) y hy
  have hn : a*coordinateEnergy x + b*coordinateEnergy y - coordinateEnergy v ≤ 0 := by
    calc
      _ ≤ a*coordinateEnergy v + b*coordinateEnergy v - coordinateEnergy v :=
        sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left hx' ha.le)
          (mul_le_mul_of_nonneg_left hy' hb.le)) _
      _ = 0 := by rw [←add_mul,hab,one_mul,sub_self]
  have heGap := coordinateEnergy_gap x y a b hab
  rw [he] at heGap
  rw [heGap] at hn
  have hSum : ∑ i, (x (Pi.basisFun ℝ N i)-y (Pi.basisFun ℝ N i))^2 = 0 := by
    apply le_antisymm _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    by_contra! hp
    exact (not_lt_of_ge hn) (mul_pos (mul_pos ha hb) hp)
  have hEq : x = y := by
    by_contra h
    obtain ⟨i,hi⟩ := coordinateEnergy_gap_strict x y h
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      sq_nonneg (x (Pi.basisFun ℝ N j) - y (Pi.basisFun ℝ N j)))).mp hSum i (Finset.mem_univ i)
    exact hi (sub_eq_zero.mp (sq_eq_zero_iff.mp hs))
  rw [←he,←hEq,←add_smul,hab,one_smul]

theorem actualFiniteActiveFace_has_original_vertex (normal : F → (N → ℝ))
    (bound : F → ℝ) (rows : Finset F)
    (hP : IsCompact (finiteHalfspacePolytope normal bound rows)) (q : V)
    (hq : q ∈ finiteHalfspacePolytope normal bound rows) :
    ∃ v ∈ (finiteHalfspacePolytope normal bound rows).extremePoints ℝ,
      v ∈ actualFiniteActiveFace normal bound rows q := by
  let C := actualFiniteActiveFace normal bound rows q
  obtain ⟨v,hv⟩ := exists_extremePoint_of_actualBookCompact C
    (actualFiniteActiveFace_compact normal bound rows hP q)
    ⟨q,actualFiniteActiveFace_center normal bound rows q hq⟩
  rw [actualFiniteActiveFace_extremePoints_eq] at hv
  exact ⟨v,hv.2,hv.1⟩

#print axioms exists_extremePoint_of_actualBookCompact
#print axioms actualFiniteActiveFace_has_original_vertex
end CannasHarness.Chapter28ActualBookVertexInActiveFace
