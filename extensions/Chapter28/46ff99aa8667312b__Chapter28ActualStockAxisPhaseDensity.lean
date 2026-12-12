import CannasHarness.Chapter28ActualStockSelectedAxisParameters

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockAxisPhaseDensity

variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq I]
local notation "X" => ((J→Circle)×((J→ℝ)×(I→Complex)))

omit [Fintype I] [Fintype J] in
/-- Change only the actual selected stock complex coordinate. The
ambient angular, moment and other complex coordinates are fixed. -/
def actualStockAxisReplace (i:I) (x:X) (z:Complex) : X :=
  (x.1,x.2.1,Function.update x.2.2 i z)

omit [Fintype I] [Fintype J] in
@[simp] theorem actualStockAxisReplace_selected (i:I) (x:X) (z:Complex) :
    (actualStockAxisReplace i x z).2.2 i=z := Function.update_self _ _ _

omit [Fintype I] [Fintype J] in
@[simp] theorem actualStockAxisReplace_self (i:I) (x:X) :
    actualStockAxisReplace i x (x.2.2 i)=x := by
  rcases x with ⟨l,r,z⟩
  simp [actualStockAxisReplace]

omit [Fintype I] [Fintype J] in
theorem actualStockAxisReplace_continuous (i:I) (x:X) :
    Continuous (actualStockAxisReplace i x) := by
  apply continuous_const.prodMk
  apply continuous_const.prodMk
  apply continuous_pi
  intro j
  by_cases h:j=i
  · subst j
    change Continuous (fun z:Complex↦Function.update x.2.2 i z i)
    simp only [Function.update_self]
    fun_prop
  · simpa only [Function.update_of_ne h] using
      (continuous_const:Continuous (fun _ : Complex↦x.2.2 j))

omit [Fintype I] [Fintype J] in
/-- In every true open stock neighborhood, the nonzero part of one
actual slot is dense, without changing the other coordinates. -/
theorem actualStockAxisNonzero_denseWithin (i:I) {U:Set X} (hU:IsOpen U) :
    U⊆closure (U ∩ {x:X | x.2.2 i≠0}) := by
  intro x hx
  refine mem_closure_iff_nhds'.mpr fun V hV↦?_
  have hN : actualStockAxisReplace i x ⁻¹' (U∩V)∈𝓝 (x.2.2 i) := by
    apply (actualStockAxisReplace_continuous i x).continuousAt
    rw [actualStockAxisReplace_self]
    exact inter_mem (hU.mem_nhds hx) hV
  obtain ⟨z,hW⟩ := mem_closure_iff_nhds'.mp
    (dense_compl_singleton (0:Complex) (x.2.2 i)) _ hN
  have hz : (z:Complex)≠0 := z.property
  refine ⟨⟨actualStockAxisReplace i x z,⟨hW.1,?_⟩⟩,hW.2⟩
  simpa only [mem_setOf_eq,actualStockAxisReplace_selected] using hz

omit [Fintype I] [Fintype J] in
/-- Uniqueness on any genuine open stock region, including every
collapsed point. No factor is divided by zero. -/
theorem actualStockAxisFactor_unique (i:I) {U:Set X} (hU:IsOpen U)
    (f a b:X→Complex) (ha:ContinuousOn a U) (hb:ContinuousOn b U)
    (hA:∀x∈U,f x=x.2.2 i*a x) (hB:∀x∈U,f x=x.2.2 i*b x) :
    EqOn a b U := by
  let W := U ∩ {x:X | x.2.2 i≠0}
  have hEq : EqOn a b W := by
    intro x hx
    exact mul_left_cancel₀ hx.2 ((hA x hx.1).symm.trans (hB x hx.1))
  exact hEq.of_subset_closure ha hb inter_subset_left (actualStockAxisNonzero_denseWithin i hU)

#print axioms actualStockAxisReplace_continuous
#print axioms actualStockAxisNonzero_denseWithin
#print axioms actualStockAxisFactor_unique
end CannasHarness.Chapter28ActualStockAxisPhaseDensity
