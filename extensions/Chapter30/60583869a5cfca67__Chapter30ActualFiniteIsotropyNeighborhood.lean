import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Sets.Opens

/-! A finite continuous action on a Hausdorff space has genuinely
open stabilizer-invariant neighborhoods, disjoint from translates
by every element outside the stabilizer. The neighborhood can be
chosen inside any given open neighborhood. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1350000
noncomputable section
open Set Topology TopologicalSpace
namespace CannasHarness.Smooth.Ch30ActualLiteralSliceIsotropy

variable {H X : Type*} [Group H] [TopologicalSpace X] [MulAction H X]

structure ActualFiniteIsotropyNeighborhood (H : Type*) [Group H] [MulAction H X]
    (x : X) where
  carrier : Opens X
  center_mem : x∈carrier
  invariant : ∀ (a : MulAction.stabilizer H x) (y : X),a.val•y∈carrier ↔ y∈carrier
  disjoint_translate : ∀ a : H,a∉MulAction.stabilizer H x →
    Disjoint ((fun y : X=>a•y) '' (carrier:Set X)) (carrier:Set X)

variable [Finite H] [T2Space X] [ContinuousConstSMul H X]

theorem exists_actual_finite_isotropy_neighborhood_within
    (x : X) (B : Opens X) (hB : x∈B) :
    ∃ U : ActualFiniteIsotropyNeighborhood H x,(U.carrier:Set X)⊆(B:Set X) := by
  classical
  let K := MulAction.stabilizer H x
  have hChoose (a : H) : ∃ V : Set X,IsOpen V ∧ x∈V ∧
      (a∉K → Disjoint ((fun y : X=>a•y) '' V) V) := by
    by_cases h : a∈K
    · exact ⟨univ,isOpen_univ,mem_univ _,fun h' => (h' h).elim⟩
    · have hxa : x≠a•x := fun e => h (MulAction.mem_stabilizer_iff.mpr e.symm)
      obtain ⟨P,Q,hP,hQ,hxP,hxQ,hPQ⟩ := t2_separation hxa
      refine ⟨P ∩ (fun y : X=>a•y) ⁻¹' Q,hP.inter (hQ.preimage (continuous_const_smul a)),
        ⟨hxP,hxQ⟩,fun _=>Set.disjoint_left.mpr ?_⟩
      rintro _ ⟨y,hy,rfl⟩ hya
      exact Set.disjoint_left.mp hPQ hya.1 hy.2
  choose V hVo hVm hVd using hChoose
  let A : Set X := (B:Set X) ∩ ⋂ a : H,V a
  have hAo : IsOpen A := B.isOpen.inter (isOpen_iInter_of_finite hVo)
  have hAm : x∈A := ⟨hB,mem_iInter.mpr hVm⟩
  let U : Set X := ⋂ a : K,(fun y : X=>a.val•y) ⁻¹' A
  have hUo : IsOpen U :=
    isOpen_iInter_of_finite fun a : K=>hAo.preimage (continuous_const_smul a.val)
  have hUm : x∈U := by
    refine mem_iInter.mpr fun a => ?_
    change a.val•x∈A
    rw [MulAction.mem_stabilizer_iff.mp a.property]
    exact hAm
  have hUA : U⊆A := by
    intro y hy
    have h : (1:K).val•y∈A := mem_iInter.mp hy 1
    simpa only [Subgroup.coe_one,one_smul] using h
  have hAct (a : K) (y : X) (hy : y∈U) : a.val•y∈U := by
    apply mem_iInter.mpr
    intro b
    have h : (b*a).val•y∈A := mem_iInter.mp hy (b*a)
    change b.val•(a.val•y)∈A
    simpa only [Subgroup.coe_mul,mul_smul] using h
  have hInv (a : K) (y : X) : a.val•y∈U ↔ y∈U := by
    refine ⟨fun h => ?_,hAct a y⟩
    have h' := hAct a⁻¹ (a.val•y) h
    simpa only [Subgroup.coe_inv,inv_smul_smul] using h'
  have hD (a : H) (ha : a∉K) : Disjoint ((fun y : X=>a•y) '' U) U :=
    (hVd a ha).mono
      (image_mono (fun _ hy=>mem_iInter.mp (hUA hy).2 a))
      (fun _ hy=>mem_iInter.mp (hUA hy).2 a)
  exact ⟨⟨⟨U,hUo⟩,hUm,hInv,hD⟩,fun _ hy=>(hUA hy).1⟩

#print axioms exists_actual_finite_isotropy_neighborhood_within
end CannasHarness.Smooth.Ch30ActualLiteralSliceIsotropy
