import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Localizing the intermediate values of the primitive of a collar
one-form. No separation theorem for a closed hypersurface is used;
an exterior level at a nonendpoint value would be clopen. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 260000
noncomputable section
open Set Function Filter Topology

namespace CannasHarness.Smooth.Ch11ViterboActualCollarEndpointLocalization
variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]

theorem actual_viterbo_collar_off_open_tube_primitive_endpoints
    (f : X→ℝ) (hf : Continuous f) {U : Set X} (hU : IsOpen U) (hUN : U.Nonempty)
    (hFront : ∀ x∈frontier U,f x=0 ∨ f x=1)
    (hLoc : ∀x∉closure U,f=ᶠ[𝓝 x] (fun _=>f x)) :
    ∀ x∉U,f x=0 ∨ f x=1 := by
  intro x hx
  by_contra! hn
  let c := f x
  let V : Set X := Uᶜ∩{z | f z=c}
  have hVclosed : IsClosed V := hU.isClosed_compl.inter (isClosed_eq hf continuous_const)
  have hVopen : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hyV : y∉U := hy.1
    have hfy : f y=c := hy.2
    have hyC : y∉closure U := by
      intro hy'
      have hyF : y∈frontier U := by
        change y∈closure U\interior U
        rw [hU.interior_eq]
        exact ⟨hy',hyV⟩
      have hC := hFront y hyF
      rw [hfy] at hC
      exact hC.elim hn.1 hn.2
    have hOut : (closure U)ᶜ∈𝓝 y := isClosed_closure.isOpen_compl.mem_nhds hyC
    exact Filter.mem_of_superset (inter_mem hOut (hLoc y hyC)) fun z hz=>
      ⟨fun hz'=>hz.1 (subset_closure hz'), hz.2.trans hfy⟩
  have hxV : x∈V := ⟨hx,rfl⟩
  have hAll : V=univ := IsClopen.eq_univ ⟨hVclosed,hVopen⟩ ⟨x,hxV⟩
  obtain ⟨y,hy⟩ := hUN
  have hOpp : y∈V := hAll.symm ▸ mem_univ y
  exact hOpp.1 hy

theorem actual_viterbo_collar_intermediate_entirely_in_tube
    (f : X→ℝ) (hf : Continuous f) {U : Set X} (hU : IsOpen U) (hUN : U.Nonempty)
    (hInner : ∀x∈U,f x∈Icc (0:ℝ) 1)
    (hFront : ∀ x∈frontier U,f x=0 ∨ f x=1)
    (hLoc : ∀x∉closure U,f=ᶠ[𝓝 x] (fun _=>f x)) :
    (∀x,f x∈Icc (0:ℝ) 1) ∧ ∀x,f x∈Ioo (0:ℝ) 1→x∈U := by
  have hOff := actual_viterbo_collar_off_open_tube_primitive_endpoints f hf hU hUN hFront hLoc
  refine ⟨fun x=>?_,fun x hx=>?_⟩
  · by_cases hX : x∈U
    · exact hInner x hX
    · rcases hOff x hX with hf0|hf1
      · rw [hf0]
        exact left_mem_Icc.mpr zero_le_one
      · rw [hf1]
        exact right_mem_Icc.mpr zero_le_one
  · by_contra hnot
    rcases hOff x hnot with hf0|hf1
    · exact hx.1.ne' hf0
    · exact hx.2.ne hf1

omit [PreconnectedSpace X] in
theorem actual_viterbo_exterior_preconnected_endpoint_single_value
    (f : X→ℝ) (hf : Continuous f) {O : Set X}
    (hO : IsPreconnected O) (hON : O.Nonempty)
    (hVal : ∀x∈O,f x=0 ∨ f x=1) :
    ∃ c : ℝ,(c=0 ∨ c=1) ∧ EqOn f (fun _=>c) O := by
  obtain ⟨x,hx⟩ := hON
  refine ⟨f x,hVal x hx,?_⟩
  intro y hy
  by_contra hne
  have h01 : (0:ℝ)∈f '' O ∧ (1:ℝ)∈f '' O := by
    rcases hVal x hx with h0|h1 <;> rcases hVal y hy with h0'|h1'
    · exact (hne (h0'.trans h0.symm)).elim
    · exact ⟨⟨x,hx,h0⟩,⟨y,hy,h1'⟩⟩
    · exact ⟨⟨y,hy,h0'⟩,⟨x,hx,h1⟩⟩
    · exact (hne (h1'.trans h1.symm)).elim
  have hI : Icc (0:ℝ) 1⊆f '' O := (hO.image f hf.continuousOn).ordConnected.out h01.1 h01.2
  obtain ⟨z,hz,hFz⟩ := hI (show (1/2:ℝ)∈Icc 0 1 by norm_num)
  rcases hVal z hz with he|he <;> rw [hFz] at he <;> norm_num at he

#print axioms actual_viterbo_collar_off_open_tube_primitive_endpoints
#print axioms actual_viterbo_collar_intermediate_entirely_in_tube
#print axioms actual_viterbo_exterior_preconnected_endpoint_single_value
end CannasHarness.Smooth.Ch11ViterboActualCollarEndpointLocalization

