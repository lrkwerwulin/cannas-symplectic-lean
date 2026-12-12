import CannasHarness.Chapter28ActualRawMarkedComparisonReachedAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace RawActualNativeReachedComparisonAtlas
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra

local notation "I" => 𝓘(ℝ,ℝ)

def rawActualNativeReflOn (O:Set ℝ) (hO:IsOpen O) : PartialDiffeomorph I I ℝ ℝ ∞ where
  toPartialEquiv := PartialEquiv.ofSet O
  open_source := hO
  open_target := hO
  contMDiffOn_toFun := contMDiff_id.contMDiffOn
  contMDiffOn_invFun := contMDiff_id.contMDiffOn

def rawActualNativeReachedOpen (i:Fin 3) : Set ℝ :=
  Ioo (-((i.val:ℝ)+1)) ((i.val:ℝ)+1)

def rawActualNativeReachedAtlas :
    ActualNativeComparisonAtlas (V:=ℝ) (E:=ℝ) (F:=ℝ) (Fin 3) (fun (_:Unit)↦(id:ℝ→ℝ)) (fun (_:Unit)↦(id:ℝ→ℝ))
      id id (fun _↦0) (fun _↦0) where
  windows := rawActualNativeReachedOpen
  arrows i := rawActualNativeReflOn (rawActualNativeReachedOpen i) isOpen_Ioo
  checked i := by
    refine ⟨isOpen_Ioo,rfl,rfl,?_,?_,?_,?_⟩
    · intro _ _ hx
      exact ⟨hx,rfl⟩
    · exact fun _ _ hx↦hx
    · intro _ _
      rfl
    · intro x _
      exact actualNativeSaturated_pullback_idAt (fun _↦0) x

/-- Three different proper original open windows actually have a
common witness, but the reached physical cover is not implicitly
completed at an arbitrary extra value. -/
theorem raw_actualReachedNerve_proper_with_true_threefold_witness :
    (0:ℝ)∈rawActualNativeReachedAtlas.tripleAttained 0 1 2 ∧
    (4:ℝ)∉rawActualNativeReachedAtlas.attained ∧
    ∃x:ℝ,x=0 ∧ x∈(rawActualNativeReachedAtlas.arrows 0).source ∧
      x∈(rawActualNativeReachedAtlas.arrows 1).source ∧ x∈(rawActualNativeReachedAtlas.arrows 2).source := by
  let A := rawActualNativeReachedAtlas
  have h₀ : (0:ℝ)∈A.windows 0 := by
    change (0:ℝ)∈Ioo (-(((0:Fin 3).val:ℝ)+1)) (((0:Fin 3).val:ℝ)+1)
    norm_num
  have h₁ : (0:ℝ)∈A.windows 1 := by
    change (0:ℝ)∈Ioo (-(((1:Fin 3).val:ℝ)+1)) (((1:Fin 3).val:ℝ)+1)
    norm_num
  have h₂ : (0:ℝ)∈A.windows 2 := by
    change (0:ℝ)∈Ioo (-(((2:Fin 3).val:ℝ)+1)) (((2:Fin 3).val:ℝ)+1)
    norm_num
  have h : (0:ℝ)∈A.tripleAttained 0 1 2 := by
    rw [A.tripleAttained_eq]
    exact ⟨A.mem_attained_of_center 0 0 h₀,⟨h₀,h₁⟩,h₂⟩
  have hNo : (4:ℝ)∉A.attained := by
    rw [A.attained_eq_range]
    intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx.2
    have hr : (4:ℝ)<(i.val:ℝ)+1 := hi.2
    have hi' : (i.val:ℝ)<3 := by exact_mod_cast i.isLt
    linarith
  obtain ⟨x,hx,hs₀,hs₁,hs₂,_⟩ := A.exists_triple_originalWitness 0 1 2 0 h
  exact ⟨h,hNo,x,hx,hs₀,hs₁,hs₂⟩

#print axioms raw_actualReachedNerve_proper_with_true_threefold_witness
end RawActualNativeReachedComparisonAtlas
