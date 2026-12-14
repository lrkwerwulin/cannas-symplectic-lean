import CannasHarness.Chapter30ActualKernelCrossBaseOperator

/-!
# The literal three-chart domain with genuine base transport

The source point is represented by different numbers in the three given
native base charts. No chart centre is assumed to be in the overlap.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped ContDiff

section Base

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  (c₀ c₁ c₂ : OpenPartialHomeomorph B X)

local notation "b₀₁" => (actualKernelBaseChange c₀ c₁)
local notation "b₀₂" => (actualKernelBaseChange c₀ c₂)
local notation "b₁₂" => (actualKernelBaseChange c₁ c₂)

theorem actualKernelBaseChange_chain {x : X}
    (h₀₁ : x ∈ (b₀₁).source) (h₁₂ : b₀₁ x ∈ (b₁₂).source) :
    x ∈ (b₀₂).source ∧ b₁₂ (b₀₁ x) = b₀₂ x := by
  have he := actualKernelBaseChange_same_intrinsic c₀ c₁ h₀₁
  rw [actualKernelBaseChange, OpenPartialHomeomorph.trans_source] at h₀₁ h₁₂
  constructor
  · rw [actualKernelBaseChange, OpenPartialHomeomorph.trans_source]
    refine ⟨h₀₁.1,?_⟩
    change c₀.symm x ∈ c₂.source
    rw [← he]
    exact h₁₂.2
  · change c₂ (c₁.symm (b₀₁ x)) = c₂ (c₀.symm x)
    exact congrArg c₂ he

theorem actualKernelBaseChange_chain_canFollow {x : X}
    (h₀₁ : x ∈ (b₀₁).source) (h₀₂ : x ∈ (b₀₂).source) :
    b₀₁ x ∈ (b₁₂).source := by
  have he := actualKernelBaseChange_same_intrinsic c₀ c₁ h₀₁
  have ht := (b₀₁).map_source h₀₁
  rw [actualKernelBaseChange, OpenPartialHomeomorph.trans_target] at ht
  rw [actualKernelBaseChange, OpenPartialHomeomorph.trans_source] at h₀₂ ⊢
  refine ⟨ht.1,?_⟩
  change c₁.symm (b₀₁ x) ∈ c₂.source
  rw [he]
  exact h₀₂.2

end Base

section KernelDomains

variable {B X E₀ E₁ E₂ : Type*} {V : B → Type*}
  [TopologicalSpace B] [NormedAddCommGroup X]
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  (c₀ c₁ c₂ : OpenPartialHomeomorph B X)
  (f₀ : ∀ p, V p ≃L[ℝ] E₀) (f₁ : ∀ p, V p ≃L[ℝ] E₁) (f₂ : ∀ p, V p ≃L[ℝ] E₂)
  (Q : ∀ p, V p →L[ℝ] V p) (a₀ a₁ a₂ : X)

local notation "b₀₁" => (actualKernelBaseChange c₀ c₁)
local notation "b₀₂" => (actualKernelBaseChange c₀ c₂)
local notation "b₂₀" => (actualKernelBaseChange c₂ c₀)
local notation "b₁₂" => (actualKernelBaseChange c₁ c₂)
local notation "b₂₁" => (actualKernelBaseChange c₂ c₁)
local notation "W₀" => (crossBaseKernelWindow c₀ f₀ Q a₀)
local notation "W₁" => (crossBaseKernelWindow c₁ f₁ Q a₁)
local notation "W₂" => (crossBaseKernelWindow c₂ f₂ Q a₂)
local notation "D₀₁" => (crossBaseKernelDomain c₀ c₁ f₀ f₁ Q a₀ a₁)
local notation "D₁₀" => (crossBaseKernelDomain c₁ c₀ f₁ f₀ Q a₁ a₀)
local notation "D₀₂" => (crossBaseKernelDomain c₀ c₂ f₀ f₂ Q a₀ a₂)
local notation "D₁₂" => (crossBaseKernelDomain c₁ c₂ f₁ f₂ Q a₁ a₂)
local notation "D₂₁" => (crossBaseKernelDomain c₂ c₁ f₂ f₁ Q a₂ a₁)

def crossBaseTripleKernelDomain : Set X :=
  D₀₁ ∩ b₀₁ ⁻¹' D₁₂

local notation "T₀" => (crossBaseTripleKernelDomain c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂)
local notation "T₂" => (crossBaseTripleKernelDomain c₂ c₁ c₀ f₂ f₁ f₀ Q a₂ a₁ a₀)

theorem crossBaseTripleKernelDomain_mem {x : X} :
    x ∈ T₀ ↔ x ∈ (b₀₁).source ∧ x ∈ (b₀₂).source ∧
      x ∈ W₀ ∧ b₀₁ x ∈ W₁ ∧ b₀₂ x ∈ W₂ := by
  constructor
  · intro hx
    have h₀₁ : x ∈ D₀₁ := hx.1
    have h₁₂ : b₀₁ x ∈ D₁₂ := hx.2
    obtain ⟨hs, he⟩ := actualKernelBaseChange_chain c₀ c₁ c₂ h₀₁.1.1 h₁₂.1.1
    have hw₂ : b₁₂ (b₀₁ x) ∈ W₂ := h₁₂.2
    exact ⟨h₀₁.1.1, hs, h₀₁.1.2, h₀₁.2, he ▸ hw₂⟩
  · rintro ⟨h₀₁,h₀₂,hw₀,hw₁,hw₂⟩
    have h₁₂ := actualKernelBaseChange_chain_canFollow c₀ c₁ c₂ h₀₁ h₀₂
    have he := (actualKernelBaseChange_chain c₀ c₁ c₂ h₀₁ h₁₂).2
    refine ⟨⟨⟨h₀₁,hw₀⟩,hw₁⟩,⟨⟨h₁₂,hw₁⟩,?_⟩⟩
    change b₁₂ (b₀₁ x) ∈ W₂
    rw [he]
    exact hw₂

theorem crossBaseTripleKernelDomain_direct : T₀ ⊆ D₀₂ := by
  intro x hx
  obtain ⟨_,hs,hw₀,_,hw₂⟩ := (crossBaseTripleKernelDomain_mem c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂).mp hx
  exact ⟨⟨hs,hw₀⟩,hw₂⟩

theorem crossBaseTripleKernelDomain_mid : MapsTo b₀₁ T₀ (D₁₀ ∩ D₁₂) := fun _ hx =>
  ⟨crossBaseKernelDomain_mapsTo c₀ c₁ f₀ f₁ Q a₀ a₁ hx.1,hx.2⟩

theorem crossBaseTripleKernelDomain_mapsTo : MapsTo b₀₂ T₀ T₂ := by
  intro x hx
  have h₀₁ : x ∈ D₀₁ := hx.1
  have h₁₂ : b₀₁ x ∈ D₁₂ := hx.2
  have hmid := crossBaseTripleKernelDomain_mid c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂ hx
  have hy : b₁₂ (b₀₁ x) ∈ D₂₁ := crossBaseKernelDomain_mapsTo c₁ c₂ f₁ f₂ Q a₁ a₂ h₁₂
  have hbase := (actualKernelBaseChange_chain c₀ c₁ c₂ h₀₁.1.1 h₁₂.1.1).2
  rw [hbase] at hy
  refine ⟨hy,?_⟩
  change b₂₁ (b₀₂ x) ∈ D₁₀
  rw [← hbase]
  change (b₁₂).symm (b₁₂ (b₀₁ x)) ∈ D₁₀
  rw [(b₁₂).left_inv h₁₂.1.1]
  exact hmid.1

theorem crossBaseTripleKernelDomain_image : b₀₂ '' T₀ = T₂ := by
  refine Set.Subset.antisymm (crossBaseTripleKernelDomain_mapsTo c₀ c₁ c₂ f₀ f₁ f₂ Q a₀ a₁ a₂).image_subset ?_
  intro y hy
  have hv := crossBaseTripleKernelDomain_direct c₂ c₁ c₀ f₂ f₁ f₀ Q a₂ a₁ a₀ hy
  exact ⟨b₂₀ y, crossBaseTripleKernelDomain_mapsTo c₂ c₁ c₀ f₂ f₁ f₀ Q a₂ a₁ a₀ hy,
    (b₂₀).left_inv hv.1.1⟩

theorem crossBaseTripleKernelDomain_isOpen [NormedSpace ℝ X]
    [CompleteSpace E₀] [CompleteSpace E₁] [CompleteSpace E₂] {n : ℕ∞ω}
    (hP₀ : ContDiffOn ℝ n (actualProjectionInBaseChart c₀ f₀ Q) c₀.target)
    (hP₁ : ContDiffOn ℝ n (actualProjectionInBaseChart c₁ f₁ Q) c₁.target)
    (hP₂ : ContDiffOn ℝ n (actualProjectionInBaseChart c₂ f₂ Q) c₂.target) :
    IsOpen T₀ :=
  ((b₀₁).continuousOn.mono (fun _ (hx : _ ∈ D₀₁) => hx.1.1)).isOpen_inter_preimage
    (crossBaseKernelDomain_isOpen c₀ c₁ f₀ f₁ Q a₀ a₁ hP₀ hP₁)
    (crossBaseKernelDomain_isOpen c₁ c₂ f₁ f₂ Q a₁ a₂ hP₁ hP₂)

end KernelDomains

end Cannas.ActualMovingKernel
