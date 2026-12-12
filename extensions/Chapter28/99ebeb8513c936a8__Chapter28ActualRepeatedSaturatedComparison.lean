import CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualRepeatedSaturatedComparison
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra

variable {E F M N:Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "C" => PartialDiffeomorph I₀ I₁ M N ∞
local notation "T" => PartialDiffeomorph I₁ I₁ N N ∞

/-- The genuine difference of two actual comparisons of the same
two original systems, in the target original manifold. -/
def actualRepeatedNativeComparison (e f:C) : T := e.symm.trans f

variable {G V:Type} [TopologicalSpace V] {a:G→M→M} {b:G→N→N}
  {μ:M→V} {ν:N→V} {Ω:Form E M 2} {Λ:Form F N 2}
  {O₀ O₁ O₂:Set V}

/-- The literal inverse-then-forward difference of the actual
saturated time-one maps is an original symplectic self-comparison;
source and target are identical saturations of the physical overlap. -/
theorem actualRepeatedNativeComparison_saturated {e₀ e₁:PartialDiffeomorph I₀ I₁ M N ∞}
    (h₀:ActualNativeSaturatedComparison a b μ ν Ω Λ O₀ e₀)
    (h₁:ActualNativeSaturatedComparison a b μ ν Ω Λ O₁ e₁) :
    ActualNativeSaturatedComparison b b ν ν Λ Λ (O₀∩O₁) (actualRepeatedNativeComparison (E:=E) (F:=F) (M:=M) (N:=N) e₀ e₁) :=
  h₀.actualSymm.actualTrans h₁

/-- Exact source/target in the two *original* physical spaces.
Each actual comparison maps the common original source onto the
common original target, and the replacement is defined there. -/
theorem actualRepeatedNativeComparison_originalIntersections {e₀ e₁:PartialDiffeomorph I₀ I₁ M N ∞}
    (h₀:ActualNativeSaturatedComparison a b μ ν Ω Λ O₀ e₀)
    (h₁:ActualNativeSaturatedComparison a b μ ν Ω Λ O₁ e₁) :
    let B := actualRepeatedNativeComparison (E:=E) (F:=F) (M:=M) (N:=N) e₀ e₁
    e₀.source∩e₁.source=μ ⁻¹' (O₀∩O₁) ∧
    e₀.target∩e₁.target=ν ⁻¹' (O₀∩O₁) ∧
    B.source=e₀.target∩e₁.target ∧ B.target=e₀.target∩e₁.target ∧
    (e₀:M→N) '' (e₀.source∩e₁.source)=e₀.target∩e₁.target ∧
    (e₁:M→N) '' (e₀.source∩e₁.source)=e₀.target∩e₁.target := by
  intro B
  have hS : e₀.source∩e₁.source=μ ⁻¹' (O₀∩O₁) := by
    rw [h₀.source_eq,h₁.source_eq]; rfl
  have hT : e₀.target∩e₁.target=ν ⁻¹' (O₀∩O₁) := by
    rw [h₀.target_eq,h₁.target_eq]; rfl
  have hB := actualRepeatedNativeComparison_saturated h₀ h₁
  refine ⟨hS,hT,hB.source_eq.trans hT.symm,hB.target_eq.trans hT.symm,?_,?_⟩
  · rw [hS,hT]
    apply Subset.antisymm
    · rintro y ⟨x,hx,rfl⟩
      have hx₀ : x∈e₀.source := (h₀.source_iff x).mpr hx.1
      show ν (e₀ x)∈O₀∩O₁
      rw [h₀.physical_moment x hx₀]
      exact hx
    · intro y hy
      have hy₀ : y∈e₀.target := (h₀.target_iff y).mpr hy.1
      refine ⟨e₀.symm y,?_,e₀.right_inv hy₀⟩
      show μ (e₀.symm y)∈O₀∩O₁
      rw [h₀.inverse_moment y hy₀]
      exact hy
  · rw [hS,hT]
    apply Subset.antisymm
    · rintro y ⟨x,hx,rfl⟩
      have hx₁ : x∈e₁.source := (h₁.source_iff x).mpr hx.2
      show ν (e₁ x)∈O₀∩O₁
      rw [h₁.physical_moment x hx₁]
      exact hx
    · intro y hy
      have hy₁ : y∈e₁.target := (h₁.target_iff y).mpr hy.2
      refine ⟨e₁.symm y,?_,e₁.right_inv hy₁⟩
      show μ (e₁.symm y)∈O₀∩O₁
      rw [h₁.inverse_moment y hy₁]
      exact hy

/-- Genuinely attained physical values in a window agree on both
original systems, not merely the ambient chosen open subsets. -/
theorem actualNativeSaturated_attainedWindow {e₀:PartialDiffeomorph I₀ I₁ M N ∞}
    (h:ActualNativeSaturatedComparison a b μ ν Ω Λ O₀ e₀) :
    range μ∩O₀=range ν∩O₀ := by
  ext y
  constructor
  · rintro ⟨⟨x,rfl⟩,hX⟩
    have hx : x∈e₀.source := (h.source_iff x).mpr hX
    exact ⟨⟨e₀ x,h.physical_moment x hx⟩,hX⟩
  · rintro ⟨⟨x,rfl⟩,hX⟩
    have hx : x∈e₀.target := (h.target_iff x).mpr hX
    exact ⟨⟨e₀.symm x,h.inverse_moment x hx⟩,hX⟩

/-- The whole successive difference source and target are exactly
THE THREE common original windows. The literal direct comparison
agrees with the genuine composite there by cancelling the true
middle inverse, not by supposing independent maps happen to agree. -/
theorem actualRepeatedNativeComparison_triple {e₀ e₁ e₂:PartialDiffeomorph I₀ I₁ M N ∞}
    (h₀:ActualNativeSaturatedComparison a b μ ν Ω Λ O₀ e₀)
    (h₁:ActualNativeSaturatedComparison a b μ ν Ω Λ O₁ e₁)
    (h₂:ActualNativeSaturatedComparison a b μ ν Ω Λ O₂ e₂) :
    let B₀₁ := actualRepeatedNativeComparison (E:=E) (F:=F) (M:=M) (N:=N) e₀ e₁
    let B₁₂ := actualRepeatedNativeComparison (E:=E) (F:=F) (M:=M) (N:=N) e₁ e₂
    let B₀₂ := actualRepeatedNativeComparison (E:=E) (F:=F) (M:=M) (N:=N) e₀ e₂
    let Q := ν ⁻¹' ((O₀∩O₁)∩O₂)
    (B₀₁.trans B₁₂).source=Q ∧ (B₀₁.trans B₁₂).target=Q ∧
    B₀₂.source∩(B₀₁.trans B₁₂).source=Q ∧
    EqOn B₀₂ (B₁₂∘B₀₁) Q := by
  intro B₀₁ B₁₂ B₀₂ Q
  have h₀₁ := actualRepeatedNativeComparison_saturated h₀ h₁
  have h₁₂ := actualRepeatedNativeComparison_saturated h₁ h₂
  have h₀₂ := actualRepeatedNativeComparison_saturated h₀ h₂
  have hComp := h₀₁.actualTrans h₁₂
  have hW : (O₀∩O₁)∩(O₁∩O₂)=(O₀∩O₁)∩O₂ := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1,hx.2.2⟩
    · intro hx
      exact ⟨hx.1,⟨hx.1.2,hx.2⟩⟩
  have hS : (B₀₁.trans B₁₂).source=Q := by rw [hComp.source_eq,hW]
  have hT : (B₀₁.trans B₁₂).target=Q := by rw [hComp.target_eq,hW]
  have hQ₀₂ : Q⊆B₀₂.source := by
    intro y hy
    exact (h₀₂.source_iff y).mpr ⟨hy.1.1,hy.2⟩
  refine ⟨hS,hT,?_,?_⟩
  · rw [hS]
    exact inter_eq_right.mpr hQ₀₂
  · intro y hy
    have hy₀₁ : y∈B₀₁.source := (h₀₁.source_iff y).mpr hy.1
    have hy₁ : e₀.symm y∈e₁.source := hy₀₁.2
    change e₂ (e₀.symm y)=e₂ (e₁.symm (e₁ (e₀.symm y)))
    exact (congrArg (e₂:M→N) (e₁.left_inv hy₁)).symm

#print axioms actualRepeatedNativeComparison_saturated
#print axioms actualRepeatedNativeComparison_originalIntersections
#print axioms actualNativeSaturated_attainedWindow
#print axioms actualRepeatedNativeComparison_triple
end CannasHarness.Chapter28ActualRepeatedSaturatedComparison
