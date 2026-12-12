import CannasHarness.Chapter28ActualNativeMarkedTransitionTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeMarkedTripleTransition
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport

variable {E₀ E₁ E₂ D₀ D₁ D₂ M₀ M₁ M₂ X₀ X₁ X₂:Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup D₀] [NormedSpace ℝ D₀]
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂]
  [TopologicalSpace M₀] [ChartedSpace E₀ M₀]
  [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
  [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
  [TopologicalSpace X₀] [ChartedSpace D₀ X₀]
  [TopologicalSpace X₁] [ChartedSpace D₁ X₁]
  [TopologicalSpace X₂] [ChartedSpace D₂ X₂]
local notation "I₀" => 𝓘(ℝ,D₀)
local notation "I₁" => 𝓘(ℝ,D₁)
local notation "I₂" => 𝓘(ℝ,D₂)
local notation "J₀" => 𝓘(ℝ,E₀)
local notation "J₁" => 𝓘(ℝ,E₁)
local notation "J₂" => 𝓘(ℝ,E₂)

/-- The whole genuine domain of the two actual successive transitions.
The second source is pulled back by the actual first transition. -/
def actualSuccessiveNativeOverlap
    (t₀₁:PartialDiffeomorph I₀ I₁ X₀ X₁ ∞)
    (t₁₂:PartialDiffeomorph I₁ I₂ X₁ X₂ ∞) : Set X₀ :=
  t₀₁.source ∩ t₀₁ ⁻¹' t₁₂.source

theorem actualSuccessiveNativeOverlap_open
    (t₀₁:PartialDiffeomorph I₀ I₁ X₀ X₁ ∞)
    (t₁₂:PartialDiffeomorph I₁ I₂ X₁ X₂ ∞) :
    IsOpen (actualSuccessiveNativeOverlap t₀₁ t₁₂) :=
  t₀₁.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage t₀₁.open_source t₁₂.open_source

/-- Exact underlying five simultaneous source/target conditions.
Only the inverse of the genuine window in the middle is canceled;
its image condition is retained. -/
theorem actualMarkedSuccessiveOverlap_iff
    (e₀:PartialDiffeomorph I₀ J₀ X₀ M₀ ∞) (e₁:PartialDiffeomorph I₁ J₁ X₁ M₁ ∞)
    (e₂:PartialDiffeomorph I₂ J₂ X₂ M₂ ∞)
    (b₀₁:PartialDiffeomorph J₀ J₁ M₀ M₁ ∞) (b₁₂:PartialDiffeomorph J₁ J₂ M₁ M₂ ∞)
    (x:X₀) :
    x∈actualSuccessiveNativeOverlap (actualNativeMarkedTransition e₀ b₀₁ e₁)
      (actualNativeMarkedTransition e₁ b₁₂ e₂) ↔
    x∈e₀.source ∧ e₀ x∈b₀₁.source ∧ b₀₁ (e₀ x)∈e₁.target ∧
      b₀₁ (e₀ x)∈b₁₂.source ∧ b₁₂ (b₀₁ (e₀ x))∈e₂.target := by
  let y := b₀₁ (e₀ x)
  let z := e₁.symm y
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨hx,hb,he⟩ := (actualNativeMarkedTransition_source e₀ b₀₁ e₁ x).mp h₁
    have hz : e₁ z=y := e₁.right_inv he
    have h₂' : z∈(actualNativeMarkedTransition e₁ b₁₂ e₂).source := h₂
    obtain ⟨_,hy,hw⟩ := (actualNativeMarkedTransition_source e₁ b₁₂ e₂ z).mp h₂'
    rw [hz] at hy hw
    exact ⟨hx,hb,he,hy,hw⟩
  · rintro ⟨hx,hb,he,hy,hw⟩
    have hz : e₁ z=y := e₁.right_inv he
    refine ⟨(actualNativeMarkedTransition_source e₀ b₀₁ e₁ x).mpr ⟨hx,hb,he⟩,?_⟩
    change z∈(actualNativeMarkedTransition e₁ b₁₂ e₂).source
    exact (actualNativeMarkedTransition_source e₁ b₁₂ e₂ z).mpr
      ⟨e₁.map_target he,hz.symm ▸ hy,by rw [hz]; exact hw⟩

/-- The direct native chart transition is formed using the literal
composed original comparison. It has the required source there and
equals the two chart changes in their actual order. -/
theorem actualMarkedSuccessiveOverlap_comp
    (e₀:PartialDiffeomorph I₀ J₀ X₀ M₀ ∞) (e₁:PartialDiffeomorph I₁ J₁ X₁ M₁ ∞)
    (e₂:PartialDiffeomorph I₂ J₂ X₂ M₂ ∞)
    (b₀₁:PartialDiffeomorph J₀ J₁ M₀ M₁ ∞) (b₁₂:PartialDiffeomorph J₁ J₂ M₁ M₂ ∞) :
    let t₀₁ := actualNativeMarkedTransition e₀ b₀₁ e₁
    let t₁₂ := actualNativeMarkedTransition e₁ b₁₂ e₂
    let t₀₂ := actualNativeMarkedTransition e₀ (b₀₁.trans b₁₂) e₂
    MapsTo id (actualSuccessiveNativeOverlap t₀₁ t₁₂) t₀₂.source ∧
      EqOn t₀₂ (t₁₂∘t₀₁) (actualSuccessiveNativeOverlap t₀₁ t₁₂) := by
  intro t₀₁ t₁₂ t₀₂
  constructor
  · intro x hx
    obtain ⟨he,hb,_,hc,ht⟩ := (actualMarkedSuccessiveOverlap_iff e₀ e₁ e₂ b₀₁ b₁₂ x).mp hx
    exact (actualNativeMarkedTransition_source e₀ (b₀₁.trans b₁₂) e₂ x).mpr ⟨he,⟨hb,hc⟩,ht⟩
  · intro x hx
    have hc := ((actualMarkedSuccessiveOverlap_iff e₀ e₁ e₂ b₀₁ b₁₂ x).mp hx).2.2.1
    change e₂.symm (b₁₂ (b₀₁ (e₀ x)))=e₂.symm (b₁₂ (e₁ (e₁.symm (b₀₁ (e₀ x)))))
    exact congrArg (fun q:M₁↦e₂.symm (b₁₂ q)) (e₁.right_inv hc).symm

/-- If the direct comparison was chosen independently, the three
genuine windows are intersected. Agreement of the original maps on
their common comparison domain is a real separate hypothesis. -/
theorem actualMarkedTripleOverlap_comp_of_comparisons
    (e₀:PartialDiffeomorph I₀ J₀ X₀ M₀ ∞) (e₁:PartialDiffeomorph I₁ J₁ X₁ M₁ ∞)
    (e₂:PartialDiffeomorph I₂ J₂ X₂ M₂ ∞)
    (b₀₁:PartialDiffeomorph J₀ J₁ M₀ M₁ ∞) (b₁₂:PartialDiffeomorph J₁ J₂ M₁ M₂ ∞)
    (b₀₂:PartialDiffeomorph J₀ J₂ M₀ M₂ ∞)
    (hb:EqOn b₀₂ (b₁₂∘b₀₁) (b₀₂.source ∩ (b₀₁.trans b₁₂).source)) :
    let t₀₁ := actualNativeMarkedTransition e₀ b₀₁ e₁
    let t₁₂ := actualNativeMarkedTransition e₁ b₁₂ e₂
    let t₀₂ := actualNativeMarkedTransition e₀ b₀₂ e₂
    let U := actualSuccessiveNativeOverlap t₀₁ t₁₂ ∩ t₀₂.source
    IsOpen U ∧ EqOn t₀₂ (t₁₂∘t₀₁) U := by
  intro t₀₁ t₁₂ t₀₂ U
  refine ⟨(actualSuccessiveNativeOverlap_open t₀₁ t₁₂).inter t₀₂.open_source,?_⟩
  intro x hx
  obtain ⟨_,hb₁,he,hb₂,_⟩ := (actualMarkedSuccessiveOverlap_iff e₀ e₁ e₂ b₀₁ b₁₂ x).mp hx.1
  have hb₀ := ((actualNativeMarkedTransition_source e₀ b₀₂ e₂ x).mp hx.2).2.1
  have heq := hb (show e₀ x∈b₀₂.source ∩ (b₀₁.trans b₁₂).source from ⟨hb₀,⟨hb₁,hb₂⟩⟩)
  change e₂.symm (b₀₂ (e₀ x))=e₂.symm (b₁₂ (e₁ (e₁.symm (b₀₁ (e₀ x)))))
  exact (congrArg (fun q:M₂↦e₂.symm q) heq).trans
    (congrArg (fun q:M₁↦e₂.symm (b₁₂ q)) (e₁.right_inv he).symm)

/-- The genuine identity comparison on a single original manifold. -/
def actualNativeIdentityComparison : PartialDiffeomorph J₀ J₀ M₀ M₀ ∞ :=
  (Diffeomorph.refl J₀ M₀ ∞).toPartialDiffeomorph

/-- In the actual same-manifold chart case the triple overlap is
exactly the inverse image of the middle and final chart targets
inside the first source. No additional comparison-map agreement is
needed for this case. -/
theorem actualSameOriginalTripleOverlap
    (e₀:PartialDiffeomorph I₀ J₀ X₀ M₀ ∞) (e₁:PartialDiffeomorph I₁ J₀ X₁ M₀ ∞)
    (e₂:PartialDiffeomorph I₂ J₀ X₂ M₀ ∞) (x:X₀) :
    let b : PartialDiffeomorph J₀ J₀ M₀ M₀ ∞ := actualNativeIdentityComparison
    let t₀₁ := actualNativeMarkedTransition e₀ b e₁
    let t₁₂ := actualNativeMarkedTransition e₁ b e₂
    let t₀₂ := actualNativeMarkedTransition e₀ b e₂
    (x∈actualSuccessiveNativeOverlap t₀₁ t₁₂ ↔ x∈(e₀.source:Set X₀) ∧ e₀ x∈((e₁.target:Set M₀) ∩ e₂.target)) ∧
    (x∈actualSuccessiveNativeOverlap t₀₁ t₁₂ → x∈t₀₂.source ∧ t₀₂ x=t₁₂ (t₀₁ x)) := by
  intro b t₀₁ t₁₂ t₀₂
  have hb (q:M₀) : b q=q := rfl
  have hS : b.source=univ := rfl
  have hiff := actualMarkedSuccessiveOverlap_iff e₀ e₁ e₂ b b x
  rw [hS,hb,hb] at hiff
  simp only [mem_univ,true_and] at hiff
  refine ⟨hiff,?_⟩
  intro hx
  obtain ⟨hx₀,hx₁,hx₂⟩ := hiff.mp hx
  refine ⟨(actualNativeMarkedTransition_source e₀ b e₂ x).mpr ⟨hx₀,?_⟩,?_⟩
  · rw [hS,hb]
    exact ⟨mem_univ _,hx₂⟩
  · change e₂.symm (b (e₀ x))=e₂.symm (b (e₁ (e₁.symm (b (e₀ x)))))
    change e₂.symm (e₀ x)=e₂.symm (e₁ (e₁.symm (e₀ x)))
    exact congrArg (fun q:M₀↦e₂.symm q) (e₁.right_inv hx₁).symm

#print axioms actualSuccessiveNativeOverlap_open
#print axioms actualMarkedSuccessiveOverlap_iff
#print axioms actualMarkedSuccessiveOverlap_comp
#print axioms actualMarkedTripleOverlap_comp_of_comparisons
#print axioms actualSameOriginalTripleOverlap
end CannasHarness.Chapter28ActualNativeMarkedTripleTransition
