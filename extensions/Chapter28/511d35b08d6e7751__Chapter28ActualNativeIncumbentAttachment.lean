import CannasHarness.Chapter28ActualNativeTargetSupportedComposition
import CannasHarness.Chapter28ActualNativeSaturatedTwoWindowGlue

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeIncumbentAttachment
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeSaturatedTwoWindowGlue
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition

variable {G V E F M P:Type} [TopologicalSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "T" => PartialDiffeomorph I₀ I₁ M P ∞
variable {a:G→M→M} {b:G→P→P} {μ:M→V} {ν:P→V}
  {Ω:Form E M 2} {Λ:Form F P 2} {L R:Set V}

/-- Attach the new chart by the inverse of the actual forward
seam gauge. The incumbent is unchanged everywhere on its old
domain, not just outside a support bound. The new arrow itself
is unchanged off its physical correction support. -/
theorem exists_actualNativeIncumbentAttachment
    (e f:T) (he:ActualNativeSaturatedComparison a b μ ν Ω Λ L e)
    (hf:ActualNativeSaturatedComparison a b μ ν Ω Λ R f)
    (B:ActualNativeTargetSupportedGauge b ν Λ)
    (hF:EqOn (B.gauge∘e) f (e.source∩f.source)) :
    ∃g:T,ActualNativeSaturatedComparison a b μ ν Ω Λ (L∪R) g ∧
      EqOn g e e.source ∧ EqOn g (B.gauge.symm∘f) f.source ∧
      EqOn g f (f.source∩μ ⁻¹' B.physicalSupportᶜ) ∧
      e.source⊆g.source ∧ e.target⊆g.target := by
  let u := f.trans B.actualInverse.gauge
  have hu : ActualNativeSaturatedComparison a b μ ν Ω Λ R u := by
    simpa only [inter_univ,u] using hf.actualTrans B.actualInverse.checked
  have hus : u.source=f.source := hu.source_eq.trans hf.source_eq.symm
  have hEq : EqOn (e:M→P) u (e.source∩u.source) := by
    intro x hx
    have hxf : x∈f.source := hus ▸ hx.2
    change e x=B.gauge.symm (f x)
    exact (B.left_inverse (e x)).symm.trans (congrArg (B.gauge.symm:P→P) (hF ⟨hx.1,hxf⟩))
  obtain ⟨g,hg,hOld,hNew⟩ := exists_actualNativeSaturatedComparison_glueTwo e u he hu hEq
  have hNext : EqOn g (B.gauge.symm∘f) f.source :=
    fun _ hx↦hNew (hus.symm ▸ hx)
  refine ⟨g,hg,hOld,hNext,?_,?_,?_⟩
  · intro x hx
    have hνx : ν (f x)∉B.physicalSupport := (hf.physical_moment x hx.1).symm ▸ hx.2
    exact (hNext hx.1).trans (B.actualInverse.stationary _ hνx)
  · intro x hx
    exact (hg.source_iff x).mpr (Or.inl ((he.source_iff x).mp hx))
  · intro y hy
    exact (hg.target_iff y).mpr (Or.inl ((he.target_iff y).mp hy))

#print axioms exists_actualNativeIncumbentAttachment
end CannasHarness.Chapter28ActualNativeIncumbentAttachment
