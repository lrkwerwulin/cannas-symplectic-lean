import CannasHarness.CodexAIGCChapter27KernelContractionHeight

set_option autoImplicit false
open Set ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27AmbientKernelProduct

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- C³ adapter of the archived ambient-chart splitting argument. It
supplies the precise critical product chart used by the checked global
scalar-height criterion, without building an extra atlas. -/
theorem exists_criticalKernelProductChart_of_ambient
    {h : M → ℝ} (p : M) (τ : OpenPartialHomeomorph M E)
    (hp : p ∈ τ.source) (h0 : τ p = 0)
    (hτ : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 (τ : M → E) τ.source)
    (hτs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) 3 (τ.symm : E → M) τ.target)
    (K N : Submodule ℝ E) (hKN : IsCompl K N)
    (hcrit : ∀ q ∈ τ.source, τ q ∈ K → mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h q = 0) :
    ∃ κ : OpenPartialHomeomorph M (K × N), p ∈ κ.source ∧ κ p = (0, 0) ∧
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) 3 (κ : M → K × N) κ.source ∧
      ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) 3 (κ.symm : K × N → M) κ.target ∧
      ∀ q ∈ κ.source, (κ q).2 = 0 → mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) h q = 0 := by
  let A : (K × N) ≃L[ℝ] E := (K.prodEquivOfIsCompl N hKN).toContinuousLinearEquiv
  let J := A.symm.toHomeomorph.toOpenPartialHomeomorph
  let κ := τ.trans J
  have hS : κ.source = τ.source := by
    rw [OpenPartialHomeomorph.trans_source]
    change τ.source ∩ (τ : M → E) ⁻¹' univ = τ.source
    rw [preimage_univ,inter_univ]
  have h0κ : κ p = 0 := by
    change A.symm (τ p) = 0
    rw [h0,map_zero]
  have hA : ContMDiff 𝓘(ℝ,K × N) 𝓘(ℝ,E) 3 (A : K × N → E) := A.contDiff.contMDiff
  have hAs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,K × N) 3 (A.symm : E → K × N) :=
    A.symm.contDiff.contMDiff
  have hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,K × N) 3 (κ : M → K × N) κ.source := by
    rw [hS]
    exact hAs.comp_contMDiffOn hτ
  have hT : MapsTo (A : K × N → E) κ.target τ.target := by
    intro v hv
    rw [OpenPartialHomeomorph.trans_target] at hv
    exact hv.2
  have hi : ContMDiffOn 𝓘(ℝ,K × N) 𝓘(ℝ,E) 3 (κ.symm : K × N → M) κ.target :=
    hτs.comp hA.contMDiffOn hT
  have hker (v : E) : v ∈ K ↔ (A.symm v).2 = 0 := by
    constructor
    · intro hv
      let z : K × N := (⟨v,hv⟩,0)
      have hz : A z = v := by
        change v + ((0 : N) : E) = v
        rw [Submodule.coe_zero,add_zero]
      have hEq : A.symm v = z := by rw [← hz,A.symm_apply_apply]
      exact congrArg Prod.snd hEq
    · intro hv
      have hEq : ((A.symm v).1 : E) + ((A.symm v).2 : E) = v := A.apply_symm_apply v
      rw [hv,Submodule.coe_zero,add_zero] at hEq
      exact hEq ▸ (A.symm v).1.property
  have hpκ : p ∈ κ.source := hS.symm ▸ hp
  refine ⟨κ,hpκ,?_,hf,hi,?_⟩
  · exact h0κ
  · intro q hq hq0
    exact hcrit q (hS ▸ hq) ((hker (τ q)).mpr hq0)

end CannasHarness.Smooth.Ch27AmbientKernelProduct
