import CannasHarness.Chapter28ActualNativeOrbitProductJetTube
import CannasHarness.Chapter28ActualNativeCenteredInverseJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeAmbientDiskCoprodJet
open CannasHarness.Chapter28ActualNativeOrbitProductJetTube
open CannasHarness.Chapter28ActualNativeCenteredInverseJet

variable {D F E L M:Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [Group L] [ChartedSpace D L]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction L M]
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iᵗ" => 𝓘(ℝ,F)
local notation "Iᴾ" => (Iᴸ.prod Iᵗ)
local notation "Iₘ" => 𝓘(ℝ,E)

/-- Passing from the inherited open disk to the ambient product
does not lose either block of the full original chart jet. Its
restriction agrees with genuine group translation of the disk.
The proof compares derivatives through the identity-jet inclusion,
not merely their restrictions to the zero orbit. -/
theorem actualAmbientOpenDiskProduct_coprodJet
    (U:Opens F) (z:U) (hz:z.val=0) (s:U→M)
    (hAct:ContMDiff (Iᴸ.prod Iₘ) Iₘ ∞ (fun x:L×M↦x.1•x.2))
    (hS:ContMDiff Iᵗ Iₘ ∞ s)
    (C:PartialDiffeomorph Iᴾ Iₘ (L×F) M ∞) (hc:((1:L),(0:F))∈C.source)
    (hVal:∀ x∈C.source,∃ y:U,y.val=x.2 ∧ C x=x.1•s y) :
    (mfderiv Iᴾ Iₘ (C:L×F→M) (1,0):(D×F)→L[ℝ]E)=
      (rawActualMarkedComplementOrbitJet («D»:=D) («F»:=E) («L»:=L) s z).coprod
        (rawActualMarkedTransverseJet (E:=F) («F»:=E) s z) := by
  let x₀ : L×F := (1,0)
  let a : L×U := (1,z)
  let j : L×U→L×F := Prod.map id Subtype.val
  have hja : j a=x₀ := Prod.ext rfl hz
  have hJ : HasMFDerivAt Iᴾ Iᴾ j a (ContinuousLinearMap.id ℝ (D×F)) := by
    have h₁ := hasMFDerivAt_id (I:=Iᴸ) (1:L)
    have h₂ := actualNativeOpenVectorSubtype_hasMFDerivAt U z
    have h := h₁.prodMap (p:=a) h₂
    have hLin : ((mfderiv Iᴸ Iᴸ (@id L) 1:D→L[ℝ]D).prodMap
        (mfderiv Iᵗ Iᵗ (Subtype.val:U→F) z:F→L[ℝ]F))=ContinuousLinearMap.id ℝ (D×F) := by
      rw [h₁.mfderiv,h₂.mfderiv]
      rfl
    exact h.congr_mfderiv hLin
  have hC : HasMFDerivAt Iᴾ Iₘ C x₀ (mfderiv Iᴾ Iₘ (C:L×F→M) x₀) :=
    (C.mdifferentiableAt (by simp) hc).hasMFDerivAt
  rw [←hja] at hC
  have hComp : (mfderiv Iᴾ Iₘ (C:L×F→M) (j a):(D×F)→L[ℝ]E).comp
      (ContinuousLinearMap.id ℝ (D×F))=mfderiv Iᴾ Iₘ (C:L×F→M) x₀ := by
    rw [hja,ContinuousLinearMap.comp_id]
  have hCJ := (hC.comp a hJ).congr_mfderiv hComp
  have hNear : ∀ᶠ q in 𝓝 a,j q∈C.source :=
    hJ.continuousAt.eventually (C.open_source.mem_nhds (hja.symm ▸ hc))
  have hProd : rawNativeMarkedOrbitProduct (L:=L) s=ᶠ[𝓝 a] (C:L×F→M)∘j := by
    filter_upwards [hNear] with q hq
    obtain ⟨y,hy,he⟩ := hVal (j q) hq
    have h : y=q.2 := Subtype.ext hy
    change q.1•s q.2=C (j q)
    exact (congrArg (fun w:U↦q.1•s w) h.symm).trans he.symm
  have hEq := (hCJ.congr_of_eventuallyEq hProd).mfderiv
  exact hEq.symm.trans (actualNativeMarkedOrbitProductJet s z hAct hS)

#print axioms actualAmbientOpenDiskProduct_coprodJet
end CannasHarness.Chapter28ActualNativeAmbientDiskCoprodJet
