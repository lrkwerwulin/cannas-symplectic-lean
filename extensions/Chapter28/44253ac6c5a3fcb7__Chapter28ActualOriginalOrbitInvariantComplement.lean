import CannasHarness.Chapter28ActualStockHaarFixedComplement
import CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalOrbitInvariantComplement
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualStockHaarFixedComplement

variable {I J N E M:Type} [Fintype I] [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local instance originalAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance activeAtlas : ChartedSpace (CircleProductModel I) T := standardCircleProductChartedSpace I

/-- The ambient torus's genuine orbit tangent at p is fixed
pointwise by each actual original stabilizer element, by
differentiating the actual commutative action identity. -/
theorem actualOriginalStockStabilizer_fixesNativeOrbitJet
    (ψ:SmoothAction Dɢ G E M) (p:M) (h:ψ.stabilizer p) (v:Dɢ) :
    let O := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E)
    (mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) (O v)=O v := by
  let a : G→M := fun g:G↦ψ.action g p
  have he : (ψ.action h.val) ∘ a=a := by
    funext g
    change ψ.action h.val (ψ.action g p)=ψ.action g p
    rw [←ψ.mul,mul_comm h.val g,ψ.mul,show ψ.action h.val p=p from h.property]
  have hAt : ContMDiff Iɢ Iₘ ∞ a := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hAh : ContMDiff Iₘ Iₘ ∞ (ψ.action h.val) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hD := mfderiv_comp (1:G) ((hAh (a 1)).mdifferentiableAt (by simp))
    ((hAt 1).mdifferentiableAt (by simp))
  have hOne : a 1=p := ψ.one p
  rw [he,hOne] at hD
  exact congrArg (fun d:Dɢ→L[ℝ]E↦d v) hD.symm

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual original native orbit tangent admits a genuine
complement preserved by the full marked stabilizer. This is
constructed by true normalized Haar projection from the same
native derivative representation, with no supplied complement,
choice of invariant Riemannian metric, or substituted orbit.
A symplectic sub-splitting and matched complex weights are separate. -/
theorem exists_actualOriginalOrbitInvariantComplement
    (ψ:SmoothAction Dɢ G E M) (p:M) (B:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T)
    (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial B c) :
    let U := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
    ∃W:Submodule ℝ E,IsCompl U W ∧
      ∀(h:ψ.stabilizer p)(w:W),(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val∈W := by
  let U := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
  let ψ₀ := actualOriginalMarkedActiveDiskAction ψ B
  let hp := actualOriginalMarkedActiveDiskAction_fixes ψ p B χ hMark
  let ρ := actualStockOriginalTangentHom ψ₀ p hp
  have hρ : Continuous (fun g:T↦ρ g) := (actualStockOriginalTangentHom_contMDiff ψ₀ p hp).continuous
  have hFix (g:T) (u:U) : ρ g u.val=u.val := by
    obtain ⟨v,hv⟩ := u.property
    change (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E) v=u.val at hv
    rw [←hv]
    change (mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial B g)) p:E→L[ℝ]E)
      ((mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E) v)=_
    rw [←hMark]
    exact actualOriginalStockStabilizer_fixesNativeOrbitJet ψ p (χ.symm g) v
  obtain ⟨W,hW,hInv⟩ := exists_actualStockInvariantComplement_of_fixedSubspace ρ hρ U hFix
  refine ⟨W,hW,fun h w↦?_⟩
  have he := hInv (χ h) w
  change (mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial B (χ h))) p:E→L[ℝ]E)
    w.val∈W at he
  rwa [←hMark,χ.symm_apply_apply] at he

#print axioms actualOriginalStockStabilizer_fixesNativeOrbitJet
#print axioms exists_actualOriginalOrbitInvariantComplement
end CannasHarness.Chapter28ActualOriginalOrbitInvariantComplement
