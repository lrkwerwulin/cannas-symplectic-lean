import CannasHarness.Chapter28ActualClosedStabilizerIdentityPropagation
import CannasHarness.Chapter28ActualOriginalFullStabilizerNativeRep

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualClosedStabilizerFaithfulSlice
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullStabilizerNativeRep
open CannasHarness.Chapter28ActualClosedStabilizerIdentityPropagation
open CannasHarness.Chapter28ActualClosedStabilizerParameterWindow
open CannasHarness.Chapter28ActualClosedStabilizerHaarGermData
open CannasHarness.Chapter28ActualSourceActionCoordinateWindow

variable {N E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Iₘ" => 𝓘(ℝ,E)

variable [Fintype N] [CompleteSpace E]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

variable [PreconnectedSpace M]

/-- Convert the exact ORIGINAL ambient identity-jet kernel implication
into injectivity of the same restricted representation. The only global
assumption on the original action here is genuine effectivity. -/
theorem actualOriginalNativeSliceRep_faithful_of_kernel
    (ψ:SmoothAction Dɢ G E M) (p:M) (W:Submodule ℝ E)
    (Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W))
    (hKer:∀h:ψ.stabilizer p,Q h=1 →
      (mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) : Injective Q := by
  apply (injective_iff_map_eq_one Q).mpr
  intro h hQ
  apply Subtype.ext
  change h.val=(1:G)
  apply hEff h.val
  have he : ψ.action h.val=id :=
    actualOriginalStockIdentityJet_global ψ h.val p h.property (hKer h hQ)
  intro q
  exact congrFun he q

variable {I J:Type} [Fintype I] [FiniteDimensional ℝ E]
local notation "T" => (I→Circle)
local notation "Iᴛ" => 𝓘(ℝ,CircleProductModel I)
local instance activeAtlas : ChartedSpace (CircleProductModel I) T := standardCircleProductChartedSpace I

/-- On the same native symplectic slice W, the entire original
stabilizer representation is faithful for an effective original
action on a Hausdorff preconnected manifold. Its true native
kernel, subgroup, symplectic form and mark are not replaced. -/
theorem exists_actualOriginalNativeFaithfulSymplecticSliceRep
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T)
    (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEffective:∀g:G,(∀q:M,ψ.action g q=q)→g=1) :
    let U : Submodule ℝ E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
    let B := actualNativeOrbitBilinear Ω.form p
    ∃(W:Submodule ℝ E)(Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W)),
      U⊔W=Uᵒ[B] ∧ Disjoint U W ∧ (B.restrict W).Nondegenerate ∧
      (∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) ∧
      (∀(h:ψ.stabilizer p)(w z:W),(B.restrict W) (Q h w) (Q h z)=(B.restrict W) w z) ∧
      ContMDiff Iᴛ 𝓘(ℝ,W→L[ℝ]W) ∞ (fun g:T↦(Q (χ.symm g)).toContinuousLinearMap) ∧
      Continuous (fun h:ψ.stabilizer p↦(Q h).toContinuousLinearMap) ∧ Injective Q := by
  obtain ⟨W,Q,hUW,hDisj,hND,hQ,hPres,hSm,hCont,hJet⟩ :=
    exists_actualOriginalNativeSymplecticSliceRep ψ p C χ hMark Ω μ hψ hμ
  have hQin : Injective Q :=
    actualOriginalNativeSliceRep_faithful_of_kernel ψ p W Q (fun h↦(hJet h).mp) hEffective
  exact ⟨W,Q,hUW,hDisj,hND,hQ,hPres,hSm,hCont,hQin⟩

#print axioms exists_actualOriginalNativeFaithfulSymplecticSliceRep
end CannasHarness.Chapter28ActualClosedStabilizerFaithfulSlice
