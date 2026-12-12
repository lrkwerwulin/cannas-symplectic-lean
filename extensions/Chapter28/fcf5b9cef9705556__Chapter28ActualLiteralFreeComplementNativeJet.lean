import CannasHarness.Chapter28ActualOriginalStockTubeFromDisk
import CannasHarness.Chapter28ActualStockOrbitFreeNativeJet
import CannasHarness.Chapter28ActualOriginalMarkedSliceStabilizerDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualLiteralFreeComplementNativeJet
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualOriginalStockTubeFromDisk
open CannasHarness.Chapter28ActualStockOrbitFreeNativeJet
open CannasHarness.Chapter28ActualOriginalMarkedSliceStabilizerDimension
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice

variable {N I J E M:Type} [Fintype N] [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "G" => (N→Circle)
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "Dɢ" => CircleProductModel N
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance freeLie : LieGroup Iᴸ ∞ L := standardCircleProductLieGroup J

omit [FiniteDimensional ℝ E] in
/-- The literal complementary free period columns parametrize the
entire original orbit tangent, and their native jet is injective.
This uses the genuine full marked subgroup and actual fixed kernel,
not an assumed choice of transverse coordinates. -/
theorem actualLiteralFreeComplement_native_injective_range
    (ψ:SmoothAction Dɢ G E M) (p:M) (B:Basis (I⊕J) ℤ (N→ℤ))
    (R:Basis (I⊕J) ℝ (N→ℝ))
    (χ:ψ.stabilizer p≃*(I→Circle))
    (hMark:∀a:I→Circle,(χ.symm a).val=actualMarkedActiveDiskMonomial B a) :
    let O : Dɢ→L[ℝ]E := mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1
    let A : D→L[ℝ]E := mfderiv Iᴸ Iₘ (fun l:L↦ψ.action (actualBookStockFreeMonomial B l) p) 1
    Injective A ∧ A.toLinearMap.range=O.toLinearMap.range := by
  let β := actualBookStockFreeMonomial B
  let O : Dɢ→L[ℝ]E := mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1
  let A : D→L[ℝ]E := mfderiv Iᴸ Iₘ (fun l:L↦ψ.action (β l) p) 1
  let ψ₁ := restrictedAction ψ β (actualBookStockFreeMonomial_smooth B)
  have hI : Injective A :=
    actualFreeStockOrbitJet_injective ψ₁ p (actualOriginalStockMarkedDisk_freeOrbit_injective ψ p B χ hMark)
  let f : G→M := fun g↦ψ.action g p
  have hf : ContMDiff Iɢ Iₘ ∞ f := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hA : A=O.comp (mfderiv Iᴸ Iɢ β 1) := by
    have h := mfderiv_comp (1:L) ((hf (β 1)).mdifferentiableAt (by simp))
      ((actualBookStockFreeMonomial_smooth B 1).mdifferentiableAt (by simp))
    have he : β 1=(1:G) := map_one β
    rw [he] at h
    exact h
  have hLe : A.toLinearMap.range≤O.toLinearMap.range := by
    rintro _ ⟨v,rfl⟩
    exact ⟨(mfderiv Iᴸ Iɢ β 1:D→L[ℝ]Dɢ) v,by change O _=A v; rw [hA]; rfl⟩
  have hk : finrank ℝ O.toLinearMap.ker=Fintype.card I :=
    actualOriginalNativeOrbitKernel_finrank_eq_mark ψ p B χ hMark
  have hn : finrank ℝ Dɢ=Fintype.card N := by simp [CircleProductModel,Module.finrank_pi_fintype]
  have hd : finrank ℝ D=Fintype.card J := by simp [CircleProductModel,Module.finrank_pi_fintype]
  have hc : Fintype.card I+Fintype.card J=Fintype.card N := by
    have h := Module.finrank_eq_card_basis R
    rw [Module.finrank_pi ℝ,Fintype.card_sum] at h
    exact h.symm
  have hr := LinearMap.finrank_range_add_finrank_ker O.toLinearMap
  rw [hk,hn] at hr
  have hDim : finrank ℝ A.toLinearMap.range=finrank ℝ O.toLinearMap.range := by
    rw [LinearMap.finrank_range_of_inj hI,hd]
    omega
  exact ⟨hI,Submodule.eq_of_le_of_finrank_le hLe hDim.ge⟩

#print axioms actualLiteralFreeComplement_native_injective_range
end CannasHarness.Chapter28ActualLiteralFreeComplementNativeJet
