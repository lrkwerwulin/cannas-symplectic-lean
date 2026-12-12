import CannasHarness.Chapter28ActualOriginalFullStabilizerNativeRep

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalSliceRepresentation
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullStabilizerNativeRep

variable {I J N E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- The RAW original criterion is stated with the literal native
derivative on the ambient space and on the actual subspace, not
with any auxiliary unitary model or an assumed linear isotropy. -/
theorem raw_same_slice_kernel_is_actual_original_native_jet
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ) :
    ∃W:Submodule ℝ E,∀h:ψ.stabilizer p,
      (∀w∈W,(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w=w) ↔
      (mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := by
  obtain ⟨W,Q,_hSum,_hDisj,_hND,hQ,_hPres,_hSm,_hCont,hKer⟩ :=
    exists_actualOriginalNativeSymplecticSliceRep ψ p C χ hMark Ω μ hψ hμ
  refine ⟨W,fun h↦⟨?_,?_⟩⟩
  · intro hh
    apply (hKer h).mp
    apply ContinuousLinearEquiv.ext
    funext w
    apply Subtype.ext
    exact (hQ h w).trans (hh w.val w.property)
  · intro he x _
    rw [he]
    rfl

#print axioms raw_same_slice_kernel_is_actual_original_native_jet
end CannasHarness.RawActualOriginalSliceRepresentation
