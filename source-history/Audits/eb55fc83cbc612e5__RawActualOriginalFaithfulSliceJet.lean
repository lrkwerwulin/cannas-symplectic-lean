import CannasHarness.Chapter28ActualClosedStabilizerFaithfulSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalFaithfulSliceJet
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualClosedStabilizerFaithfulSlice

variable {I J N E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- RAW on literal original data: two original stabilizer elements
whose original derivatives agree on the constructed actual slice
are the same group element. No ambient derivative-germ or spectral
hypothesis is supplied. -/
theorem raw_equal_native_slice_jets_determine_old_stabilizer_element
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) :
    ∃W:Submodule ℝ E,∀h k:ψ.stabilizer p,
      (∀w∈W,(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w=
        (mfderiv Iₘ Iₘ (ψ.action k.val) p:E→L[ℝ]E) w) → h=k := by
  obtain ⟨W,Q,_hS,_hUW,_hND,hQ,_hP,_hSm,_hC,hI⟩ :=
    exists_actualOriginalNativeFaithfulSymplecticSliceRep ψ p C χ hMark Ω μ hψ hμ hEff
  refine ⟨W,?_⟩
  intro h k he
  apply hI
  apply ContinuousLinearEquiv.ext
  funext w
  apply Subtype.ext
  rw [hQ h w,hQ k w]
  exact he w.val w.property

#print axioms raw_equal_native_slice_jets_determine_old_stabilizer_element
end CannasHarness.RawActualOriginalFaithfulSliceJet
