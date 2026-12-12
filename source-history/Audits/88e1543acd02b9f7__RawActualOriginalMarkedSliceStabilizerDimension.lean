import CannasHarness.Chapter28ActualOriginalMarkedSliceStabilizerDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalMarkedSliceStabilizerDimension
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualOriginalMarkedSliceStabilizerDimension

variable {I J N E M:Type} [Fintype I] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- RAW original toric geometry at a point whose true full mark has
zero coordinates: its actual complex weight frame is empty and its
very same real symplectic slice is bottom. -/
theorem raw_original_zero_mark_forces_empty_character_slice
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N)
    (hZero:Fintype.card I=0) :
    ∃(W:Submodule ℝ E)(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(_b:Basis K ℂ W), W=⊥ ∧ IsEmpty K := by
  obtain ⟨W,_Q,P,K,b,_φ,_A,_hUW,_hD,_hB,hF,_hQ,_hφ,_hA,_hInj,hR,_hL,_hC,hK⟩ :=
    exists_actualOriginalNativeIntegerFrame_sameStabilizerDimension ψ p C χ hMark Ω μ hψ hμ hEff hToric
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hF
  letI : Fintype K := Fintype.ofFinite K
  have hW : W=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have he : Fintype.card K=0 := by rw [←Nat.card_eq_fintype_card,hK,hZero]
  exact ⟨W,P,K,b,hW,Fintype.card_eq_zero_iff.mp he⟩

#print axioms raw_original_zero_mark_forces_empty_character_slice
end CannasHarness.RawActualOriginalMarkedSliceStabilizerDimension
