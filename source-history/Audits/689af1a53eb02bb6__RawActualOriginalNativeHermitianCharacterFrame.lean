import CannasHarness.Chapter28ActualOriginalNativeHermitianCharacterFrame

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalNativeHermitianCharacterFrame
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualOriginalNativeHermitianCharacterFrame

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

/-- RAW original geometric input: every returned actual continuous
character exactly evaluates the original native derivative on
its actual real two-vector frame; the complete tuple detects
original full stabilizer elements. No spectrum or mark-match
claim is supplied as hypothesis. -/
theorem raw_original_native_jet_in_true_character_coordinates
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) :
    ∃(W:Submodule ℝ E)(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle),
        Finite K ∧ Injective (fun (h:ψ.stabilizer p)(i:K)↦φ i h) ∧
        ∀(h:ψ.stabilizer p)(i:K),
          (mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) (b i).val=
            (φ i h:ℂ).re • (b i).val+(φ i h:ℂ).im • (P.J (b i)).val := by
  obtain ⟨W,Q,P,K,b,φ,_hUW,_hD,_hB,hF,hQ,_hS,hφ,_hI,_hDim,hInj⟩ :=
    exists_actualOriginalNativeHermitianCharacterFrame ψ p C χ hMark Ω μ hψ hμ hEff
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  refine ⟨W,P,K,b,φ,hF,hInj,?_⟩
  intro h i
  have he := hφ i h
  rw [nativeJComplex_smul_formula] at he
  exact (hQ h (b i)).symm.trans (congrArg Subtype.val he)

#print axioms raw_original_native_jet_in_true_character_coordinates
end CannasHarness.RawActualOriginalNativeHermitianCharacterFrame
