import CannasHarness.Chapter28ActualOriginalNativeHermitianSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.RawActualOriginalNativeHermitianSlice
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualOriginalNativeHermitianSlice

variable {I J N E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- On the literal original stabilizer, applying i via the actual
constructed complex scalar structure commutes with every group
operator. Its Hermitian imaginary part is the literal original Ω. -/
theorem raw_original_Hermitian_scalar_lift_and_imaginary_form
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) :
    ∃(W:Submodule ℝ E)(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(Qc:↥(ψ.stabilizer p)→*(W≃ₗ[ℂ]W)),
        Injective Qc ∧
        (∀(h:ψ.stabilizer p)(v:W),Qc h (Complex.I • v)=Complex.I • Qc h v ∧ Complex.I • v=P.J v) ∧
        ∀u v:W,(nativeHermitianPairing P u v).im=Form.eval₂ Ω.form p u.val v.val := by
  obtain ⟨W,_Q,P,Qc,_hUW,_hD,_hB,hI,_hL,_hQ,_hS,_hC,_hP,hIm,_hDim⟩ :=
    exists_actualOriginalNativeHermitianSlice ψ p C χ hMark Ω μ hψ hμ hEff
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  exact ⟨W,P,Qc,hI,fun h v↦⟨(Qc h).map_smul Complex.I v,nativeJComplex_I_smul P.J P.square_neg v⟩,hIm⟩

#print axioms raw_original_Hermitian_scalar_lift_and_imaginary_form
end CannasHarness.RawActualOriginalNativeHermitianSlice
