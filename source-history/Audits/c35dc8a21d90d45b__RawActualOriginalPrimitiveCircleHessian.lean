import CannasHarness.Chapter28ActualSignedPrimitiveWeightHessian

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Module
open scoped Manifold ContDiff
namespace CannasHarness.RawActualOriginalPrimitiveCircleHessian
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualMarkedCircleMomentHessian
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28ActualSignedPrimitiveWeightHessian
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible

variable {I J N E M:Type} [Fintype I] [Fintype N] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

omit [DecidableEq I] in
theorem raw_original_chart_hessian_uses_original_tensor
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hμ:IsMomentMap ψ Ω μ) :
    ∃ e:PartialDiffeomorph Iₘ Iₘ M E ∞,p∈e.source ∧ e p=0 ∧ e.symm 0=p ∧
      ∀ (z:I→ℤ) (u v:E),
        fderiv ℝ (fderiv ℝ (fun y:E↦μ (e.symm y) (actualMarkedAmbientCircleVelocity C z))) 0 u v =
          Form.eval₂ Ω.form p (actualMarkedCircleLinearization ψ p C χ hMark z u) v := by
  obtain ⟨e,hp,h0,hE,_hInv,_hDf,hess⟩ := exists_actualOriginalMarkedCircleMomentHessian ψ p C χ hMark Ω μ hμ
  exact ⟨e,hp,h0,hE,hess⟩

variable [T2Space M] [PreconnectedSpace M]

/-- A positive-rank genuine original fixed mark gives a nonzero
original Hamiltonian moment component with a true negative Hessian
direction, without a supplied weight or extremum. -/
theorem raw_original_primitive_negative_hessian_witness
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N)
    (hPos:0<Fintype.card I) :
    ∃ (z:I→ℤ) (e:PartialDiffeomorph Iₘ Iₘ M E ∞) (u:E),
      p∈e.source ∧ e.symm 0=p ∧ actualMarkedAmbientCircleVelocity C z≠0 ∧
      fderiv ℝ (fderiv ℝ (fun y:E↦μ (e.symm y) (actualMarkedAmbientCircleVelocity C z))) 0 u u<0 := by
  obtain ⟨W,Q,P,K,hK,b,φ,A,L,_hUW,_hD,hB,hRank,hQ,hPhase,_hAmbient⟩ :=
    exists_actualOriginalNativeSliceIntegralCharacterBasis ψ p C χ hMark Ω μ hψ hμ hEff hToric
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hK
  letI : Fintype K := Fintype.ofFinite K
  have hc := (Module.finrank_eq_card_basis b).symm.trans hRank
  haveI : Nonempty K := Fintype.card_pos_iff.mp (hc.symm ▸ hPos)
  let k : K := Classical.choice inferInstance
  obtain ⟨e,hp,_he0,h0,_hInv,hSigned⟩ :=
    actualSignedPrimitiveWeightHessian ψ p C χ hMark Ω μ hμ W Q P L hB hQ b hPhase
  have hNeg := (hSigned k).2.1 (1:ℂ) one_ne_zero
  simp only [one_smul] at hNeg
  let z := L.primitive k
  let v := (b k).val
  have h : fderiv ℝ (fderiv ℝ (fun y:E↦μ (e.symm y) (actualMarkedAmbientCircleVelocity C z))) 0 v v<0 := hNeg
  refine ⟨z,e,v,hp,h0,?_,h⟩
  intro hz
  have he : (fun y:E↦μ (e.symm y) (actualMarkedAmbientCircleVelocity C z))=fun _ : E↦(0:ℝ) := by
    funext y
    rw [hz,map_zero]
  rw [he] at h
  simp at h

#print axioms raw_original_chart_hessian_uses_original_tensor
#print axioms raw_original_primitive_negative_hessian_witness
end CannasHarness.RawActualOriginalPrimitiveCircleHessian
