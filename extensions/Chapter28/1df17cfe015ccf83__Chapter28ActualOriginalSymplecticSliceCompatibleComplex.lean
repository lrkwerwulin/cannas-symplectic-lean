import CannasHarness.Chapter28ActualOriginalSymplecticSliceHaarSkew
import CannasHarness.Chapter28ActualPositiveMetricEigenbasis
import CannasHarness.Chapter28ActualRealDiagonalInverseRoot
import CannasHarness.Chapter28ActualSymplecticPositivePolarComplex

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalSymplecticSliceCompatibleComplex
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullStabilizerNativeRep
open CannasHarness.Chapter28ActualOriginalSymplecticSliceHaarSkew
open CannasHarness.Chapter28ActualSymplecticMetricSkew
open CannasHarness.Chapter28ActualPositiveMetricEigenbasis
open CannasHarness.Chapter28ActualRealDiagonalInverseRoot
open CannasHarness.Chapter28ActualSymplecticPositivePolarComplex

variable {I J N E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iᴛ" => 𝓘(ℝ,CircleProductModel I)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N
local instance activeAtlas : ChartedSpace (CircleProductModel I) T := standardCircleProductChartedSpace I

/-- Operator-norm regularity of the same pointwise native restricted
derivative on its given invariant subspace. Any linear projection
onto that subspace agrees on the actual derivative range. -/
theorem actualOriginalSlice_nativeRegularity
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (W:Submodule ℝ E) (Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W))
    (hQ:∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) :
    ContMDiff Iᴛ 𝓘(ℝ,W→L[ℝ]W) ∞ (fun c:T↦(Q (χ.symm c)).toContinuousLinearMap) ∧
      Continuous (fun h:ψ.stabilizer p↦(Q h).toContinuousLinearMap) := by
  obtain ⟨V,hV⟩ := W.exists_isCompl
  let P : E→L[ℝ]W := (W.projectionOnto V hV).toContinuousLinearMap
  let R := actualOriginalFullStabilizerAmbientRep ψ p C χ hMark
  have hR := actualOriginalFullStabilizerAmbientRep_marked_contMDiff ψ p C χ hMark
  have hComp : ContMDiff Iᴛ 𝓘(ℝ,W→L[ℝ]W) ∞
      (fun c:T↦P.comp ((R (χ.symm c)).toContinuousLinearMap.comp W.subtypeL)) :=
    contMDiff_const.clm_comp (hR.clm_comp contMDiff_const)
  have hSmooth : ContMDiff Iᴛ 𝓘(ℝ,W→L[ℝ]W) ∞ (fun c:T↦(Q (χ.symm c)).toContinuousLinearMap) := by
    apply hComp.congr
    intro c
    apply ContinuousLinearMap.ext
    intro w
    let h := χ.symm c
    change Q h w=P (R h w.val)
    have he : R h w.val=(Q h w).val :=
      (actualOriginalFullStabilizerAmbientRep_apply ψ p C χ hMark h w.val).trans (hQ h w).symm
    rw [he]
    exact (W.projectionOnto_apply_of_mem_left hV (Q h w).property).symm
  refine ⟨hSmooth,?_⟩
  let e := actualOriginalFullStabilizerMarkHomeomorph ψ p C χ hMark
  apply (hSmooth.continuous.comp e.symm.continuous).congr
  intro h
  change (Q (χ.symm (χ h))).toContinuousLinearMap=(Q h).toContinuousLinearMap
  rw [χ.symm_apply_apply]

variable [T2Space M] [PreconnectedSpace M]

/-- Construct a compatible complex structure on the very same
actual native faithful real symplectic slice. A true finite
eigenbasis of the strictly positive metric operator yields the
inverse square root; the latter commutes even on repeated
eigenvalues, hence so does its signed polar complex structure.
No chosen complex structure, eigendata or normal form is an input. -/
theorem exists_actualOriginalNativeCompatibleComplexSlice
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) :
    let U : Submodule ℝ E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
    let B := actualNativeOrbitBilinear Ω.form p
    ∃(W:Submodule ℝ E)(Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W))(Jc:W→ₗ[ℝ]W),
      U⊔W=Uᵒ[B] ∧ Disjoint U W ∧ Injective Q ∧
      (∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) ∧
      (∀(h:ψ.stabilizer p)(x y:W),(B.restrict W) (Q h x) (Q h y)=(B.restrict W) x y) ∧
      ContMDiff Iᴛ 𝓘(ℝ,W→L[ℝ]W) ∞ (fun c:T↦(Q (χ.symm c)).toContinuousLinearMap) ∧
      Continuous (fun h:ψ.stabilizer p↦(Q h).toContinuousLinearMap) ∧
      (∀(h:ψ.stabilizer p)(x:W),Jc (Q h x)=Q h (Jc x)) ∧
      (∀x:W,Jc (Jc x)= -x) ∧
      (∀x y:W,(B.restrict W) (Jc x) (Jc y)=(B.restrict W) x y) ∧
      (∀x y:W,(B.restrict W) x (Jc y)=(B.restrict W) y (Jc x)) ∧
      ∀x:W,x≠0→0<(B.restrict W) x (Jc x) := by
  let B := actualNativeOrbitBilinear Ω.form p
  obtain ⟨W,Q,g,A,hUW,hDisj,hQi,hQ,hG,hGp,hGI,hA,hAi,hAS,hAQ,hLS,hLP,hLQ⟩ :=
    exists_actualOriginalNativeSliceHaarSkew ψ p C χ hMark Ω μ hψ hμ hEff
  let L := actualSkewPositiveSquare A
  obtain ⟨ι,b,_hFin,r,hr,hb⟩ := exists_actualPositiveMetric_eigenbasis g L hG hGp hLS hLP
  obtain ⟨K,hKS,hKP,hInv,hComm⟩ := exists_actualRealPositiveInverseRoot_of_basis g b r L hb hLS hGp hr
  have hKA : ∀x:W,K (A x)=A (K x) :=
    hComm A (actualSkewPositiveSquare_commutes A A (fun _↦rfl))
  have hKL : ∀x:W,K (L x)=L (K x) := hComm L (fun _↦rfl)
  let Jc := actualSymplecticPolarJ A K
  obtain ⟨hJ,_hJO,hJB,hJBS,hJBP⟩ :=
    actualSymplecticPolarJ_properties g (B.restrict W) A K hG hA hAi hAS hKS hKP hInv hKA hKL
  obtain ⟨hQS,hQC⟩ := actualOriginalSlice_nativeRegularity ψ p C χ hMark W Q hQ
  have hQB (h:ψ.stabilizer p) (x y:W) :
      (B.restrict W) (Q h x) (Q h y)=(B.restrict W) x y := by
    rw [←hA,←hA,hAQ,hGI]
  have hJQ (h:ψ.stabilizer p) (x:W) : Jc (Q h x)=Q h (Jc x) :=
    actualSymplecticPolarJ_commutes A K (Q h).toLinearMap (hAQ h) (hComm _ (hLQ h)) x
  exact ⟨W,Q,Jc,hUW,hDisj,hQi,hQ,hQB,hQS,hQC,hJQ,hJ,hJB,hJBS,hJBP⟩

#print axioms actualOriginalSlice_nativeRegularity
#print axioms exists_actualOriginalNativeCompatibleComplexSlice
end CannasHarness.Chapter28ActualOriginalSymplecticSliceCompatibleComplex
