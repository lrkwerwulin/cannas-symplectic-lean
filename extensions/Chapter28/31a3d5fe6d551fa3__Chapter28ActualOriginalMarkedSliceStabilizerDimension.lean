import CannasHarness.Chapter28ActualOriginalMarkedSliceRank
import CannasHarness.Chapter28ActualMarkedStabilizerFullLineRank
import CannasHarness.Chapter28ActualStockStabilizerNativeKernel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalMarkedSliceStabilizerDimension
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualMarkedStabilizerFullLineRank
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalMarkedSliceRank
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible

variable {I J N E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- The kernel of the original native orbit derivative has exactly the
dimension of the *same* full marked stabilizer. The whole marked full
line space is computed from its original period lift. No effectiveness,
symplectic data or ambient half-dimension assumptions enter this step. -/
theorem actualOriginalNativeOrbitKernel_finrank_eq_mark
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c) :
    let O : Dɢ→ₗ[ℝ]E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap
    finrank ℝ O.ker=Fintype.card I := by
  have hLine := actualMarkedStabilizerFullLine_finrank C (ψ.stabilizer p) χ hMark
  have he := (actualOriginalStockStabilizerKernelEquiv ψ p).finrank_eq
  exact he.symm.trans hLine

variable [DecidableEq I] [FiniteDimensional ℝ E] [T2Space M] [PreconnectedSpace M]

/-- The actual faithful integer weight frame on the original
toric symplectic slice has complex dimension exactly the real
dimension of the actual full stabilizer line space, hence the
number of genuine marked coordinates. The identification of
these coordinates with book active normals is not used. -/
theorem exists_actualOriginalNativeIntegerFrame_sameStabilizerDimension
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) (hToric:finrank ℝ E=2*Fintype.card N) :
    let O : Dɢ→ₗ[ℝ]E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap
    let B := actualNativeOrbitBilinear Ω.form p
    ∃(W:Submodule ℝ E)(Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W))(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle)(A:Matrix K I ℤ),
        O.range⊔W=O.range.orthogonalBilin B ∧ Disjoint O.range W ∧ P.B=B.restrict W ∧ Finite K ∧
        (∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) ∧
        (∀(k:K)(h:ψ.stabilizer p),Q h (b k)=(φ k h:ℂ) • b k) ∧
        (∀(k:K)(h:ψ.stabilizer p),φ k h=∏ i:I,(χ h i)^(A k i)) ∧
        Injective (fun (c:T)(k:K)↦∏ i:I,(c i)^(A k i)) ∧
        finrank ℝ W=2*Fintype.card I ∧
        finrank ℂ W=finrank ℝ (fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p))) ∧
        finrank ℂ W=Fintype.card I ∧ Nat.card K=Fintype.card I := by
  have hk := actualOriginalNativeOrbitKernel_finrank_eq_mark ψ p C χ hMark
  have hLine := actualMarkedStabilizerFullLine_finrank C (ψ.stabilizer p) χ hMark
  obtain ⟨W,Q,P,K,b,φ,A,hUW,hD,hB,hFin,hQ,hφ,hA,hInj,hR,hC,hCard⟩ :=
    exists_actualOriginalNativeIntegerFrame_orbitKernelRank ψ p C χ hMark Ω μ hψ hμ hEff hToric
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  rw [hk] at hR hC hCard
  exact ⟨W,Q,P,K,b,φ,A,hUW,hD,hB,hFin,hQ,hφ,hA,hInj,hR,hC.trans hLine.symm,hC,hCard⟩

#print axioms actualOriginalNativeOrbitKernel_finrank_eq_mark
#print axioms exists_actualOriginalNativeIntegerFrame_sameStabilizerDimension
end CannasHarness.Chapter28ActualOriginalMarkedSliceStabilizerDimension
