import CannasHarness.Chapter28ActualOriginalNativeHermitianSlice
import CannasHarness.Chapter28ActualCommonHermitianCharacterFrame

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualOriginalNativeHermitianCharacterFrame
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualOriginalNativeHermitianSlice
open CannasHarness.Chapter28ActualCommonHermitianCharacterFrame

variable {I J N E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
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

/-- Construct a genuinely full common complex character basis of
the actual full original stabilizer on the same native W. The
tuple separates actual group elements; it is not yet asserted to
be onto or to match the book's primitive active integer normals. -/
theorem exists_actualOriginalNativeHermitianCharacterFrame
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) :
    let U : Submodule ℝ E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
    let B := actualNativeOrbitBilinear Ω.form p
    ∃(W:Submodule ℝ E)(Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W))(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle),
        U⊔W=Uᵒ[B] ∧ Disjoint U W ∧ P.B=B.restrict W ∧ Finite K ∧
        (∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) ∧
        ContMDiff Iᴛ 𝓘(ℝ,W→L[ℝ]W) ∞ (fun c:T↦(Q (χ.symm c)).toContinuousLinearMap) ∧
        (∀(i:K)(h:ψ.stabilizer p),Q h (b i)=(φ i h:ℂ) • b i) ∧
        (∀x y:W,(nativeHermitianPairing P x y).im=Form.eval₂ Ω.form p x.val y.val) ∧
        finrank ℝ W=2*finrank ℂ W ∧ Injective (fun (h:ψ.stabilizer p)(i:K)↦φ i h) := by
  obtain ⟨W,Q,P,Qc,hUW,hDisj,hBactual,hFaithful,hLift,hQ,hS,hC,hPres,hIm,hD⟩ :=
    exists_actualOriginalNativeHermitianSlice ψ p C χ hMark Ω μ hψ hμ hEff
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  let R : ↥(ψ.stabilizer p)→*(W≃ₗ[ℝ]W) :=
    { toFun:=fun h↦(Q h).toLinearEquiv
      map_one':=by rw [map_one Q];rfl
      map_mul':=fun h k↦by rw [map_mul Q];rfl }
  have hRb (h:ψ.stabilizer p) (x y:W) : P.B (R h x) (R h y)=P.B x y := by
    have he := congrArg Complex.im (hPres h x y)
    change P.B (Qc h x) (Qc h y)=P.B x y at he
    rw [hLift,hLift] at he
    exact he
  have hRJ (h:ψ.stabilizer p) (x:W) : R h (P.J x)=P.J (R h x) := by
    have he := (Qc h).map_smul Complex.I x
    rw [nativeJComplex_I_smul,nativeJComplex_I_smul,hLift,hLift] at he
    exact he
  have hRc (x:W) : Continuous (fun h:ψ.stabilizer p↦R h x) :=
    (continuous_eval_const x : Continuous (fun f:W→L[ℝ]W↦f x)).comp hC
  have hRi : Injective R := by
    intro h k he
    apply hFaithful
    apply LinearEquiv.ext
    intro x
    rw [hLift,hLift]
    exact DFunLike.congr_fun he x
  obtain ⟨K,b,φ,hF,hPhase⟩ := exists_actualCommonHermitianCharacterFrame P R hRb hRJ hRc
  refine ⟨W,Q,P,K,b,φ,hUW,hDisj,hBactual,hF,hQ,hS,hPhase,hIm,hD,?_⟩
  exact actualHermitianCharacterFrame_tuple_injective P R hRi hRJ b φ hPhase

#print axioms exists_actualOriginalNativeHermitianCharacterFrame
end CannasHarness.Chapter28ActualOriginalNativeHermitianCharacterFrame
