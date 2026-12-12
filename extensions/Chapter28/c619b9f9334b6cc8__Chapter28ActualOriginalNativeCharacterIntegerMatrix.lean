import CannasHarness.Chapter28ActualNativeCharacterSmoothReadout
import CannasHarness.Chapter28ActualOriginalNativeHermitianCharacterFrame
import CannasHarness.Chapter28ActualStockCharacterIntegerMatrix

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalNativeCharacterIntegerMatrix
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualNativeCharacterSmoothReadout
open CannasHarness.Chapter28ActualOriginalNativeHermitianCharacterFrame
open CannasHarness.Chapter28ActualStockCharacterIntegerMatrix

variable {I J N E M:Type} [Fintype I] [DecidableEq I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iᴛ" => 𝓘(ℝ,CircleProductModel I)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iᴄ" => 𝓘(ℝ,ℂ)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N
local instance activeAtlas : ChartedSpace (CircleProductModel I) T := standardCircleProductChartedSpace I

/-- The actual full stabilizer characters of the literal original
slice carry an integer matrix in the given stock mark. Their true
single parameter derivatives have the calibrated 2π times integer
frequency and their global values are the corresponding monomials.
There is no integer-character matrix or purported book phase
matching among the raw inputs. -/
theorem exists_actualOriginalNativeCharacterIntegerMatrix
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ)
    (hEff:∀g:G,(∀q:M,ψ.action g q=q)→g=1) :
    let U : Submodule ℝ E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
    let B := actualNativeOrbitBilinear Ω.form p
    ∃(W:Submodule ℝ E)(Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W))(P:NativeCompatibleHermitianData W),
      letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
      ∃(K:Type)(b:Basis K ℂ W)(φ:K→↥(ψ.stabilizer p)→ₜ*Circle)(A:Matrix K I ℤ),
        U⊔W=Uᵒ[B] ∧ Disjoint U W ∧ P.B=B.restrict W ∧ Finite K ∧
        (∀(h:ψ.stabilizer p)(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) ∧
        (∀(k:K)(h:ψ.stabilizer p),Q h (b k)=(φ k h:ℂ) • b k) ∧
        (∀k:K,ContMDiff Iᴛ Iᴄ ∞ (fun c:T↦(φ k (χ.symm c):ℂ))) ∧
        (∀(k:K)(i:I),actualStockCharacterSingleDerivative ((φ k).toMonoidHom.comp χ.symm.toMonoidHom) i=
          (((2*Real.pi*(A k i:ℝ):ℝ):ℂ)*Complex.I)) ∧
        (∀(k:K)(h:ψ.stabilizer p),φ k h=∏ i:I,(χ h i)^(A k i)) ∧
        (∀x y:W,(nativeHermitianPairing P x y).im=Form.eval₂ Ω.form p x.val y.val) ∧
        finrank ℝ W=2*finrank ℂ W ∧
        Injective (fun (c:T)(k:K)↦ ∏ i:I,(c i)^(A k i)) := by
  obtain ⟨W,Q,P,K,b,φ,hUW,hD,hB,hFin,hQ,hS,hPhase,hIm,hDim,hInj⟩ :=
    exists_actualOriginalNativeHermitianCharacterFrame ψ p C χ hMark Ω μ hψ hμ hEff
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  let R : ↥(ψ.stabilizer p)→W→W := fun h w↦Q h w
  have hφs (k:K) : ContMDiff Iᴛ Iᴄ ∞ (fun c:T↦(φ k (χ.symm c):ℂ)) :=
    actualNativeCircleCharacter_marked_contMDiff P R χ.symm (b k) (b.ne_zero k) (φ k)
      (hS.clm_apply contMDiff_const) (hPhase k)
  let q (k:K) : T→*Circle := (φ k).toMonoidHom.comp χ.symm.toMonoidHom
  obtain ⟨A,hder,hA⟩ := actualStockCharacters_have_native_integer_matrix q hφs
  have horig (k:K) (h:ψ.stabilizer p) : φ k h=∏ i:I,(χ h i)^(A k i) := by
    have he := hA k (χ h)
    change φ k (χ.symm (χ h))=∏ i:I,(χ h i)^(A k i) at he
    rwa [χ.symm_apply_apply] at he
  refine ⟨W,Q,P,K,b,φ,A,hUW,hD,hB,hFin,hQ,hPhase,hφs,hder,horig,hIm,hDim,?_⟩
  intro c d hcd
  apply χ.symm.injective
  apply hInj
  funext k
  have hc := hA k c
  have hd := hA k d
  exact hc.trans ((congrFun hcd k).trans hd.symm)

#print axioms exists_actualOriginalNativeCharacterIntegerMatrix
end CannasHarness.Chapter28ActualOriginalNativeCharacterIntegerMatrix
