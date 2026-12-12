import CannasHarness.Chapter28ActualCompactShearFixes
import CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalWeightComplementFixed
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalOrbitInvariantComplement
open CannasHarness.Chapter28ActualOriginalFullStabilizerNativeRep
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualCompactShearFixes
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet

variable {I J N E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iᴛ" => 𝓘(ℝ,CircleProductModel I)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N
local instance markedAtlas : ChartedSpace (CircleProductModel I) T := standardCircleProductChartedSpace I

/-- Apply bounded powers to this very original native derivative
representation and this very invariant complex-weight slice.
The fixed subspace statement does not choose a different W or
assume a fixed direct complement. -/
theorem actualOriginalSameWeightComplement_fixes
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T) (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (hψ:ψ.IsSymplectic Ω)
    (W:Submodule ℝ E) (P:NativeCompatibleHermitianData W) :
    let U := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
    let B := actualNativeOrbitBilinear Ω.form p
    U⊔W=Uᵒ[B] →
    P.B=B.restrict W →
    (∀ (h:ψ.stabilizer p) (w:W),(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val∈W) →
    IsCompl W (Wᵒ[B]) ∧
      (∀ (h:ψ.stabilizer p) (x:E),x∈Wᵒ[B]→(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) x=x) ∧
      ∀ (z:I→ℤ) (x:E),x∈Wᵒ[B]→actualMarkedCircleLinearization ψ p C χ hMark z x=0 := by
  let O : Dɢ→L[ℝ]E := mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1
  let U := O.toLinearMap.range
  let B := actualNativeOrbitBilinear Ω.form p
  dsimp only
  intro hSplit hP hInv
  let R := (actualOriginalFullStabilizerAmbientRep ψ p C χ hMark).comp χ.symm.toMonoidHom
  have hR (c:T) (x:E) : R c x=(mfderiv Iₘ Iₘ (ψ.action (χ.symm c).val) p:E→L[ℝ]E) x :=
    actualOriginalFullStabilizerAmbientRep_apply ψ p C χ hMark (χ.symm c) x
  have hCont (x:E) : Continuous (fun c:T↦R c x) :=
    (ContinuousLinearMap.apply ℝ E x).continuous.comp
      (actualOriginalFullStabilizerAmbientRep_marked_contMDiff ψ p C χ hMark).continuous
  have hU (c:T) (u:E) (hu:u∈U) : R c u=u := by
    obtain ⟨v,hv⟩ := hu
    change O v=u at hv
    rw [←hv,hR]
    exact actualOriginalStockStabilizer_fixesNativeOrbitJet ψ p (χ.symm c) v
  have hW (c:T) (w:E) (hw:w∈W) : R c w∈W := by
    rw [hR]
    exact hInv (χ.symm c) ⟨w,hw⟩
  have hΩ (c:T) (x y:E) : B (R c x) (R c y)=B x y := by
    rw [hR,hR]
    have hf := actualNativeOrbitBilinear_pullback Ω.form (ψ.action (χ.symm c).val)
      (hψ (χ.symm c).val) p x y
    dsimp only at hf
    rwa [show ψ.action (χ.symm c).val p=p from (χ.symm c).property] at hf
  have hND : (B.restrict W).Nondegenerate := by
    rw [←hP]
    have hL (w:W) (hw:∀v:W,P.B w v=0) : w=0 := by
      by_contra hn
      exact (P.compatible_positive w hn).ne' (hw (P.J w))
    exact ⟨hL,fun w hw↦hL w (fun v↦P.alternating.isRefl v w (hw v))⟩
  obtain ⟨hComp,hFix⟩ :=
    actualCompactSymplecticComplement_fixes R hCont B (actualNativeOrbitBilinear_alt Ω.form p)
      U W hSplit hND hU hW hΩ
  have hFix' (h:ψ.stabilizer p) (x:E) (hx:x∈Wᵒ[B]) :
      (mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) x=x := by
    have he := hFix (χ h) x hx
    rwa [hR,χ.symm_apply_apply] at he
  refine ⟨hComp,hFix',?_⟩
  intro z x hx
  let g := actualOriginalStockCircleLine (realIntegerLatticePoint (actualMarkedAmbientCocharacter C z))
  have hE : (fun t:ℝ↦(mfderiv Iₘ Iₘ (ψ.action (g t)) p:E→L[ℝ]E) x)=fun _ :ℝ↦x := by
    funext t
    let h : ψ.stabilizer p := χ.symm (actualOriginalStockCircleLine (realIntegerLatticePoint z) t)
    have hm : h.val=g t := by
      change (χ.symm (actualOriginalStockCircleLine (realIntegerLatticePoint z) t)).val=g t
      rw [hMark,actualMarkedAmbient_cocharacter_line]
    have he := hFix' h x hx
    rwa [hm] at he
  have hD := actualMarkedCircleLinearization_hasDerivAt ψ p C χ hMark z x
  change HasDerivAt (fun t:ℝ↦(mfderiv Iₘ Iₘ (ψ.action (g t)) p:E→L[ℝ]E) x) _ 0 at hD
  rw [hE] at hD
  exact hD.deriv.symm.trans (hasDerivAt_const (0:ℝ) x).deriv

#print axioms actualOriginalSameWeightComplement_fixes
end CannasHarness.Chapter28ActualOriginalWeightComplementFixed
