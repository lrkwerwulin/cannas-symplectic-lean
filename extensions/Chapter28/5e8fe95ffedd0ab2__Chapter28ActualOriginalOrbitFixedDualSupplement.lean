import CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
import CannasHarness.Chapter28ActualOrbitDualSectionAlgebra
import CannasHarness.Chapter28ActualStockHaarDualSection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalOrbitFixedDualSupplement
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualOriginalOrbitInvariantComplement
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOrbitDualSectionAlgebra
open CannasHarness.Chapter28ActualStockHaarDualSection

variable {I J N E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N
local instance activeAtlas : ChartedSpace (CircleProductModel I) T := standardCircleProductChartedSpace I

/-- Complete the original linear splitting by an actual fixed
Haar-averaged section of the native pairing with U. The image Y
lies in W^Ω, is fixed pointwise by the actual full marked
stabilizer, and makes the native sum U ⊕ (Y ⊕ W) exact.
This statement does not assert that Y is isotropic, select
complex character coordinates, or supply an orbit comparison. -/
theorem exists_actualOriginalNativeOrbitSlice_withFixedDualSupplement
    (ψ:SmoothAction Dɢ G E M) (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T)
    (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c) :
    let U := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
    let B := actualNativeOrbitBilinear Ω.form p
    ∃(V W:Submodule ℝ E)(S:(U→L[ℝ]ℝ)→ₗ[ℝ](Wᵒ[B])),
      let Y := ((Wᵒ[B]).subtype.comp S).range
      IsCompl U V ∧ W=V⊓Uᵒ[B] ∧ U⊔W=Uᵒ[B] ∧ Disjoint U W ∧
      (B.restrict W).IsAlt ∧ (B.restrict W).Nondegenerate ∧
      (∀(h:ψ.stabilizer p)(w:W),(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val∈W) ∧
      (∀f:U→L[ℝ]ℝ,actualOrbitDualRead B U (Wᵒ[B]) (S f)=f) ∧
      Y≤Wᵒ[B] ∧ Disjoint Y W ∧ IsCompl U (Y⊔W) ∧
      ∀(h:ψ.stabilizer p)(y:Y),(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) y.val=y.val := by
  let B := actualNativeOrbitBilinear Ω.form p
  let O : Dɢ→L[ℝ]E := mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1
  let U := O.toLinearMap.range
  obtain ⟨V,W,hV,hForm,hSum,hDisj,hAltW,hNDW,hW,hWInv⟩ :=
    exists_actualOriginalNativeOrbitSymplecticSlice ψ Ω μ hψ hμ p C χ hMark
  let Z := Wᵒ[B]
  let A : Z→L[ℝ](U→L[ℝ]ℝ) := actualOrbitDualRead B U Z
  have hWU : W≤Uᵒ[B] := by rw [←hSum]; exact le_sup_right
  have hU : U≤Uᵒ[B] := actualOriginalNativeOrbit_isotropic ψ Ω μ hμ p
  have hN : B.Nondegenerate := actualNativeOrbitBilinear_nondegenerate Ω p
  have hr : B.IsRefl := (actualNativeOrbitBilinear_alt Ω.form p).isRefl
  let ψ₀ := actualOriginalMarkedActiveDiskAction ψ C
  let hp := actualOriginalMarkedActiveDiskAction_fixes ψ p C χ hMark
  let ρ := actualStockOriginalTangentHom ψ₀ p hp
  have hρ : Continuous (fun g:T↦ρ g) := (actualStockOriginalTangentHom_contMDiff ψ₀ p hp).continuous
  have hPair (g:T) (x y:E) : B (ρ g x) (ρ g y)=B x y := by
    have h := actualNativeOrbitBilinear_pullback Ω.form (ψ.action (actualMarkedActiveDiskMonomial C g))
      (hψ (actualMarkedActiveDiskMonomial C g)) p x y
    dsimp only at h
    rwa [show ψ.action (actualMarkedActiveDiskMonomial C g) p=p from hp g] at h
  have hFix (g:T) (x:E) (hx:x∈U) : ρ g x=x := by
    obtain ⟨v,hv⟩ := hx
    change O v=x at hv
    rw [←hv]
    change (mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial C g)) p:E→L[ℝ]E) (O v)=O v
    rw [←hMark]
    exact actualOriginalStockStabilizer_fixesNativeOrbitJet ψ p (χ.symm g) v
  have hW₀ (g:T) (w:E) (hw:w∈W) : ρ g w∈W := by
    change (mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial C g)) p:E→L[ℝ]E) w∈W
    rw [←hMark]
    exact hWInv (χ.symm g) ⟨w,hw⟩
  have hRight (g:T) (x:E) : ρ g (ρ g⁻¹ x)=x := by
    change (ρ g*ρ g⁻¹) x=x
    rw [←map_mul,mul_inv_cancel,map_one]
    rfl
  have hZ (g:T) (z:Z) : ρ g z.val∈Z :=
    actualOrbitOrtho_invariant_of_inverse B W (ρ g) (ρ g⁻¹) (hPair g) (hRight g) (hW₀ g⁻¹) z.property
  have hAInv (g:T) (z:Z) : A ⟨ρ g z.val,hZ g z⟩=A z := by
    apply ContinuousLinearMap.ext
    intro u
    change B (ρ g z.val) u.val=B z.val u.val
    calc
      B (ρ g z.val) u.val=B (ρ g z.val) (ρ g u.val) :=
        congrArg (B (ρ g z.val)) (hFix g u.val u.property).symm
      _=B z.val u.val := hPair g z.val u.val
  have hSurjA : Surjective A := actualOrbitDualRead_surjective B hN hr U W hWU hW
  obtain ⟨s,_hs,hS,hSFix⟩ := exists_actualStockAveragedDualRightInverse
    (K:=I) (E:=E) (F:=U→L[ℝ]ℝ) Z ρ hρ hZ A hSurjA hAInv
  let S := actualStockAveragedDualSection Z ρ hρ hZ s
  let Y := (Z.subtype.comp S).range
  obtain ⟨hYZ,hDisjYW,hCompl⟩ := actualOrbitDualSection_split B U W hWU hr hW
    (actualOrbitDualRead_kernel B hN hr U W hU hSum) S hS
  refine ⟨V,W,S,hV,hForm,hSum,hDisj,hAltW,hNDW,hWInv,hS,hYZ,hDisjYW,hCompl,?_⟩
  intro h y
  have hy : y.val∈Y := y.property
  obtain ⟨f,hf⟩ := hy
  change (S f).val=y.val at hf
  have hh := hSFix (χ h) f
  change (mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial C (χ h))) p:E→L[ℝ]E) (S f).val=
    (S f).val at hh
  rwa [←hMark,χ.symm_apply_apply,hf] at hh

#print axioms exists_actualOriginalNativeOrbitSlice_withFixedDualSupplement
end CannasHarness.Chapter28ActualOriginalOrbitFixedDualSupplement
