import CannasHarness.Chapter28ActualOriginalOrbitFixedDualSupplement
import CannasHarness.Chapter28ActualOrbitIsotropicDualSection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalOrbitIsotropicSplit
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualOriginalOrbitInvariantComplement
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOrbitDualSectionAlgebra
open CannasHarness.Chapter28ActualOriginalOrbitFixedDualSupplement
open CannasHarness.Chapter28ActualOrbitIsotropicDualSection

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

/-- The literal native split into orbit tangent, an isotropic
pointwise fixed dual section from Haar and half skew, and the
unchanged invariant symplectic slice. The ambient identity
retains the sign imposed by the original moment pairing. No
complex weight or nonlinear chart data are assumed or asserted. -/
theorem exists_actualOriginalNativeOrbitIsotropicSplit
    (ψ:SmoothAction Dɢ G E M) (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T)
    (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c) :
    let U : Submodule ℝ E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
    let B := actualNativeOrbitBilinear Ω.form p
    ∃(V W:Submodule ℝ E)(S:(U→L[ℝ]ℝ)→ₗ[ℝ](Wᵒ[B])),
      let Y := ((Wᵒ[B]).subtype.comp S).range
      IsCompl U V ∧ W=V⊓Uᵒ[B] ∧ U⊔W=Uᵒ[B] ∧
      (B.restrict W).IsAlt ∧ (B.restrict W).Nondegenerate ∧
      (∀(h:ψ.stabilizer p)(w:W),(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val∈W) ∧
      (∀f:U→L[ℝ]ℝ,actualOrbitDualRead B U (Wᵒ[B]) (S f)=f) ∧
      Y≤Wᵒ[B] ∧ Y≤Yᵒ[B] ∧ IsCompl U (Y⊔W) ∧
      U⊔Y=Wᵒ[B] ∧ IsCompl (U⊔Y) W ∧
      (∀(h:ψ.stabilizer p)(x : (U⊔Y : Submodule ℝ E)),(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) x.val=x.val) ∧
      ∀(u v:U)(f g:U→L[ℝ]ℝ)(w z:W),
        B (u.val+(S f).val+w.val) (v.val+(S g).val+z.val)=f v-g u+(B.restrict W) w z := by
  let B := actualNativeOrbitBilinear Ω.form p
  let O : Dɢ→L[ℝ]E := mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1
  let U : Submodule ℝ E := O.toLinearMap.range
  obtain ⟨V,W,S,hV,hInt,hSum,_hDisj,hAltW,hNDW,hWAct,hS,_hYZ,_hDisjYW,_hOld,hFix⟩ :=
    exists_actualOriginalNativeOrbitSlice_withFixedDualSupplement ψ Ω μ hψ hμ p C χ hMark
  let Z := Wᵒ[B]
  have hWU : W≤Uᵒ[B] := by rw [←hSum]; exact le_sup_right
  have hU : U≤Uᵒ[B] := actualOriginalNativeOrbit_isotropic ψ Ω μ hμ p
  have hAlt : B.IsAlt := actualNativeOrbitBilinear_alt Ω.form p
  have hUZ : U≤Z := fun _ hu w hw↦hAlt.isRefl _ _ (hWU hw _ hu)
  have hND : B.Nondegenerate := actualNativeOrbitBilinear_nondegenerate Ω p
  have hWOr : IsCompl W Z := actualSymplecticSummand_isCompl_ortho B hAlt.isRefl W hNDW
  let S' := actualOrbitIsotropicCorrection B U Z hUZ S
  let Y := (Z.subtype.comp S').range
  obtain ⟨hS',hIsoS'⟩ := actualOrbitIsotropicCorrection_spec B hAlt U Z hU hUZ S hS
  have hKer := actualOrbitDualRead_kernel B hND hAlt.isRefl U W hU hSum
  obtain ⟨hY,_hYW,hUY_W⟩ := actualOrbitDualSection_split B U W hWU hAlt.isRefl hWOr hKer S' hS'
  have hIY : Y≤Yᵒ[B] := by
    intro x hx y hy
    obtain ⟨f,rfl⟩ := hx
    obtain ⟨g,rfl⟩ := hy
    exact hIsoS' g f
  have hUY : U⊔Y=Z := actualOrbitSection_sup_eq_originalOrthogonal B U W hUZ hKer S' hS'
  have hUYOr : IsCompl (U⊔Y) W := by rw [hUY]; exact hWOr.symm
  have hUF (h:ψ.stabilizer p) (u:U) :
      (mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) u.val=u.val := by
    obtain ⟨v,hv⟩ := u.property
    change O v=u.val at hv
    rw [←hv]
    exact actualOriginalStockStabilizer_fixesNativeOrbitJet ψ p h v
  have hSF (h:ψ.stabilizer p) (f:U→L[ℝ]ℝ) :
      (mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) (S f).val=(S f).val :=
    hFix h ⟨(S f).val,⟨f,rfl⟩⟩
  have hS'F (h:ψ.stabilizer p) (f:U→L[ℝ]ℝ) :
      (mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) (S' f).val=(S' f).val :=
    actualOrbitIsotropicCorrection_fixed B U Z hUZ S
      (mfderiv Iₘ Iₘ (ψ.action h.val) p).toLinearMap (hUF h) (hSF h) f
  refine ⟨V,W,S',hV,hInt,hSum,hAltW,hNDW,hWAct,hS',hY,hIY,hUY_W,hUY,hUYOr,?_,?_⟩
  · intro h x
    have hx : x.val∈U⊔Y := x.property
    obtain ⟨u,hu,y,hy,hEq⟩ := Submodule.mem_sup.mp hx
    obtain ⟨f,hf⟩ := hy
    change (S' f).val=y at hf
    have h : (mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) (u+(S' f).val)=u+(S' f).val := by
      rw [map_add,hUF h ⟨u,hu⟩,hS'F h f]
    rwa [hf,hEq] at h
  · exact actualOrbitIsotropicSplit_tensor B hAlt U W hU hWU S' hS' hIsoS'

#print axioms exists_actualOriginalNativeOrbitIsotropicSplit
end CannasHarness.Chapter28ActualOriginalOrbitIsotropicSplit
