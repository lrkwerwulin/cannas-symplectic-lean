import CannasHarness.Chapter28ActualOriginalOrbitInvariantComplement
import CannasHarness.Chapter28ActualOrbitSymplecticSubspace
import CannasHarness.Chapter27ActualRestrictedMomentMap
import Mathlib.Analysis.Normed.Module.Alternating.Curry

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27GeneralConvexity (abelian_adjoint)
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalOrbitInvariantComplement
open CannasHarness.Chapter28ActualOrbitSymplecticSubspace

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₘ" => 𝓘(ℝ,E)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U

/-- The very same two-form on the actual native tangent frame,
curried as a bilinear form with the original slot ordering. -/
def actualNativeOrbitBilinear (Ω:Form E M 2) (p:M) : BilinForm ℝ E := by
  let A : E [⋀^Fin 2]→L[ℝ]ℝ := Ω p
  let e := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℝ) (0:Fin 1)).symm
  let J : (E→L[ℝ]ℝ)→ₗ[ℝ](E→ₗ[ℝ]ℝ) :=
    { toFun := fun f↦f.toLinearMap
      map_add' := fun _ _↦rfl
      map_smul' := fun _ _↦rfl }
  exact J.comp (e.toLinearEquiv.toLinearMap.comp A.curryLeft.toLinearMap)

theorem actualNativeOrbitBilinear_eval (Ω:Form E M 2) (p:M) (u v:E) :
    actualNativeOrbitBilinear Ω p u v=Form.eval₂ Ω p u v := by
  change ((show E [⋀^Fin 2]→L[ℝ]ℝ from Ω p).curryLeft u) (fun _ : Fin 1↦v)=Ω p ![u,v]
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem actualNativeOrbitBilinear_alt (Ω:Form E M 2) (p:M) :
    (actualNativeOrbitBilinear Ω p).IsAlt := by
  intro u
  rw [actualNativeOrbitBilinear_eval]
  exact (Ω p).map_eq_zero_of_eq ![u,u] (i:=0) (j:=1) rfl (by decide)

theorem actualNativeOrbitBilinear_pullback (Ω:Form E M 2) (f:M→M)
    (h:Form.pullback (E:=E) (F:=E) f Ω=Ω) (p:M) (u v:E) :
    let d : E→L[ℝ]E := mfderiv Iₘ Iₘ f p
    actualNativeOrbitBilinear Ω (f p) (d u) (d v)=actualNativeOrbitBilinear Ω p u v := by
  let d : E→L[ℝ]E := mfderiv Iₘ Iₘ f p
  change actualNativeOrbitBilinear Ω (f p) (d u) (d v)=actualNativeOrbitBilinear Ω p u v
  rw [actualNativeOrbitBilinear_eval,actualNativeOrbitBilinear_eval]
  have hp := congrArg (fun σ:Form E M 2↦σ p ![u,v]) h
  change Ω (f p) (fun i↦d (![u,v] i))=Ω p ![u,v] at hp
  have he : (fun i↦d (![u,v] i))=![d u,d v] := by
    funext i
    fin_cases i <;> rfl
  rwa [he] at hp

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actualNativeOrbitBilinear_nondegenerate (Ω:SymplecticForm E M) (p:M) :
    (actualNativeOrbitBilinear Ω.form p).Nondegenerate := by
  have hl (u:E) (hu:∀v:E,actualNativeOrbitBilinear Ω.form p u v=0) : u=0 :=
    Ω.isSymplectic.2.2 p u (fun v↦(actualNativeOrbitBilinear_eval Ω.form p u v).symm.trans (hu v))
  exact ⟨hl,fun v hv↦hl v (fun u↦(actualNativeOrbitBilinear_alt Ω.form p).isRefl u v (hv u))⟩

variable {I J N:Type} [Fintype I] [Fintype N]
local notation "T" => (I→Circle)
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iʀ" => 𝓘(ℝ,ℝ)
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- The actual orbit tangent range is isotropic. This follows by
differentiating the literal original moment invariance along the
actual ambient stock orbit, not from a model or an assumed rank. -/
theorem actualOriginalNativeOrbit_isotropic
    (ψ:SmoothAction Dɢ G E M) (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hμ:IsMomentMap ψ Ω μ) (p:M) :
    let U := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
    U≤Uᵒ[actualNativeOrbitBilinear Ω.form p] := by
  let a : G→M := fun g:G↦ψ.action g p
  let L : Dɢ→L[ℝ]E := mfderiv Iɢ Iₘ a 1
  have hA : ContMDiff Iɢ Iₘ ∞ a := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hA0 : a 1=p := ψ.one p
  have hΩ (u v:Dɢ) : actualNativeOrbitBilinear Ω.form p (L u) (L v)=0 := by
    let H : M→ℝ := fun q↦μ q u
    have hH : ContMDiff Iₘ Iʀ ∞ H := (ContinuousLinearMap.apply ℝ ℝ u).contMDiff.comp hμ.smooth
    have he : H ∘ a=(fun _ : G↦μ p u) := by
      funext g
      exact (hμ.equivariant g p u).trans (congrArg (fun x:Dɢ↦μ p x) (abelian_adjoint g⁻¹ u))
    have hDiff := mfderiv_comp (1:G) ((hH (a 1)).mdifferentiableAt (by simp))
      ((hA 1).mdifferentiableAt (by simp))
    rw [he,mfderiv_const,hA0] at hDiff
    have hZero : (mfderiv Iₘ Iʀ H p:E→L[ℝ]ℝ) (L v)=0 :=
      congrArg (fun j:Dɢ→L[ℝ]ℝ↦j v) hDiff.symm
    rw [actualNativeOrbitBilinear_eval]
    exact (hμ.hamiltonian u p (L v)).symm.trans hZero
  change L.toLinearMap.range≤(L.toLinearMap.range)ᵒ[actualNativeOrbitBilinear Ω.form p]
  intro x hx y hy
  obtain ⟨v,hv⟩ := hx
  obtain ⟨u,hu⟩ := hy
  change L u=y at hu
  change L v=x at hv
  change actualNativeOrbitBilinear Ω.form p y x=0
  rw [←hu,←hv]
  exact hΩ u v

/-- A genuine nondegenerate invariant symplectic slice in the
unchanged original native tangent space, constructed as the
intersection of the just-built invariant complement with the
actual symplectic orthogonal of the original orbit tangent. -/
theorem exists_actualOriginalNativeOrbitSymplecticSlice
    (ψ:SmoothAction Dɢ G E M) (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T)
    (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c) :
    let U := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
    let B := actualNativeOrbitBilinear Ω.form p
    ∃V W:Submodule ℝ E,
      IsCompl U V ∧ W=V⊓Uᵒ[B] ∧ U⊔W=Uᵒ[B] ∧ Disjoint U W ∧
      (B.restrict W).IsAlt ∧ (B.restrict W).Nondegenerate ∧ IsCompl W (Wᵒ[B]) ∧
      ∀(h:ψ.stabilizer p)(w:W),(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val∈W := by
  let O : Dɢ→L[ℝ]E := mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1
  let U := O.toLinearMap.range
  let B := actualNativeOrbitBilinear Ω.form p
  obtain ⟨V,hV,hInv⟩ := exists_actualOriginalOrbitInvariantComplement ψ p C χ hMark
  let W := actualSymplecticSliceSubspace B U V
  have hIso : U≤Uᵒ[B] := actualOriginalNativeOrbit_isotropic ψ Ω μ hμ p
  have hAlt : B.IsAlt := actualNativeOrbitBilinear_alt Ω.form p
  have hND : B.Nondegenerate := actualNativeOrbitBilinear_nondegenerate Ω p
  obtain ⟨hSum,hDisj⟩ := actualSymplecticSliceSubspace_split B U V hV hIso
  have hSlice : (B.restrict W).Nondegenerate :=
    actualSymplecticSliceSubspace_nondegenerate B hND hAlt.isRefl U V hV hIso
  refine ⟨V,W,hV,rfl,hSum,hDisj,(fun w:W↦hAlt w.val),hSlice,
    actualSymplecticSummand_isCompl_ortho B hAlt.isRefl W hSlice,?_⟩
  intro h w
  let d : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action h.val) p
  have hPair (u v:E) : B (d u) (d v)=B u v := by
    have hd := actualNativeOrbitBilinear_pullback Ω.form (ψ.action h.val) (hψ h.val) p u v
    dsimp only at hd
    rwa [show ψ.action h.val p=p from h.property] at hd
  have hFix (u:E) (hu:u∈U) : d u=u := by
    obtain ⟨v,hv⟩ := hu
    change O v=u at hv
    rw [←hv]
    exact actualOriginalStockStabilizer_fixesNativeOrbitJet ψ p h v
  exact actualSymplecticSliceSubspace_invariant B U V d hPair hFix
    (fun v hv↦hInv h ⟨v,hv⟩) w.property

#print axioms actualNativeOrbitBilinear_eval
#print axioms actualNativeOrbitBilinear_nondegenerate
#print axioms actualOriginalNativeOrbit_isotropic
#print axioms exists_actualOriginalNativeOrbitSymplecticSlice
end CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
