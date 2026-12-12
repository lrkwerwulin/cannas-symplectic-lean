import CannasHarness.Chapter28ActualOriginalOrbitIsotropicSplit
import CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalFullStabilizerNativeRep
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalOrbitIsotropicSplit
open CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation

variable {I J N E M:Type} [Fintype I] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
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

/-- The topology of the inherited full stabilizer, not a substitute
stabilizer. The genuine ambient monomial is a continuous bijection
from the stock compact group onto this exact subgroup. -/
def actualOriginalFullStabilizerMarkHomeomorph
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T)
    (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c) : T ≃ₜ ↥(ψ.stabilizer p) := by
  have hj : Continuous (fun g:T↦(χ.symm g).val) := by
    have h : Continuous (actualMarkedActiveDiskMonomial C : T→G) :=
      (actualMarkedActiveDiskMonomial_contMDiff C).continuous
    exact h.congr (fun g↦(hMark g).symm)
  have h : Continuous (χ.symm:T → ↥(ψ.stabilizer p)) := hj.subtype_mk (fun g↦(χ.symm g).property)
  exact χ.symm.toEquiv.toHomeomorphOfContinuousClosed h h.isClosedMap

/-- The genuine full native derivative representation into actual
ambient linear homeomorphisms. Its inverse is the native derivative
of the inverse group element by the stock source law. -/
def actualOriginalFullStabilizerAmbientRep
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T)
    (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c) : ↥(ψ.stabilizer p)→*(E≃L[ℝ]E) := by
  let ψ₀ := actualOriginalMarkedActiveDiskAction ψ C
  let hp := actualOriginalMarkedActiveDiskAction_fixes ψ p C χ hMark
  let R := actualStockOriginalTangentHom ψ₀ p hp
  exact
    { toFun := fun h↦actualStockOriginalTangentEquiv ψ₀ p hp (χ h)
      map_one' := by
        ext v
        change R (χ 1) v=v
        rw [map_one χ,map_one R]
        rfl
      map_mul' := by
        intro h k
        ext v
        change R (χ (h*k)) v=R (χ h) (R (χ k) v)
        rw [map_mul χ,map_mul R]
        rfl }

theorem actualOriginalFullStabilizerAmbientRep_apply
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T)
    (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c) (h:↥(ψ.stabilizer p)) (v:E) :
    actualOriginalFullStabilizerAmbientRep ψ p C χ hMark h v=
      (mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) v := by
  change (mfderiv Iₘ Iₘ (ψ.action (actualMarkedActiveDiskMonomial C (χ h))) p:E→L[ℝ]E) v=_
  rw [←hMark,χ.symm_apply_apply]

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The parameterized ORIGINAL native derivative is smooth on the
actual stock mark, in operator norm, not just pointwise in v. -/
theorem actualOriginalFullStabilizerAmbientRep_marked_contMDiff
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T)
    (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c) :
    ContMDiff Iᴛ 𝓘(ℝ,E→L[ℝ]E) ∞
      (fun g:T↦(actualOriginalFullStabilizerAmbientRep ψ p C χ hMark (χ.symm g)).toContinuousLinearMap) := by
  let ψ₀ := actualOriginalMarkedActiveDiskAction ψ C
  let hp := actualOriginalMarkedActiveDiskAction_fixes ψ p C χ hMark
  apply (actualStockOriginalTangentHom_contMDiff ψ₀ p hp).congr
  intro g
  apply ContinuousLinearMap.ext
  intro v
  change actualStockOriginalTangentHom ψ₀ p hp (χ (χ.symm g)) v=actualStockOriginalTangentHom ψ₀ p hp g v
  rw [χ.apply_symm_apply]

variable [FiniteDimensional ℝ E]

/-- From the same native geometry construct the exact full stabilizer
linear symplectic representation on the actual W (not supplied).
Its kernel equals exactly the ambient first-jet kernel. The
operator family on the true inherited stabilizer is continuous,
and its expression on the genuine stock mark is C∞. No assertion
about global effectivity or compatible complex coordinates yet. -/
theorem exists_actualOriginalNativeSymplecticSliceRep
    (ψ:SmoothAction Dɢ G E M) (p:M) (C:Basis (I⊕J) ℤ (N→ℤ))
    (χ:ψ.stabilizer p≃*T)
    (hMark:∀c:T,(χ.symm c).val=actualMarkedActiveDiskMonomial C c)
    (Ω:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ) (hψ:ψ.IsSymplectic Ω) (hμ:IsMomentMap ψ Ω μ) :
    let U : Submodule ℝ E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
    let B := actualNativeOrbitBilinear Ω.form p
    ∃(W:Submodule ℝ E)(Q:↥(ψ.stabilizer p)→*(W≃L[ℝ]W)),
      U⊔W=Uᵒ[B] ∧ Disjoint U W ∧ (B.restrict W).Nondegenerate ∧
      (∀(h:↥(ψ.stabilizer p))(w:W),(Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val) ∧
      (∀(h:↥(ψ.stabilizer p))(w z:W),(B.restrict W) (Q h w) (Q h z)=(B.restrict W) w z) ∧
      ContMDiff Iᴛ 𝓘(ℝ,W→L[ℝ]W) ∞ (fun g:T↦(Q (χ.symm g)).toContinuousLinearMap) ∧
      Continuous (fun h:↥(ψ.stabilizer p)↦(Q h).toContinuousLinearMap) ∧
      ∀h:↥(ψ.stabilizer p),Q h=1 ↔ mfderiv Iₘ Iₘ (ψ.action h.val) p=ContinuousLinearMap.id ℝ E := by
  let U : Submodule ℝ E := (mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1:Dɢ→L[ℝ]E).toLinearMap.range
  let B := actualNativeOrbitBilinear Ω.form p
  obtain ⟨V,W,S,_hV,_hInt,hUW,_hAltW,hNDW,hWAct,_hS,_hY,_hIY,hCompl,_hUY,hOr,hFix,_hB⟩ :=
    exists_actualOriginalNativeOrbitIsotropicSplit ψ Ω μ hψ hμ p C χ hMark
  let Y := ((Wᵒ[B]).subtype.comp S).range
  let R := actualOriginalFullStabilizerAmbientRep ψ p C χ hMark
  let P : E→L[ℝ]W := (W.projectionOnto (U⊔Y) hOr.symm).toContinuousLinearMap
  have hJ (h:↥(ψ.stabilizer p)) (v:E) : R h v=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) v :=
    actualOriginalFullStabilizerAmbientRep_apply ψ p C χ hMark h v
  have hW (h:↥(ψ.stabilizer p)) (w:W) : R h w.val∈W := (hJ h w.val).symm ▸ hWAct h w
  let Q := actualRestrictedLinearNormalRep R W hW
  have hQ (h:↥(ψ.stabilizer p)) (w:W) : (Q h w).val=(mfderiv Iₘ Iₘ (ψ.action h.val) p:E→L[ℝ]E) w.val :=
    (actualRestrictedLinearNormalRep_apply R W hW h w).trans (hJ h w.val)
  have hPreserve (h:↥(ψ.stabilizer p)) (w z:W) : (B.restrict W) (Q h w) (Q h z)=(B.restrict W) w z := by
    change B (Q h w).val (Q h z).val=B w.val z.val
    rw [hQ,hQ]
    have he := actualNativeOrbitBilinear_pullback Ω.form (ψ.action h.val) (hψ h.val) p w.val z.val
    dsimp only at he
    rwa [show ψ.action h.val p=p from h.property] at he
  have hMarkSmooth : ContMDiff Iᴛ 𝓘(ℝ,W→L[ℝ]W) ∞
      (fun g:T↦(Q (χ.symm g)).toContinuousLinearMap) := by
    have hR := actualOriginalFullStabilizerAmbientRep_marked_contMDiff ψ p C χ hMark
    have hRestrict : ContMDiff Iᴛ 𝓘(ℝ,W→L[ℝ]W) ∞
        (fun g:T↦P.comp ((R (χ.symm g)).toContinuousLinearMap.comp W.subtypeL)) :=
      contMDiff_const.clm_comp (hR.clm_comp contMDiff_const)
    apply hRestrict.congr
    intro g
    apply ContinuousLinearMap.ext
    intro w
    change Q (χ.symm g) w=P (R (χ.symm g) w.val)
    exact (W.projectionOnto_apply_of_mem_left hOr.symm (hW _ w)).symm
  have hCont : Continuous (fun h:↥(ψ.stabilizer p)↦(Q h).toContinuousLinearMap) := by
    let f := actualOriginalFullStabilizerMarkHomeomorph ψ p C χ hMark
    have hx := hMarkSmooth.continuous.comp f.symm.continuous
    convert hx using 1
    funext h
    change (Q h).toContinuousLinearMap=(Q (χ.symm (χ h))).toContinuousLinearMap
    rw [χ.symm_apply_apply]
  refine ⟨W,Q,hUW,hCompl.disjoint.mono_right le_sup_right,hNDW,hQ,hPreserve,hMarkSmooth,hCont,?_⟩
  intro h
  constructor
  · intro hEq
    let D : E→L[ℝ]E := mfderiv Iₘ Iₘ (ψ.action h.val) p
    change D=ContinuousLinearMap.id ℝ E
    apply ContinuousLinearMap.ext
    intro x
    have hx : x∈(U⊔Y)⊔W := hOr.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    have hD (w:W) : D w.val=w.val :=
      (hQ h w).symm.trans (by rw [hEq]; rfl)
    have hu' : D u=u := hFix h ⟨u,hu⟩
    change D (u+w)=u+w
    rw [map_add,hu',hD ⟨w,hw⟩]
  · intro hEq
    apply ContinuousLinearEquiv.ext
    funext w
    apply Subtype.ext
    rw [hQ h w,hEq]
    rfl

#print axioms actualOriginalFullStabilizerAmbientRep_apply
#print axioms actualOriginalFullStabilizerAmbientRep_marked_contMDiff
#print axioms exists_actualOriginalNativeSymplecticSliceRep
end CannasHarness.Chapter28ActualOriginalFullStabilizerNativeRep
