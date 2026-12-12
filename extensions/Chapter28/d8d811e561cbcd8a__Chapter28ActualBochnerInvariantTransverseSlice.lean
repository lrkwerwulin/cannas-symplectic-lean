import CannasHarness.Chapter28ActualCenteredBochnerNativeJet
import CannasHarness.Chapter28ActualNativeLocalFormTransport
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice
open CannasHarness.Smooth
open CannasHarness.Chapter28CompactFixedCoordinateWindow
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28CompactFixedBochnerChart
open CannasHarness.Chapter28ActualCenteredBochnerNativeJet
open CannasHarness.Chapter28ActualNativeLocalFormTransport

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable (W : Submodule ℝ E) (e : OpenPartialHomeomorph M E)

def actualBochnerSliceOpen : Opens W :=
  ⟨Subtype.val ⁻¹' e.target,e.open_target.preimage continuous_subtype_val⟩

/-- Literal inverse-chart restriction from an open set in the TRUE
original tangent submodule, with its inherited norm and atlas. -/
def actualBochnerSliceMap (w : actualBochnerSliceOpen W e) : M := e.symm w.val.val
local notation "S" => actualBochnerSliceOpen W e
local notation "s" => actualBochnerSliceMap W e
local notation "Iᵂ" => 𝓘(ℝ,W)
local notation "I" => 𝓘(ℝ,E)

theorem actualBochnerSliceMap_contMDiff (he : ContMDiffOn I I ∞ e.symm e.target) :
    ContMDiff Iᵂ I ∞ s :=
  he.comp_contMDiff ((W.subtypeL).contDiff.contMDiff.comp contMDiff_subtype_val)
    (fun w↦w.property)

omit [ChartedSpace E M] in
theorem actualBochnerSliceMap_coordinates (w : S) : e (s w)=w.val.val :=
  e.right_inv w.property

omit [ChartedSpace E M] in
theorem actualBochnerSliceMap_injective : Injective s := by
  intro p q h
  have hQ := congrArg (fun x : M↦e x) h
  change e (s p)=e (s q) at hQ
  rw [actualBochnerSliceMap_coordinates,actualBochnerSliceMap_coordinates] at hQ
  exact Subtype.ext (Subtype.ext hQ)

theorem actualBochnerSliceMap_native_jet
    (he0 : (0:E)∈e.target)
    (hSmooth : ContMDiffOn I I ∞ e.symm e.target)
    (hJ : (mfderiv I I e.symm 0 : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E) :
    (mfderiv Iᵂ I s ⟨(0:W),he0⟩ : W→L[ℝ]E)=W.subtypeL := by
  let z : S := ⟨(0:W),he0⟩
  let J : W→L[ℝ]E := W.subtypeL
  let incl : S → W := Subtype.val
  let F : S→E := J ∘ incl
  have hZ : F z=0 := map_zero J
  have hd : MDifferentiableAt Iᵂ Iᵂ incl z :=
    contMDiff_subtype_val.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0)
  have hJd : HasMFDerivAt Iᵂ I J (incl z) J := J.hasFDerivAt.hasMFDerivAt
  have hA := mfderiv_comp z hJd.mdifferentiableAt hd
  change (mfderiv Iᵂ I F z : W→L[ℝ]E)=
    (mfderiv Iᵂ I J (incl z) : W→L[ℝ]E).comp (mfderiv Iᵂ Iᵂ incl z : W→L[ℝ]W) at hA
  have hSub : (mfderiv Iᵂ Iᵂ incl z : W→L[ℝ]W)=ContinuousLinearMap.id ℝ W :=
    actualNativeOpenSubtype_mfderiv S z
  have hJd' : (mfderiv Iᵂ I J (incl z) : W→L[ℝ]E)=J := hJd.mfderiv
  have hFA : (mfderiv Iᵂ I F z : W→L[ℝ]E)=J :=
    hA.trans ((congrArg₂ (fun A : W→L[ℝ]E↦fun B : W→L[ℝ]W↦A.comp B) hJd' hSub).trans
      (ContinuousLinearMap.comp_id J))
  have hE : MDifferentiableAt I I e.symm (F z) := by
    rw [hZ]
    exact (hSmooth.contMDiffAt (e.open_target.mem_nhds he0)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt Iᵂ I F z := hJd.mdifferentiableAt.comp z hd
  have hC := mfderiv_comp z hE hF
  change (mfderiv Iᵂ I s z : W→L[ℝ]E)=
    (mfderiv I I e.symm (F z) : E→L[ℝ]E).comp (mfderiv Iᵂ I F z : W→L[ℝ]E) at hC
  have hE0 : (mfderiv I I e.symm (F z) : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := hZ.symm ▸ hJ
  exact hC.trans ((congrArg₂ (fun A : E→L[ℝ]E↦fun B : W→L[ℝ]E↦A.comp B) hE0 hFA).trans
    (ContinuousLinearMap.id_comp J))

section Original
variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (p : M) (hp : ∀ g : G,ψ.action g p=p)

/-- A native invariant transverse parameterization, constructed from
the ORIGINAL smooth compact action at its fixed point and a genuinely
invariant tangent submodule. No chart, smooth inverse or slice is
an input. This is a local ordinary slice, not a symplectic form. -/
theorem exists_actualBochnerInvariantTransverseSlice
    (hW : ∀ (g : G)(w : W),fixedTangentRepresentation ψ p hp g w.val∈W) :
    ∃ c : OpenPartialHomeomorph M E,∃ (h0 : (0:E)∈c.target),
      let S₀ := actualBochnerSliceOpen W c
      let s₀ := actualBochnerSliceMap W c
      let z₀ : S₀ := ⟨(0:W),h0⟩
      s₀ z₀=p ∧
      ContMDiff Iᵂ I ∞ s₀ ∧ Injective s₀ ∧
      (mfderiv Iᵂ I s₀ z₀ : W→L[ℝ]E)=W.subtypeL ∧
      ∀ (g : G)(w : S₀),∃ v : S₀,
        v.val.val=fixedTangentRepresentation ψ p hp g w.val.val ∧ s₀ v=ψ.action g (s₀ w) := by
  obtain ⟨c,hpC,_hSub,hc0,hFor,hInv,hSrc,hEq,_hH,hNative⟩ :=
    exists_original_smooth_equivariant_chart ψ p hp
  have h0 : (0:E)∈c.target := hc0 ▸ c.map_source hpC
  have hCtr : c.symm 0=p := hc0 ▸ c.left_inv hpC
  have hJet := actualBochnerInverse_native_mfderiv_zero ψ p hp c hpC hc0 hFor hInv hNative
  refine ⟨c,h0,hCtr,actualBochnerSliceMap_contMDiff W c hInv,actualBochnerSliceMap_injective W c,
    actualBochnerSliceMap_native_jet W c h0 hInv hJet,?_⟩
  intro g w
  let s₀ := actualBochnerSliceMap W c
  have hw : s₀ w∈c.source := c.map_target w.property
  have hg : ψ.action g (s₀ w)∈c.source := (hSrc g (s₀ w)).mpr hw
  have he : c (ψ.action g (s₀ w))=fixedTangentRepresentation ψ p hp g w.val.val :=
    (hEq g (s₀ w) hw).trans
      (congrArg (fun x : E↦fixedTangentRepresentation ψ p hp g x) (actualBochnerSliceMap_coordinates W c w))
  let vW : W := ⟨fixedTangentRepresentation ψ p hp g w.val.val,hW g w.val⟩
  have hv : vW.val∈c.target := (congrArg (fun z : E↦z∈c.target) he).mp (c.map_source hg)
  exact ⟨⟨vW,hv⟩,rfl,
    (congrArg (fun x : E↦c.symm x) he.symm).trans (c.left_inv hg)⟩

end Original
end CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice
