import CannasHarness.Chapter28ActualHaarComplementFixedOrbitRange
import CannasHarness.Chapter28ActualNativeOrbitProductJetTube
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualCommutingComplementOrbitTube
open CannasHarness.Smooth
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice
open CannasHarness.Chapter28ActualHaarComplementFixedOrbitRange
open CannasHarness.Chapter28ActualNativeOrbitProductJetTube
variable {D B E G L M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ B] [FiniteDimensional ℝ E] [CompleteSpace E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [Group L] [TopologicalSpace L] [ChartedSpace B L] [LieGroup 𝓘(ℝ,B) ∞ L] [CompactSpace L]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable (ψ : SmoothAction D G E M) (a : SmoothAction B L E M)
  (p : M) (hp : ∀ h : G,ψ.action h p=p)
local notation "IM" => 𝓘(ℝ,E)
local notation "IL" => 𝓘(ℝ,B)
local notation "o" => (fun l : L↦a.action l p)
local notation "JN" => (show B→L[ℝ]E from mfderiv IL IM o 1)
local notation "U" => (JN).toLinearMap.range

/-- Starting with the original commuting smooth actions, construct
the genuine compact-complement product chart and the original
stabilizer-compatible transverse slice. No chosen invariant
submodule, chart, slice, local inverse or compact tube is input.
The complementary orbit itself and its native differential must
be injective. The result is an ordinary, not symplectic, local model. -/
theorem exists_actualNativeCommutingComplementOrbitTube
    (hComm : ∀ (h : G) (l : L) (x : M),ψ.action h (a.action l x)=a.action l (ψ.action h x))
    (hInject : Injective o) (hJet : Injective JN) :
    ∃ (W : Submodule ℝ E)(c : OpenPartialHomeomorph M E)(hz : (0:E)∈c.target),
      let X := actualBochnerSliceOpen W c
      let s := actualBochnerSliceMap W c
      let z : X := ⟨(0:W),hz⟩
      IsCompl U W ∧ s z=p ∧
      (∀ (h : G)(u : X),∃ v : X,
        v.val.val=fixedTangentRepresentation ψ p hp h u.val.val ∧ s v=ψ.action h (s u)) ∧
      ∃ (V : Set X)(C : PartialDiffeomorph (𝓘(ℝ,B).prod 𝓘(ℝ,W)) IM (L×X) M ∞),
        IsOpen V ∧ z∈V ∧ C.source=(univ×ˢV) ∧
        C.target=(fun q : L×X↦a.action q.1 (s q.2)) '' (univ×ˢV) ∧
        (∀ q : L×X,C q=a.action q.1 (s q.2)) ∧
        (∀ l : L,∀ y∈C.target,a.action l y∈C.target) := by
  let R := fixedTangentRepresentation ψ p hp
  have hR : Continuous (fun h : G↦(R h).toContinuousLinearMap) :=
    (fixedTangentRepresentation_contMDiff ψ p hp).continuous
  have hC : ContMDiff IL IM ∞ o := a.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hF (h : G) (l : L) : ψ.action h (o l)=o l := (hComm h l p).trans (congrArg (a.action l) (hp h))
  have hU : U≤CannasHarness.Smooth.Ch27MorseFixed.fixedVectorSubspace R :=
    actualFixedOrbitRange_le_fixedTangent ψ p hp o (1:L) (a.one p) hC hF
  obtain ⟨W,hUW,hW⟩ := exists_actualHaarComplement_to_fixed_submodule R hR U hU
  obtain ⟨c,hz,hpC,hSmooth,_hInj,hDer,hEquiv⟩ := exists_actualBochnerInvariantTransverseSlice W ψ p hp hW
  let X := actualBochnerSliceOpen W c
  let s := actualBochnerSliceMap W c
  let z : X := ⟨(0:W),hz⟩
  have hpz : s z=p := hpC
  refine ⟨W,c,hz,hUW,hpC,hEquiv,?_⟩
  letI : MulAction L M := a.toMulAction
  let O : B→L[ℝ]E := rawActualMarkedComplementOrbitJet (D:=B) (F:=E) (L:=L) s z
  let J : W→L[ℝ]E := rawActualMarkedTransverseJet (E:=W) (F:=E) s z
  have hO : O=JN := by
    let k (g : L→M) : B→L[ℝ]E := mfderiv IL IM g (1:L)
    have hE : (fun l : L↦l•s z)=o := by
      funext l
      change a.action l (s z)=a.action l p
      exact congrArg (a.action l) hpz
    exact congrArg k hE
  have hJ : J=W.subtypeL := hDer
  have hB : Injective (fun l : L↦l•s z) := by
    intro l l' h
    change a.action l (s z)=a.action l' (s z) at h
    exact hInject ((congrArg (a.action l) hpz).symm.trans (h.trans (congrArg (a.action l') hpz)))
  have hKerO : O.toLinearMap.ker=⊥ := by
    rw [hO]
    exact LinearMap.ker_eq_bot.mpr hJet
  have hKerJ : J.toLinearMap.ker=⊥ := by
    rw [hJ]
    exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
  have hComp : IsCompl O.toLinearMap.range J.toLinearMap.range := by
    rw [hO,hJ]
    change IsCompl U W.subtype.range
    rw [Submodule.range_subtype]
    exact hUW
  have hAct : ContMDiff (𝓘(ℝ,B).prod IM) IM ∞ (fun q : L×M↦q.1•q.2) := a.smooth
  obtain ⟨V,C,hV,h0,hS,hT,hFunc,hInv⟩ :=
    exists_actualNativeOrbitProductTube_of_transversality s z hAct hSmooth hB hKerO hKerJ hComp
  exact ⟨V,C,hV,h0,hS,hT,congrFun hFunc,hInv⟩

end CannasHarness.Chapter28ActualCommutingComplementOrbitTube
