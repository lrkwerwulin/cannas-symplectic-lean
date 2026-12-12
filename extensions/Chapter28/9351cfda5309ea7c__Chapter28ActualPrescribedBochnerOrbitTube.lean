import CannasHarness.Chapter28ActualBochnerInvariantOrbitTube
import CannasHarness.Chapter28ActualNativeOrbitProductJetTube
import CannasHarness.Chapter28ActualStockComplementOrbitImmersion
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualPrescribedBochnerOrbitTube
open CannasHarness.Smooth
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice
open CannasHarness.Chapter28ActualBochnerParameterAction
open CannasHarness.Chapter28ActualBochnerInvariantOrbitTube
open CannasHarness.Chapter28ActualNativeOrbitProductJetTube
open CannasHarness.Chapter28ActualStockComplementOrbitImmersion
open CannasHarness.Chapter29StandardCircleProductManifold

section Tube
variable {D B E G L M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [Group L] [TopologicalSpace L] [ChartedSpace B L]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (a : SmoothAction B L E M)
  (p : M) (hp : ∀ h : G,ψ.action h p=p) (W : Submodule ℝ E)
local notation "IM" => 𝓘(ℝ,E)
local notation "IL" => 𝓘(ℝ,B)
local notation "IW" => 𝓘(ℝ,W)
local notation "o" => (fun l : L↦a.action l p)
local notation "JN" => (show B→L[ℝ]E from mfderiv IL IM o 1)
local notation "U" => (JN).toLinearMap.range

/-- The chosen literal tangent subspace is preserved, rather than
erased by an existential over arbitrary transverse directions. -/
def ActualPrescribedBochnerOrbitTube : Prop :=
    ∃ (c : OpenPartialHomeomorph M E)(hz : (0:E)∈c.target)
      (hC : ActualBochnerParameterCompatible ψ p hp W c),
      let X := actualBochnerSliceOpen W c
      let s := actualBochnerSliceMap W c
      let z : X := ⟨(0:W),hz⟩
      letI := actualBochnerParameterMulAction ψ p hp W c hC
      s z=p ∧ (mfderiv IW IM s z : W→L[ℝ]E)=W.subtypeL ∧
      ∃ (V : Set X)(C : PartialDiffeomorph (𝓘(ℝ,B).prod IW) IM (L×X) M ∞),
        IsOpen V ∧ z∈V ∧
        (∀ g : G,∀ u : X,g•u∈V ↔ u∈V) ∧
        C.source=(univ×ˢV) ∧
        C.target=(fun q : L×X↦a.action q.1 (s q.2)) '' (univ×ˢV) ∧
        (∀ q : L×X,C q=a.action q.1 (s q.2)) ∧
        (∀ (g : G)(l : L)(q : L×X),C (l*q.1,g•q.2)=a.action l (ψ.action g (C q))) ∧
        (∀ (g : G)(l : L),∀ x∈C.target,a.action l (ψ.action g x)∈C.target) ∧
        (∀ l : L,a.action l p∈C.target)

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ E] [CompleteSpace E]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [LieGroup 𝓘(ℝ,B) ∞ L] [CompactSpace L] [T2Space M]

/-- Construct the doubly equivariant native whole-orbit tube on a
prescribed original invariant transverse subspace, with its true
inclusion first jet. In particular an upcoming symplectic choice
of transverse subspace does not require redoing any chart theorem. -/
theorem exists_actualPrescribedBochnerOrbitTube
    (hComm : ∀ (h : G) (l : L) (x : M),ψ.action h (a.action l x)=a.action l (ψ.action h x))
    (hInject : Injective o) (hJet : Injective JN) (hWU : IsCompl U W)
    (hW : ∀ (h : G)(w : W),fixedTangentRepresentation ψ p hp h w.val∈W) :
    ActualPrescribedBochnerOrbitTube ψ a p hp W := by
  obtain ⟨c,hz,hCtr,hSm,_hi,hD,hCompat⟩ := exists_actualBochnerInvariantTransverseSlice W ψ p hp hW
  let X := actualBochnerSliceOpen W c
  let s := actualBochnerSliceMap W c
  let z : X := ⟨(0:W),hz⟩
  letI : MulAction L M := a.toMulAction
  have hCenter : s z=p := hCtr
  let e (l : L) := l•s z
  have hEq : e=o := funext fun l↦congrArg (a.action l) hCenter
  have hB : Injective e := hEq.symm ▸ hInject
  let O : B→L[ℝ]E := rawActualMarkedComplementOrbitJet (D:=B) (F:=E) (L:=L) s z
  let J : W→L[ℝ]E := rawActualMarkedTransverseJet (E:=W) (F:=E) s z
  let j (f : L→M) : B→L[ℝ]E := mfderiv IL IM f (1:L)
  have hO : O=JN := congrArg j hEq
  have hK : O.toLinearMap.ker=⊥ := by rw [hO]; exact LinearMap.ker_eq_bot.mpr hJet
  have hJ : J=W.subtypeL := hD
  have hK' : J.toLinearMap.ker=⊥ := by rw [hJ]; exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
  have hSplit : IsCompl O.toLinearMap.range J.toLinearMap.range := by
    rw [hO,hJ]
    change IsCompl U W.subtype.range
    rwa [Submodule.range_subtype]
  have hAct : ContMDiff (𝓘(ℝ,B).prod IM) IM ∞ (fun q : L×M↦q.1•q.2) := a.smooth
  obtain ⟨V,C,hV,hzV,hCS,_hT,hCF,_hInv⟩ :=
    exists_actualNativeOrbitProductTube_of_transversality s z hAct hSm hB hK hK' hSplit
  exact ⟨c,hz,hCompat,hCtr,hD,exists_actualBochnerInvariantOrbitTube_restriction ψ a p hp W c hz hCompat
    hComm hCtr V C hV hzV hCS (congrFun hCF)⟩

end Tube

section Stock
variable {K D E G M : Type} [Fintype K]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable (ψ : SmoothAction D G E M) (p : M) (hp : ∀ h : G,ψ.action h p=p) (W : Submodule ℝ E)
local notation "B₀" => CircleProductModel K
local notation "L₀" => (K→Circle)
local instance stockCharts : ChartedSpace B₀ L₀ := standardCircleProductChartedSpace K

/-- For the literal stock complement one supplies no original
orbit derivative rank: it follows from genuine orbit injectivity.
The same prescribed transverse subspace and original actions are
kept in the conclusion. -/
theorem exists_actualStockPrescribedBochnerOrbitTube
    (a : SmoothAction B₀ L₀ E M)
    (hComm : ∀ (h : G)(l : L₀)(x : M),ψ.action h (a.action l x)=a.action l (ψ.action h x))
    (hInject : Injective (fun l : L₀↦a.action l p))
    (hUW : let O : B₀→L[ℝ]E := mfderiv 𝓘(ℝ,B₀) 𝓘(ℝ,E) (fun l : L₀↦a.action l p) 1
      IsCompl O.toLinearMap.range W)
    (hW : ∀ (h : G)(w : W),fixedTangentRepresentation ψ p hp h w.val∈W) :
    ActualPrescribedBochnerOrbitTube ψ a p hp W := by
  letI := standardCircleProductLieGroup K
  letI : MulAction L₀ M := a.toMulAction
  have hJ := actualStockComplementOrbit_native_jet_injective (E:=E) p a.smooth hInject
  exact exists_actualPrescribedBochnerOrbitTube ψ a p hp W hComm hInject hJ hUW hW

end Stock
end CannasHarness.Chapter28ActualPrescribedBochnerOrbitTube
