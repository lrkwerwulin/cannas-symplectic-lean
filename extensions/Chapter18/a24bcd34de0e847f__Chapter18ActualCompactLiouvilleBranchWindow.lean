import CannasHarness.Chapter18ActualLocalCompactFiberIsolation
import CannasHarness.Chapter18ActualJointRegularLevelAtlas
import CannasHarness.Chapter18ActualCompactBandJointEndpoint
import Mathlib.Topology.Connected.LocallyConnected

/-! A single literal compact connected component of the original
central regular level has an isolated open neighbourhood with
compact regular nearby restricted levels. No compactness of any
other original component, and no proper original map, is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

variable {n : ℕ} {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n→ℝ)
local notation "IY" => 𝓘(ℝ,Fin n→ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n→ℝ) × (Fin n→ℝ))

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

def actualOriginalRegularLocus : Set M :=
  {p | Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p)}

omit [T2Space M] in
theorem actualOriginalRegularLocus_isOpen (hdim : Module.finrank ℝ E=2*n) :
    IsOpen H.actualOriginalRegularLocus := by
  let f := actualJointIntegralMap H.f
  have hf := actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)
  have hd : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by simp [hdim,two_mul]
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨e,hpE,hEq⟩ := actualJointMap_projectionChart (Q := Y) f hf p hp hd
  apply Filter.mem_of_superset (e.open_source.mem_nhds hpE)
  intro q hq
  have he := e.isLocalDiffeomorphAt IM IYY ∞ hq
  have heD := he.mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0)
  have hfs : HasMFDerivAt IYY IY (Prod.fst : Y×Y→Y) (e q) (ContinuousLinearMap.fst ℝ Y Y) :=
    (ContinuousLinearMap.fst ℝ Y Y).hasFDerivAt.hasMFDerivAt
  have hG : f =ᶠ[𝓝 q] (Prod.fst : Y×Y→Y) ∘ (e : M→(Y×Y)) :=
    Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hq) (fun x hx => (hEq x hx).symm)
  have hD : (show E→L[ℝ]Y from mfderiv IM IY f q) =
      (ContinuousLinearMap.fst ℝ Y Y).comp (mfderiv IM IYY e q) := by
    rw [hG.mfderiv_eq,mfderiv_comp q hfs.mdifferentiableAt heD,hfs.mfderiv]
  have hE : Surjective (mfderiv IM IYY e q) :=
    (he.mfderivToContinuousLinearEquiv (by simp : (∞:WithTop ℕ∞)≠0)).surjective
  have hF : Surjective (ContinuousLinearMap.fst ℝ Y Y) := fun y => ⟨(y,0),rfl⟩
  let L : E→L[ℝ]Y := mfderiv IM IY f q
  have hL : L=(ContinuousLinearMap.fst ℝ Y Y).comp (mfderiv IM IYY e q) := hD
  change Surjective L
  rw [hL]
  exact hF.comp hE

def actualOriginalLiouvilleLeaf {c : Y} (p : H.level c) : Set M :=
  (Subtype.val : H.level c → M) '' connectedComponent p

omit [T2Space M] in
private theorem actualOriginalLiouvilleLeaf_relative_open {c : Y} (p : H.level c)
    (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ q : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val)) :
    ∃ S : Set M, IsOpen S ∧ S ∩ (actualJointIntegralMap H.f) ⁻¹' ({c}:Set Y)=H.actualOriginalLiouvilleLeaf p := by
  let f := actualJointIntegralMap H.f
  have hd : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by simp [hdim,two_mul]
  let D := actualJointRegularAtlas (Q := Y) f c
    (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)) hReg hd
  letI := D.chartedSpace
  letI : LocallyConnectedSpace (H.level c) := ChartedSpace.locallyConnectedSpace Y (H.level c)
  have ho : IsOpen (connectedComponent p) := isOpen_connectedComponent
  obtain ⟨S,hS,he⟩ := (Topology.IsInducing.subtypeVal.isOpen_iff).mp ho
  refine ⟨S,hS,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hxc⟩
    let q : H.level c := ⟨x,Set.mem_singleton_iff.mp hxc⟩
    refine ⟨q,?_ ,rfl⟩
    rw [←he]
    exact hx
  · rintro ⟨q,hq,rfl⟩
    refine ⟨?_,Set.mem_singleton_iff.mpr q.property⟩
    rw [←he] at hq
    exact hq

/-- Isolate the literal compact connected original leaf in a common
open regular value window, using only a compact ambient closure and
avoidance of its actual frontier values. Every restricted fiber is
compact, despite possible noncompact original fibers and components. -/
theorem actualCompactLiouvilleLeaf_isolatedRegularWindow {c : Y} (p : H.level c)
    (hdim : Module.finrank ℝ E=2*n)
    (hReg : ∀ q : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) q.val))
    (hK : IsCompact (connectedComponent p)) :
    ∃ O : Opens M, IsCompact (closure (O : Set M)) ∧ closure (O : Set M)⊆H.actualOriginalRegularLocus ∧
      ∃ ε > (0:ℝ), Disjoint (Metric.ball c ε) ((actualJointIntegralMap H.f) '' frontier (O : Set M)) ∧
      let W : Opens M := ⟨(O : Set M) ∩ (actualJointIntegralMap H.f) ⁻¹' Metric.ball c ε,
        O.isOpen.inter (Metric.isOpen_ball.preimage
          (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)).continuous)⟩
      H.actualOriginalLiouvilleLeaf p⊆W ∧ (W : Set M) ∩ (actualJointIntegralMap H.f) ⁻¹' ({c}:Set Y)=
        H.actualOriginalLiouvilleLeaf p ∧
      (∀ L⊆Metric.ball c ε, IsCompact L → IsCompact ((W : Set M) ∩ (actualJointIntegralMap H.f) ⁻¹' L)) ∧
      ∀ b∈Metric.ball c ε, CompactSpace (JointLevel (actualJointIntegralMap H.f ∘ (Subtype.val : W→M)) b) := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let K := H.actualOriginalLiouvilleLeaf p
  let f := actualJointIntegralMap H.f
  have hf := (actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)).continuous
  have hK' : IsCompact K := hK.image continuous_subtype_val
  have hKR : K ⊆ H.actualOriginalRegularLocus := by
    rintro _ ⟨q,_,rfl⟩
    exact hReg q
  obtain ⟨O,hO,hKO,hClR,hClC,hOc,ε,hε,hDis,_,hComp⟩ :=
    actualLocalCompactFiberIsolation f hf c K H.actualOriginalRegularLocus hK'
      (H.actualOriginalRegularLocus_isOpen hdim) hKR (H.actualOriginalLiouvilleLeaf_relative_open p hdim hReg)
  let V : Opens M := ⟨O,hO⟩
  let W : Opens M := ⟨O ∩ f ⁻¹' Metric.ball c ε,hO.inter (Metric.isOpen_ball.preimage hf)⟩
  have hKW : K⊆W := by
    intro x hx
    have h := (show x∈O ∩ f ⁻¹' ({c}:Set Y) by rw [hOc]; exact hx).2
    have hfc : f x=c := Set.mem_singleton_iff.mp h
    have hxB : f x∈Metric.ball c ε := by rw [hfc]; exact Metric.mem_ball_self hε
    exact ⟨hKO hx,hxB⟩
  have hWc : (W : Set M) ∩ f ⁻¹' ({c}:Set Y)=K := by
    apply Subset.antisymm
    · intro x hx
      rw [←hOc]
      exact ⟨hx.1.1,hx.2⟩
    · intro x hx
      exact ⟨hKW hx,(show x∈O ∩ f ⁻¹' ({c}:Set Y) by rw [hOc]; exact hx).2⟩
  have hWL (L : Set Y) (hLB : L⊆Metric.ball c ε) : (W : Set M) ∩ f ⁻¹' L=O ∩ f ⁻¹' L := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,fun hx => ⟨⟨hx.1,hLB hx.2⟩,hx.2⟩⟩
  have hWC (L : Set Y) (hLB : L⊆Metric.ball c ε) (hLc : IsCompact L) : IsCompact ((W : Set M) ∩ f ⁻¹' L) := by
    rw [hWL L hLB]
    exact hComp L hLB hLc
  refine ⟨V,hClC,hClR,ε,hε,hDis,hKW,hWc,hWC,?_⟩
  intro b hb
  let Z := JointLevel (f ∘ (Subtype.val : W→M)) b
  let j : Z → M := (Subtype.val : W→M) ∘ Subtype.val
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hImg : j '' (univ:Set Z) = (W : Set M) ∩ f ⁻¹' ({b}:Set Y) := by
    ext x
    constructor
    · rintro ⟨q,_,rfl⟩
      exact ⟨q.val.property,Set.mem_singleton_iff.mpr q.property⟩
    · rintro ⟨hx,hf⟩
      exact ⟨⟨⟨x,hx⟩,Set.mem_singleton_iff.mp hf⟩,mem_univ _,rfl⟩
  refine ⟨hj.isCompact_iff.mpr ?_⟩
  rw [hImg]
  exact hWC _ (Set.singleton_subset_iff.mpr hb) isCompact_singleton

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actualOriginalRegularLocus_isOpen
#print axioms ActualJointHamiltonianData.actualCompactLiouvilleLeaf_isolatedRegularWindow
end CannasHarness.Smooth.Ch18JointRegular
