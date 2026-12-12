import CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
import CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue
import Mathlib.Analysis.Convex.Topology
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualRelativeSeamCocycleDerivation
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue

variable {M N K J : Type} [TopologicalSpace M] [TopologicalSpace N]
  [Fintype K] [MulAction (K→Circle) N]
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)

/-- Genuine relative seam phases satisfying the original local
comparison identities automatically obey the cocycle identity at
walls. Only interior moment coverage and the original free action
at interior values are used; no freeness at a collapsed orbit. -/
theorem actualRelativeSeamCocycle_of_freeInterior
    (μ : M→V) (ν : N→V) (S : Set V) (hS : Convex ℝ S) (hInt : (interior S).Nonempty)
    (hM : ∀q∈interior S,∃x : M,μ x=q)
    (hFree : ∀y,ν y∈interior S→Injective (fun a : T↦a•y))
    (U : J→Set V) (hU : ∀i,IsOpen (U i)) (D : ActualMomentOpenComparisons μ ν U)
    (g : J→J→V→T)
    (hg : ∀ i j r,ContDiffOn ℝ ∞ (fun x=>(g i j x r:ℂ)) ((S∩U i)∩U j))
    (hTrans : ∀ i j (x : M) (hi : μ x∈U i) (hj : μ x∈U j),
      (D.patch j ⟨x,hj⟩:N)=g i j (μ x)•(D.patch i ⟨x,hi⟩:N)) :
    ∀ k i j q,q∈S→q∈U k→q∈U i→q∈U j→g k i q*g i j q=g k j q := by
  intro k i j q hq hqk hqi hqj
  let O := U k∩(U i∩U j)
  have hO : IsOpen O := (hU k).inter ((hU i).inter (hU j))
  let P : V→T×T := fun x↦(g k i x*g i j x,g k j x)
  have hc (r s : J) := actualRelativeCircleProductPhase_continuousOn (g r s) ((S∩U r)∩U s) (hg r s)
  have hC1 : ContinuousOn (g k i) (S∩O) :=
    (hc k i).mono (fun _ h↦⟨⟨h.1,h.2.1⟩,h.2.2.1⟩)
  have hC2 : ContinuousOn (g i j) (S∩O) :=
    (hc i j).mono (fun _ h↦⟨⟨h.1,h.2.2.1⟩,h.2.2.2⟩)
  have hC3 : ContinuousOn (g k j) (S∩O) :=
    (hc k j).mono (fun _ h↦⟨⟨h.1,h.2.1⟩,h.2.2.2⟩)
  have hC : ContinuousOn P (S∩O) := (hC1.mul hC2).prodMk hC3
  have hId : MapsTo P (interior S∩O) (diagonal T) := by
    intro r hr
    obtain ⟨x,rfl⟩ := hM r hr.1
    let z := (D.patch k ⟨x,hr.2.1⟩:N)
    have hz : ν z∈interior S :=
      (D.moment k ⟨x,hr.2.1⟩).symm ▸ hr.1
    change g k i (μ x)*g i j (μ x)=g k j (μ x)
    apply hFree z hz
    change (g k i (μ x)*g i j (μ x))•(D.patch k ⟨x,hr.2.1⟩:N)=
      g k j (μ x)•(D.patch k ⟨x,hr.2.1⟩:N)
    rw [mul_comm (g k i (μ x)) (g i j (μ x)),mul_smul,
      ←hTrans k i x hr.2.1 hr.2.2.1,←hTrans i j x hr.2.2.1 hr.2.2.2,
      ←hTrans k j x hr.2.1 hr.2.2.2]
  have hqO : q∈O := ⟨hqk,hqi,hqj⟩
  have hQ : q∈closure (interior S∩O) := by
    rw [inter_comm]
    apply hO.inter_closure
    refine ⟨hqO,?_⟩
    rw [hS.closure_interior_eq_closure_of_nonempty_interior hInt]
    exact subset_closure hq
  have h' := ((hC q ⟨hq,hqO⟩).mono (inter_subset_inter_left O interior_subset)).mem_closure hQ hId
  rwa [isClosed_diagonal.closure_eq] at h'
end CannasHarness.Chapter28ActualRelativeSeamCocycleDerivation
