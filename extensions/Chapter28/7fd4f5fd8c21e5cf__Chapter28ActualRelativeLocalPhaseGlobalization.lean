import CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
import Mathlib.Analysis.Convex.Topology
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualRelativeLocalPhaseGlobalization
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge

variable {K N : Type} [Fintype K] [MulAction (K→Circle) N]
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)

/-- A true local relative phase for the same actual original map,
with its original target moment map and action. -/
structure ActualRelativeLocalPhase
    (ν : N→V) (f : N→N) (S O : Set V) (q : V) where
  openSet : Set V
  isOpen_set : IsOpen openSet
  center_mem : q∈openSet
  subset_overlap : openSet⊆O
  phase : V→T
  phase_smooth : ∀ k,ContDiffOn ℝ ∞ (fun x=>(phase x k:ℂ)) (S∩openSet)
  represents : ∀ y,ν y∈openSet→f y=phase (ν y)•y

/-- Any two true smooth relative representatives agree at every wall
on their common domain. Existence and freeness are used only at the
interior values of the original moment map. -/
theorem actualRelativeLocalPhases_agree
    (ν : N→V) (f : N→N) (S O : Set V) (hS : Convex ℝ S) (hInt : (interior S).Nonempty)
    (hOnto : ∀q∈interior S∩O,∃y,ν y=q)
    (hFree : ∀y,ν y∈interior S→Injective (fun t : T↦t•y))
    (q₁ q₂ : V) (a : ActualRelativeLocalPhase ν f S O q₁) (b : ActualRelativeLocalPhase ν f S O q₂) :
    EqOn a.phase b.phase (S∩(a.openSet∩b.openSet)) := by
  intro x hx
  let U := a.openSet∩b.openSet
  let F := fun z↦(a.phase z,b.phase z)
  have hU : IsOpen U := a.isOpen_set.inter b.isOpen_set
  have hA : ContinuousOn a.phase (S∩U) :=
    (actualRelativeCircleProductPhase_continuousOn a.phase (S∩a.openSet) a.phase_smooth).mono
      (fun _ hz↦⟨hz.1,hz.2.1⟩)
  have hB : ContinuousOn b.phase (S∩U) :=
    (actualRelativeCircleProductPhase_continuousOn b.phase (S∩b.openSet) b.phase_smooth).mono
      (fun _ hz↦⟨hz.1,hz.2.2⟩)
  have hC : ContinuousOn F (S∩U) := hA.prodMk hB
  have hD : MapsTo F (interior S∩U) (diagonal T) := by
    intro z hz
    obtain ⟨y,rfl⟩ := hOnto z ⟨hz.1,a.subset_overlap hz.2.1⟩
    exact hFree y hz.1 ((a.represents y hz.2.1).symm.trans (b.represents y hz.2.2))
  have hCl : x∈closure (interior S∩U) := by
    rw [inter_comm]
    apply hU.inter_closure
    refine ⟨hx.2,?_⟩
    rw [hS.closure_interior_eq_closure_of_nonempty_interior hInt]
    exact subset_closure hx.1
  have he := ((hC x hx).mono (inter_subset_inter_left U interior_subset)).mem_closure hCl hD
  rwa [isClosed_diagonal.closure_eq] at he

/-- Local actual relative phase representations glue on the entire
original overlap, with relative native smoothness and exact equality
of the original gauge map. No finite choice of origin or branch. -/
theorem exists_actualRelativePhase_on_entireOverlap
    (ν : N→V) (f : N→N) (S O : Set V) (hS : Convex ℝ S) (hInt : (interior S).Nonempty)
    (hOnto : ∀q∈interior S∩O,∃y,ν y=q)
    (hFree : ∀y,ν y∈interior S→Injective (fun t : T↦t•y))
    (hNS : ∀ y,ν y∈S)
    (hLoc : ∀q∈S∩O,Nonempty (ActualRelativeLocalPhase ν f S O q)) :
    ∃ a : V→T,
      (∀ k,ContDiffOn ℝ ∞ (fun x=>(a x k:ℂ)) (S∩O)) ∧
      (∀ y,ν y∈O→f y=a (ν y)•y) := by
  classical
  let P (q : V) (hq : q∈S∩O) := Classical.choice (hLoc q hq)
  let a : V→T := fun q↦if hq:q∈S∩O then (P q hq).phase q else 1
  refine ⟨a,?_,?_⟩
  · intro k q hq
    let A := P q hq
    have hC : ContDiffWithinAt ℝ ∞ (fun z=>(A.phase z k:ℂ)) ((S∩O)∩A.openSet) q :=
      (A.phase_smooth k q ⟨hq.1,A.center_mem⟩).mono (fun _ hz↦⟨hz.1.1,hz.2⟩)
    apply ((contDiffWithinAt_inter (A.isOpen_set.mem_nhds A.center_mem)).mp hC).congr_of_eventuallyEq_of_mem
      _ hq
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (A.isOpen_set.mem_nhds A.center_mem)] with z hz hA
    have he := actualRelativeLocalPhases_agree ν f S O hS hInt hOnto hFree z q (P z hz) A
      ⟨hz.1,(P z hz).center_mem,hA⟩
    exact congrArg (fun t : T=>(t k:ℂ)) ((dif_pos hz).trans he)
  · intro y hy
    have hz : ν y∈S∩O := ⟨hNS y,hy⟩
    have he : a (ν y)=(P (ν y) hz).phase (ν y) := dif_pos hz
    rw [he]
    exact (P (ν y) hz).represents y (P (ν y) hz).center_mem
end CannasHarness.Chapter28ActualRelativeLocalPhaseGlobalization
