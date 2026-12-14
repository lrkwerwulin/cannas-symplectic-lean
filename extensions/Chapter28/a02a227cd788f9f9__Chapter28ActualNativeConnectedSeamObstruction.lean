import CannasHarness.Chapter28ActualNativeTargetSupportedComposition
import Mathlib.Topology.Connected.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeConnectedSeamObstruction
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition

variable {G V F P:Type} [TopologicalSpace V] [T2Space V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
variable {b:G→P→P} {ν:P→V} {Λ:Form F P 2}
local notation "S" => ActualNativeTargetSupportedGauge b ν Λ

/-- A connected attained piece cannot be split across distinct
members of a finite disjoint compact support family. This is a
restriction on the isolated-support method, not an assertion that
the original connected image or a single orbit fiber is defective. -/
theorem actualNativeConnectedSeam_one_support
    (L:List S) (hL:L.Pairwise (fun B C↦Disjoint B.physicalSupport C.physicalSupport))
    (Z:Set V) (hZ:IsConnected Z) (hCov:∀v∈Z,∃B∈L,v∈B.physicalSupport) :
    ∃B∈L,Z⊆B.physicalSupport := by
  classical
  induction L with
  | nil =>
    obtain ⟨x,hx⟩ := hZ.nonempty
    obtain ⟨B,hB,_⟩ := hCov x hx
    exact (List.not_mem_nil hB).elim
  | cons B L ih =>
    obtain ⟨hH,hT⟩ := List.pairwise_cons.mp hL
    let U := B.physicalSupport
    let W := (actualTargetGaugeProduct L).physicalSupport
    have hUW : Disjoint U W := Set.disjoint_left.mpr fun x hxU hxW↦by
      obtain ⟨C,hC,hC'⟩ := (actualTargetGaugeProduct_mem_support L x).mp hxW
      exact Set.disjoint_left.mp (hH C hC) hxU hC'
    have hIn : Z⊆U∪W := by
      intro x hx
      obtain ⟨C,hC,hxC⟩ := hCov x hx
      rcases List.mem_cons.mp hC with rfl|hr
      · exact Or.inl hxC
      · exact Or.inr ((actualTargetGaugeProduct_mem_support L x).mpr ⟨C,hr,hxC⟩)
    by_cases hMeet :(Z∩U).Nonempty
    · refine ⟨B,List.mem_cons_self,?_⟩
      intro y hy
      by_contra hyU
      obtain ⟨x,hxZ,hxU⟩ := hMeet
      have hOU : IsOpen Uᶜ := B.compact_support.isClosed.isOpen_compl
      have hOW : IsOpen Wᶜ := (actualTargetGaugeProduct L).compact_support.isClosed.isOpen_compl
      have hZcov : Z⊆Uᶜ∪Wᶜ := by
        intro z _
        by_cases hz:z∈U
        · exact Or.inr (fun hh↦Set.disjoint_left.mp hUW hz hh)
        · exact Or.inl hz
      obtain ⟨z,hzZ,hzU,hzW⟩ := hZ.isPreconnected Uᶜ Wᶜ hOU hOW hZcov
        ⟨y,hy,hyU⟩ ⟨x,hxZ,fun hw↦Set.disjoint_left.mp hUW hxU hw⟩
      exact (hIn hzZ).elim hzU hzW
    · have ht : ∀x∈Z,∃C∈L,x∈C.physicalSupport := by
        intro x hx
        have hw : x∈W := (hIn hx).resolve_left (fun hu↦hMeet ⟨x,hx,hu⟩)
        exact (actualTargetGaugeProduct_mem_support L x).mp hw
      obtain ⟨C,hC,hCZ⟩ := ih hT ht
      exact ⟨C,List.mem_cons_of_mem _ hC,hCZ⟩

/-- When real points of a covered seam hit both isolated supports,
the attained seam really is disconnected. Compactness of the
physical supports is used, not any assumption about the number of
points in an original orbit fiber. -/
theorem actualNativeTwoDistinctSupports_seam_not_connected
    (B C:S) (hD:Disjoint B.physicalSupport C.physicalSupport) (Z:Set V)
    (hCov:Z⊆B.physicalSupport∪C.physicalSupport)
    (hB:(Z∩B.physicalSupport).Nonempty) (hC:(Z∩C.physicalSupport).Nonempty) :
    ¬IsConnected Z := by
  intro hZ
  have hp : [B,C].Pairwise (fun D E↦Disjoint D.physicalSupport E.physicalSupport) := by
    simp [hD]
  have hc : ∀v∈Z,∃A∈[B,C],v∈A.physicalSupport := by
    intro v hv
    rcases hCov hv with hb|hc
    · exact ⟨B,by simp,hb⟩
    · exact ⟨C,by simp,hc⟩
  obtain ⟨A,hA,hs⟩ := actualNativeConnectedSeam_one_support [B,C] hp Z hZ hc
  rcases List.mem_cons.mp hA with rfl|hA
  · obtain ⟨y,hy,hcy⟩ := hC
    exact Set.disjoint_left.mp hD (hs hy) hcy
  · obtain rfl : A=C := List.mem_singleton.mp hA
    obtain ⟨y,hy,hby⟩ := hB
    exact Set.disjoint_left.mp hD hby (hs hy)

#print axioms actualNativeConnectedSeam_one_support
#print axioms actualNativeTwoDistinctSupports_seam_not_connected
end CannasHarness.Chapter28ActualNativeConnectedSeamObstruction
