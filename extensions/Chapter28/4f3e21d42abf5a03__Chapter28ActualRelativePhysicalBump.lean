import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open Set Function Filter Metric
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualRelativePhysicalBump

variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- One genuine ambient smooth bump, one smaller ordinary open ball,
and actual compact support wholly inside the original physical window. -/
theorem exists_actualRelativePhysicalBump [FiniteDimensional ℝ V]
    (W:Set V) (hW:IsOpen W) (q:V) (hq:q∈W) :
    ∃(χ:V→ℝ) (O:Set V),ContDiff ℝ ∞ χ ∧ IsOpen O ∧ q∈O ∧ O⊆W ∧
      IsCompact (tsupport χ) ∧ tsupport χ⊆W ∧ EqOn χ (fun _↦1) O := by
  obtain ⟨ε,he,hε⟩ := Metric.isOpen_iff.mp hW q hq
  let B : ContDiffBump q := ⟨ε/4,ε/2,by linarith,by linarith⟩
  let O := ball q B.rIn
  have hS : closedBall q B.rOut⊆W := by
    apply Subset.trans _ hε
    exact closedBall_subset_ball (by dsimp [B]; linarith)
  have hO : O⊆closedBall q B.rOut :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall B.rIn_lt_rOut.le)
  refine ⟨B,O,B.contDiff,isOpen_ball,mem_ball_self B.rIn_pos,hO.trans hS,?_,?_,?_⟩
  · rw [B.tsupport_eq]
    exact isCompact_closedBall _ _
  · rw [B.tsupport_eq]
    exact hS
  · exact fun _ hx↦B.one_of_mem_closedBall (ball_subset_closedBall hx)

/-- Localizing the scalar is genuinely smooth WITHIN the whole
physical image P. No derivative or extension outside the relative
corner on which the factor f is smooth is used. -/
theorem actualRelativePhysicalBump_contDiffOn
    (P Q W:Set V) (hW:IsOpen W) (hP: P∩W⊆Q) (χ f:V→ℝ)
    (hχ:ContDiff ℝ ∞ χ) (hS:tsupport χ⊆W) (hf:ContDiffOn ℝ ∞ f Q) :
    ContDiffOn ℝ ∞ (fun v↦χ v*f v) P := by
  intro v hv
  by_cases hw : v∈W
  · have hT : P∩W∈𝓝[P] v :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hw))
    exact ((hχ.contDiffWithinAt : ContDiffWithinAt ℝ ∞ χ (P∩W) v).mul
      ((hf v (hP ⟨hv,hw⟩)).mono hP)).mono_of_mem_nhdsWithin hT
  · have hv' : v∉tsupport χ := fun hs↦hw (hS hs)
    have hZ : ∀ᶠ u in 𝓝[P] v,u∈(tsupport χ)ᶜ :=
      mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hv')
    have he : (fun u↦χ u*f u)=ᶠ[𝓝[P] v](fun _↦(0:ℝ)) := hZ.mono fun u hu↦by
      change χ u*f u=0
      rw [image_eq_zero_of_notMem_tsupport hu,zero_mul]
    exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem he hv

/-- On the actual open plateau the WITHIN derivative on P is the
local derivative on Q, including the case of a boundary point. -/
theorem actualRelativePhysicalBump_hasFDerivWithinAt_plateau
    (P Q O:Set V) (hO:IsOpen O) (hPQ:P∩O⊆Q)
    (χ f:V→ℝ) (h1:EqOn χ (fun _↦1) O) (v:V) (hv:v∈P) (hvo:v∈O)
    (L:V→L[ℝ]ℝ) (hf:HasFDerivWithinAt f L Q v) :
    HasFDerivWithinAt (fun u↦χ u*f u) L P v := by
  have hs : P∩O∈𝓝[P] v :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hvo))
  have hF := hf.mono hPQ
  have he : EqOn (fun u↦χ u*f u) f (P∩O) := fun u hu↦by
    change χ u*f u=f u
    rw [h1 hu.2,one_mul]
  exact (hF.congr' he ⟨hv,hvo⟩).mono_of_mem_nhdsWithin hs

theorem actualRelativePhysicalBump_hasFDerivAt_off_support (χ f:V→ℝ) (v:V) (hv:v∉tsupport χ) :
    HasFDerivAt (fun u↦χ u*f u) (0:V→L[ℝ]ℝ) v := by
  have hZ : ∀ᶠ u in 𝓝 v,u∈(tsupport χ)ᶜ := isClosed_closure.isOpen_compl.mem_nhds hv
  have he : (fun u↦χ u*f u)=ᶠ[𝓝 v](fun _↦(0:ℝ)) := hZ.mono fun u hu↦by
    change χ u*f u=0
    rw [image_eq_zero_of_notMem_tsupport hu,zero_mul]
  exact (hasFDerivAt_const (0:ℝ) v).congr_of_eventuallyEq he

#print axioms exists_actualRelativePhysicalBump
#print axioms actualRelativePhysicalBump_contDiffOn
#print axioms actualRelativePhysicalBump_hasFDerivWithinAt_plateau
#print axioms actualRelativePhysicalBump_hasFDerivAt_off_support
end CannasHarness.Chapter28ActualRelativePhysicalBump
