import CannasHarness.Chapter30MarkedActualClockDifferentialC1

/-! Genuine C² of the already constructed joint solution Γ. The
closed-clock conclusion is within its true domain. A fixed clock
slice at either endpoint can still have an unrestricted initial
point C² statement on an open entry. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 360000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "J" => (Ioo (0 : ℝ) 1)
local notation "Box(" c "," r ")" => (Set.prod (Metric.closedBall c (r/2)) I)

theorem MarkedSpatialSmallWindow.selected_clock_contDiffOn_two
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) :
    ContDiffOn ℝ 2 (markedSelectedClockEvaluation F) Box(c,r) := by
  have hD := W.selected_clock_differential_contDiffOn_one
  intro z hz
  change ContDiffWithinAt ℝ (1+1) (markedSelectedClockEvaluation F) Box(c,r) z
  rw [contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp),insert_eq_of_mem hz]
  exact ⟨_,self_mem_nhdsWithin,by simp,markedSelectedClockDifferential F,
    fun _ hy => W.selected_clock_hasFDerivWithinAt hy,hD z hz⟩

theorem MarkedSpatialSmallWindow.selected_fixed_clock_contDiffOn_two
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ 2 (fun p => markedPicardLimit F p t) (Metric.closedBall c (r/2)) := by
  let j : X → X × ℝ := fun p => (p,t)
  have hj : ContDiff ℝ 2 j := contDiff_id.prodMk contDiff_const
  have hjD : MapsTo j (Metric.closedBall c (r/2)) Box(c,r) := fun _ hp => ⟨hp,ht⟩
  exact W.selected_clock_contDiffOn_two.comp hj.contDiffOn hjD

structure MarkedSelectedClosedClockC2 (F : X × ℝ → X) (S : Set X) : Prop where
  withinClosedClock : ContDiffOn ℝ 2 (markedSelectedClockEvaluation F) (S ×ˢ I)
  openClock : ∀ z ∈ S ×ˢ J, ContDiffAt ℝ 2 (markedSelectedClockEvaluation F) z
  fixedClock : ∀ t ∈ I, ∀ p ∈ S, ContDiffAt ℝ 2 (fun q => markedPicardLimit F q t) p

theorem MarkedSpatialSmallWindow.selected_closed_clock_C2_on_open_entry
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} {S : Set X}
    (W : MarkedSpatialSmallWindow F D c r) (hS : IsOpen S) (hB : S ⊆ Metric.closedBall c (r/2)) :
    MarkedSelectedClosedClockC2 F S := by
  have hSI : S ×ˢ I ⊆ Box(c,r) := Set.prod_mono hB Subset.rfl
  have hSJ : S ×ˢ J ⊆ S ×ˢ I := Set.prod_mono Subset.rfl Ioo_subset_Icc_self
  have hC : ContDiffOn ℝ 2 (markedSelectedClockEvaluation F) (S ×ˢ I) :=
    W.selected_clock_contDiffOn_two.mono hSI
  refine ⟨hC,?_,?_⟩
  · intro z hz
    have hN : S ×ˢ J ∈ 𝓝 z := (hS.prod isOpen_Ioo).mem_nhds hz
    exact (hC z (hSJ hz)).contDiffAt (mem_of_superset hN hSJ)
  · intro t ht p hp
    have hT : ContDiffOn ℝ 2 (fun q => markedPicardLimit F q t) S :=
      (W.selected_fixed_clock_contDiffOn_two ht).mono hB
    exact (hT p hp).contDiffAt (hS.mem_nhds hp)

end Cannas.ActualCoisotropicAffine
