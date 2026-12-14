import CannasHarness.Chapter30MarkedActualVariationalShift

/-! Induction in the order of regularity for the actual nonlinear Γ.
Once Γ is Cⁿ, its clock velocity and actual variational coefficient are
Cⁿ; the genuine forced solution makes P Cⁿ as well, so the old exact
joint derivative of Γ is Cⁿ. No regularity is inferred by taking limits
of merely smooth finite Picard iterates. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option maxHeartbeats 640000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "J" => (Ioo (0 : ℝ) 1)
local notation "T(" S ")" => (S ×ˢ I)
local notation "EndX" => (X →L[ℝ] X)
local notation "IdX" => (ContinuousLinearMap.id ℝ X)

theorem MarkedSpatialSmallWindow.selected_variation_contDiffOn_nat_of_coefficient
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} {S : Set X}
    (W : MarkedSpatialSmallWindow F D c r) (hS : IsOpen S) (hB : S ⊆ Metric.closedBall c (r/2))
    (n : ℕ) (hA : ContDiffOn ℝ (n:ℕ∞ω) (markedSelectedClockCoefficient F) (T(S))) :
    ContDiffOn ℝ (n:ℕ∞ω) (fun z : X × ℝ => markedSelectedVariationalOperator F z.1 z.2) (T(S)) := by
  have hLift : ContDiff ℝ (n:ℕ∞ω)
      (markedParametricForcedCoefficientLift (P := X) (Y := X) : EndX → (EndX →L[ℝ] EndX)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := EndX) (F := (EndX →L[ℝ] EndX)) (n := (n:ℕ∞ω))
      (markedParametricForcedCoefficientLift (P := X) (Y := X))
  have hL : ContDiffOn ℝ (n:ℕ∞ω) (markedSelectedShiftCoefficient F) (T(S)) :=
    hLift.comp_contDiffOn hA
  have hU := marked_parametric_forced_linear_contDiffOn_nat hS n hL hA (W.selected_shift_data hB).small
  refine (hU.add (contDiffOn_const (c := IdX))).congr ?_
  intro z hz
  change markedSelectedVariationalOperator F z.1 z.2 =
    markedParametricForcedLinearSolution (markedSelectedShiftCoefficient F) (markedSelectedClockCoefficient F) z+IdX
  rw [← W.selected_variation_sub_id_eq_actual_forced hB hz,sub_add_cancel]

theorem MarkedSpatialSmallWindow.selected_clock_contDiffOn_nat_on_open_entry
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} {S : Set X}
    (W : MarkedSpatialSmallWindow F D c r) (hS : IsOpen S) (hB : S ⊆ Metric.closedBall c (r/2))
    (n : ℕ) : ContDiffOn ℝ (n:ℕ∞ω) (markedSelectedClockEvaluation F) (T(S)) := by
  have hSub : T(S) ⊆ Metric.closedBall c (r/2) ×ˢ I := Set.prod_mono hB Subset.rfl
  have hU := hS.uniqueDiffOn.prod uniqueDiffOn_Icc_zero_one
  induction n with
  | zero =>
    exact contDiffOn_zero.2 (W.selected_clock_contDiffOn_one.continuousOn.mono hSub)
  | succ n ih =>
    let k : X × ℝ → X × ℝ := fun z => (markedSelectedClockEvaluation F z,z.2)
    have hk : ContDiffOn ℝ (n:ℕ∞ω) k (T(S)) := ih.prodMk contDiff_snd.contDiffOn
    have hMap : MapsTo k (T(S)) D := fun _ hz =>
      W.picard.path_in_domain (W.picard.limit_path (hB hz.1)) hz.2
    have hA := W.selected_clock_coefficient_contDiffOn_of hB ih
    have hP := W.selected_variation_contDiffOn_nat_of_coefficient hS hB n hA
    have hV : ContDiffOn ℝ (n:ℕ∞ω) (markedSelectedClockVelocity F) (T(S)) :=
      (contDiffOn_infty.1 W.fieldSmooth n).comp hk hMap
    let B : X →L[ℝ] (X × ℝ →L[ℝ] X) :=
      ContinuousLinearMap.smulRightL ℝ (X × ℝ) X (ContinuousLinearMap.snd ℝ X ℝ)
    have hB' : ContDiff ℝ (n:ℕ∞ω) (B : X → (X × ℝ →L[ℝ] X)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X) (F := (X × ℝ →L[ℝ] X)) (n := (n:ℕ∞ω)) B
    have hD : ContDiffOn ℝ (n:ℕ∞ω) (markedSelectedClockDifferential F) (T(S)) :=
      (hP.clm_comp contDiffOn_const).add (hB'.comp_contDiffOn hV)
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU]
    exact ⟨by simp,markedSelectedClockDifferential F,hD,fun _ hz =>
      (W.selected_clock_hasFDerivWithinAt (hSub hz)).mono hSub⟩

theorem MarkedSpatialSmallWindow.selected_clock_contDiffOn_infty_on_open_entry
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} {S : Set X}
    (W : MarkedSpatialSmallWindow F D c r) (hS : IsOpen S) (hB : S ⊆ Metric.closedBall c (r/2)) :
    ContDiffOn ℝ ∞ (markedSelectedClockEvaluation F) (T(S)) :=
  contDiffOn_infty.2 (W.selected_clock_contDiffOn_nat_on_open_entry hS hB)

theorem MarkedSpatialSmallWindow.selected_clock_contDiffAt_interior
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} {S : Set X}
    (W : MarkedSpatialSmallWindow F D c r) (hS : IsOpen S) (hB : S ⊆ Metric.closedBall c (r/2))
    {z : X × ℝ} (hz : z ∈ S ×ˢ J) :
    ContDiffAt ℝ ∞ (markedSelectedClockEvaluation F) z := by
  have hInc : S ×ˢ J ⊆ T(S) := Set.prod_mono Subset.rfl Ioo_subset_Icc_self
  have h : ContDiffOn ℝ ∞ (markedSelectedClockEvaluation F) (S ×ˢ J) :=
    (W.selected_clock_contDiffOn_infty_on_open_entry hS hB).mono hInc
  exact (h z hz).contDiffAt ((hS.prod isOpen_Ioo).mem_nhds hz)

theorem MarkedSpatialSmallWindow.selected_fixed_clock_contDiffOn_infty
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} {S : Set X}
    (W : MarkedSpatialSmallWindow F D c r) (hS : IsOpen S) (hB : S ⊆ Metric.closedBall c (r/2))
    {t : ℝ} (ht : t ∈ I) :
    ContDiffOn ℝ ∞ (fun p => markedPicardLimit F p t) S := by
  have hK : ContDiff ℝ ∞ (fun p : X => (p,t)) := contDiff_id.prodMk contDiff_const
  exact (W.selected_clock_contDiffOn_infty_on_open_entry hS hB).comp
    hK.contDiffOn (fun _ hp => ⟨hp,ht⟩)

theorem MarkedSpatialSmallWindow.selected_fixed_clock_contDiffAt_infty
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c : X} {r : ℝ} {S : Set X}
    (W : MarkedSpatialSmallWindow F D c r) (hS : IsOpen S) (hB : S ⊆ Metric.closedBall c (r/2))
    {t : ℝ} (ht : t ∈ I) {p : X} (hp : p ∈ S) :
    ContDiffAt ℝ ∞ (fun q => markedPicardLimit F q t) p :=
  (W.selected_fixed_clock_contDiffOn_infty hS hB ht p hp).contDiffAt (hS.mem_nhds hp)

end Cannas.ActualCoisotropicAffine
