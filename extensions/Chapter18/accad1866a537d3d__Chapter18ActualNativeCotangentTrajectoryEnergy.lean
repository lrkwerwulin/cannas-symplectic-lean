import CannasHarness.Chapter18ActualNativeCotangentTrajectoryTimeShift
import Mathlib.Analysis.Calculus.MeanValue

/-! Cannas §18.1: actual energy conservation on the genuine native
marked time source. The directional derivative is zero for the
actual global scalar and the actual lifted field. Constancy across
two times is concluded only in a connected part of that source. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch18ActualCotangentLift

open CannasHarness.Chapter20NativeCotangentExtChartOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "AT" => ActualNativeBaseClockAtlas E M

theorem nativeCotangentClockHamiltonian_derivative_along_lift_zero
    (A : AT) (Z : ActualNativeClockZero A) (z : CR) :
    mfderiv IC IR (nativeCotangentClockHamiltonian A) z
      (nativeCotangentClockLiftVector A z) = 0 := by
  have hz : z.proj ∈ (chartAt E z.proj).source := mem_chart_source E z.proj
  have h := nativeCotangentClockLiftVector_signed_chart_pairing A Z z.proj z hz
    (nativeCotangentClockLiftVector A z)
  simpa only [bookCanonical,sub_self] using h.symm

/-- True derivative of the actual energy composed with any genuine
representative at an admitted time. This is a differential result,
not an assumed invariant of the base clock. -/
theorem nativeCotangentFittedTimeGerm_energy_hasDerivAt_zero
    (A : AT) (Z : ActualNativeClockZero A) (hA : NativeCoveredBaseClockLaw A)
    (z : CR) (s : nativeCotangentFittedTimeSource A z) {p : ℝ → CR}
    (hp : IsNativeCotangentFittedTimeGerm A z s.val p) :
    HasDerivAt (nativeCotangentClockHamiltonian A ∘ p) 0 s.val := by
  let H := nativeCotangentClockHamiltonian A
  have hV := nativeCotangentFittedTimeGerm_velocity A Z hA z s hp
  have hpD : MDifferentiableAt IR IC p s.val := hV.2.1.mdifferentiableAt (by simp)
  have hHD : MDifferentiableAt IC IR H (p s.val) :=
    (nativeCotangentClockHamiltonian_smooth A Z (p s.val)).mdifferentiableAt (by simp)
  have h1 : (mfderiv IR IC p s.val (1 : ℝ) : Phase E) = nativeCotangentClockLiftVector A (p s.val) :=
    hV.2.2.trans (congrArg (fun w : CR => (nativeCotangentClockLiftVector A w : Phase E)) hV.1.symm)
  have hF : (mfderiv IR IR (H ∘ p) s.val : ℝ →L[ℝ] ℝ) = fderiv ℝ (H ∘ p) s.val :=
    mfderiv_eq_fderiv
  have hEq : deriv (H ∘ p) s.val = 0 := by
    calc
      _ = mfderiv IR IR (H ∘ p) s.val (1 : ℝ) :=
        (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hF).symm
      _ = mfderiv IC IR H (p s.val) (mfderiv IR IC p s.val (1 : ℝ)) :=
        congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (mfderiv_comp s.val hHD hpD)
      _ = _ := (congrArg (fun v : Phase E => mfderiv IC IR H (p s.val) v) h1).trans
        (nativeCotangentClockHamiltonian_derivative_along_lift_zero A Z (p s.val))
  exact (hHD.comp s.val hpD).differentiableAt.hasDerivAt.congr_deriv hEq

theorem nativeCotangentFittedTimeGerm_energy_locally_equal
    (A : AT) (Z : ActualNativeClockZero A) (hA : NativeCoveredBaseClockLaw A)
    (z : CR) (s : nativeCotangentFittedTimeSource A z) {p : ℝ → CR}
    (hp : IsNativeCotangentFittedTimeGerm A z s.val p) :
    ∀ᶠ t in 𝓝 s.val,
      nativeCotangentClockHamiltonian A (p t) = nativeCotangentClockHamiltonian A (p s.val) := by
  let f := nativeCotangentClockHamiltonian A ∘ p
  let S := {t : ℝ | ∃ u : nativeCotangentFittedTimeSource A z,
    u.val = t ∧ p t = nativeCotangentFittedTimePath A z u}
  have hS : S ∈ 𝓝 s.val := hp
  obtain ⟨ε,hε,hSB⟩ := Metric.mem_nhds_iff.mp hS
  let B := Metric.ball s.val ε
  have hB : IsOpen B := Metric.isOpen_ball
  have hsB : s.val ∈ B := Metric.mem_ball_self hε
  have hAll : ∀ t ∈ B, HasDerivAt f 0 t := by
    intro t ht
    obtain ⟨u,hu,_⟩ := hSB ht
    have hG : IsNativeCotangentFittedTimeGerm A z u.val p := by
      change S ∈ 𝓝 u.val
      rw [hu]
      exact Filter.mem_of_superset (hB.mem_nhds ht) hSB
    rw [← hu]
    exact nativeCotangentFittedTimeGerm_energy_hasDerivAt_zero A Z hA z u hG
  have hf : DifferentiableOn ℝ f B := fun t ht => (hAll t ht).differentiableAt.differentiableWithinAt
  have hDer : B.EqOn (deriv f) 0 := fun t ht => (hAll t ht).deriv
  have hPre : IsPreconnected B := (convex_ball s.val ε).isPreconnected
  filter_upwards [hB.mem_nhds hsB] with t ht
  exact hB.is_const_of_deriv_eq_zero hPre hf hDer ht hsB

def nativeCotangentFittedEnergy (A : AT) (z : CR)
    (t : nativeCotangentFittedTimeSource A z) : ℝ :=
  nativeCotangentClockHamiltonian A (nativeCotangentFittedTimePath A z t)

/-- Local constancy holds for the actual energy on the original open
time subtype, without extending a curve across any missing times. -/
theorem nativeCotangentFittedEnergy_locally_constant
    (A : AT) (Z : ActualNativeClockZero A) (hA : NativeCoveredBaseClockLaw A) (z : CR) :
    IsLocallyConstant (nativeCotangentFittedEnergy A z) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro s
  obtain ⟨p,hp⟩ := nativeCotangentFittedTimeGerm_exists A z s
  have hP := nativeCotangentFittedTimeGerm_subtype_agrees A z s hp
  have hS := nativeCotangentFittedTimeGerm_value A z s hp
  have hE := nativeCotangentFittedTimeGerm_energy_locally_equal A Z hA z s hp
  have hC : ContinuousAt (fun t : nativeCotangentFittedTimeSource A z => t.val) s :=
    continuous_subtype_val.continuousAt
  filter_upwards [hP,hC.tendsto.eventually hE] with t ht hEt
  change nativeCotangentClockHamiltonian A (nativeCotangentFittedTimePath A z t) =
    nativeCotangentClockHamiltonian A (nativeCotangentFittedTimePath A z s)
  rw [ht,← hS]
  exact hEt

/-- All times of the preconnected set must belong to the genuine
covered source. This applies to closed, open or half-open intervals
without treating two separate covered components as one interval. -/
theorem nativeCotangentFittedEnergy_constant_on_preconnected
    (A : AT) (Z : ActualNativeClockZero A) (hA : NativeCoveredBaseClockLaw A) (z : CR)
    {J : Set ℝ} (hJ : IsPreconnected J)
    (hU : J ⊆ (nativeCotangentFittedTimeSource A z : Set ℝ))
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    nativeCotangentFittedEnergy A z ⟨s,hU hs⟩ =
      nativeCotangentFittedEnergy A z ⟨t,hU ht⟩ := by
  let D := nativeCotangentFittedTimeSource A z
  let j : D → ℝ := Subtype.val
  have hI : Topology.IsInducing j := Topology.IsInducing.subtypeVal
  have hR : J ⊆ range j := fun u hu => ⟨⟨u,hU hu⟩,rfl⟩
  have hIm : j '' (j ⁻¹' J) = J := image_preimage_eq_of_subset hR
  have hP : IsPreconnected (j ⁻¹' J) := hI.isPreconnected_image.mp (hIm.symm ▸ hJ)
  exact (nativeCotangentFittedEnergy_locally_constant A Z hA z).apply_eq_of_isPreconnected hP
    (show j ⟨s,hU hs⟩ ∈ J from hs) (show j ⟨t,hU ht⟩ ∈ J from ht)

theorem nativeCotangentFittedEnergy_eq_initial_of_preconnected_contains_zero
    (A : AT) (Z : ActualNativeClockZero A) (hA : NativeCoveredBaseClockLaw A) (z : CR)
    {J : Set ℝ} (hJ : IsPreconnected J)
    (hU : J ⊆ (nativeCotangentFittedTimeSource A z : Set ℝ))
    (h₀ : (0 : ℝ) ∈ J) {t : ℝ} (ht : t ∈ J) :
    nativeCotangentFittedEnergy A z ⟨t,hU ht⟩ = nativeCotangentClockHamiltonian A z :=
  (nativeCotangentFittedEnergy_constant_on_preconnected A Z hA z hJ hU ht h₀).trans
    (congrArg (nativeCotangentClockHamiltonian A) (nativeCotangentFittedTimePath_at_zero A Z z))

#print axioms nativeCotangentClockHamiltonian_derivative_along_lift_zero
#print axioms nativeCotangentFittedTimeGerm_energy_hasDerivAt_zero
#print axioms nativeCotangentFittedTimeGerm_energy_locally_equal
#print axioms nativeCotangentFittedEnergy_locally_constant
#print axioms nativeCotangentFittedEnergy_constant_on_preconnected
#print axioms nativeCotangentFittedEnergy_eq_initial_of_preconnected_contains_zero
end CannasHarness.Smooth.Ch18ActualCotangentLift
