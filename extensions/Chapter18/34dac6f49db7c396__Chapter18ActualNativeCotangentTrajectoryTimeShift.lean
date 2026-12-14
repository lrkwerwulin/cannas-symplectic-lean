import CannasHarness.Chapter18ActualNativeCotangentLiftVectorSection
import CannasHarness.Chapter18ActualNativeCotangentCoveredGroupLaw
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! Cannas §18.1: genuine trajectory at any covered time. A true
time shift uses just the intersection of the two required original
time sources. The shifted actual path is a zero-time representative
for the same fitted cotangent clock at the current covector. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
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

def IsNativeCotangentFittedTimeGerm (A : AT) (z : CR) (s : ℝ) (p : ℝ → CR) : Prop :=
  ∀ᶠ t in 𝓝 s, ∃ u : nativeCotangentFittedTimeSource A z,
    u.val = t ∧ p t = nativeCotangentFittedTimePath A z u

theorem nativeCotangentFittedTimeGerm_value (A : AT) (z : CR)
    (s : nativeCotangentFittedTimeSource A z) {p : ℝ → CR}
    (hp : IsNativeCotangentFittedTimeGerm A z s.val p) :
    p s.val = nativeCotangentFittedTimePath A z s := by
  have he : ∀ᶠ t in 𝓝 s.val, ∃ u : nativeCotangentFittedTimeSource A z,
      u.val = t ∧ p t = nativeCotangentFittedTimePath A z u := hp
  obtain ⟨u,hu,hp₀⟩ := he.self_of_nhds
  exact hp₀.trans (congrArg (nativeCotangentFittedTimePath A z) (Subtype.ext hu))

theorem nativeCotangentFittedTimeGerm_exists (A : AT) (z : CR)
    (s : nativeCotangentFittedTimeSource A z) :
    ∃ p : ℝ → CR, IsNativeCotangentFittedTimeGerm A z s.val p := by
  let u : nativeCotangentCoveredClock A := ⟨(s.val,z),s.property⟩
  obtain ⟨a,ha⟩ := nativeCotangentCoveredClock_has_chart A u
  have ha' : (s.val,z) ∈ nativeClockChartDomain A a := ha
  have hC : Continuous (fun t : ℝ => (t,z)) := continuous_id.prodMk continuous_const
  refine ⟨nativeCotangentClockChartTimePath A a z,?_⟩
  filter_upwards [(hC.continuousAt (x := s.val)).tendsto.eventually
    ((nativeClockChartDomain_open A a).mem_nhds ha')] with t ht
  have ht' : (t,z) ∈ (nativeCotangentCoveredClock A : Set (ℝ × CR)) :=
    mem_iUnion.mpr ⟨a,ht⟩
  exact ⟨⟨t,ht'⟩,rfl,(nativeCotangentFittedClock_on_every_chart A a ⟨(t,z),ht'⟩ ht).symm⟩

theorem nativeCotangentFittedTimeGerm_subtype_agrees (A : AT) (z : CR)
    (s : nativeCotangentFittedTimeSource A z) {p : ℝ → CR}
    (hp : IsNativeCotangentFittedTimeGerm A z s.val p) :
    nativeCotangentFittedTimePath A z =ᶠ[𝓝 s] fun t => p t.val := by
  have hC : ContinuousAt (fun t : nativeCotangentFittedTimeSource A z => t.val) s :=
    continuous_subtype_val.continuousAt
  have hp' : ∀ᶠ t in 𝓝 s.val, ∃ u : nativeCotangentFittedTimeSource A z,
      u.val = t ∧ p t = nativeCotangentFittedTimePath A z u := hp
  filter_upwards [hC.tendsto.eventually hp'] with t ht
  obtain ⟨u,hu,hpt⟩ := ht
  exact (congrArg (nativeCotangentFittedTimePath A z) (Subtype.ext hu.symm)).trans hpt.symm

/-- Exactly the two extra admissibility tests for shifting the true
time-s path to zero: r is a valid time at the current covector, and
r+s is a valid time at the original covector. The given s is already
in the original time source. -/
def nativeCotangentFittedShiftWindow (A : AT) (z : CR)
    (s : nativeCotangentFittedTimeSource A z) : Opens ℝ :=
  ⟨(nativeCotangentFittedTimeSource A (nativeCotangentFittedTimePath A z s) : Set ℝ) ∩
      (fun r : ℝ => r+s.val) ⁻¹' (nativeCotangentFittedTimeSource A z : Set ℝ),
    (nativeCotangentFittedTimeSource A (nativeCotangentFittedTimePath A z s)).isOpen.inter
      ((nativeCotangentFittedTimeSource A z).isOpen.preimage (continuous_id.add continuous_const))⟩

theorem nativeCotangentFittedShiftWindow_contains_zero (A : AT) (Z : ActualNativeClockZero A)
    (z : CR) (s : nativeCotangentFittedTimeSource A z) :
    (0 : ℝ) ∈ (nativeCotangentFittedShiftWindow A z s : Set ℝ) := by
  refine ⟨nativeCotangentFittedTimeSource_contains_zero A Z _,?_⟩
  change (0+s.val) ∈ (nativeCotangentFittedTimeSource A z : Set ℝ)
  simp only [zero_add]
  exact s.property

theorem nativeCotangentFittedTimePath_shift_on_window (A : AT) (hA : NativeCoveredBaseClockLaw A)
    (z : CR) (s : nativeCotangentFittedTimeSource A z) {r : ℝ}
    (hr : r ∈ (nativeCotangentFittedShiftWindow A z s : Set ℝ)) :
    nativeCotangentFittedTimePath A z ⟨r+s.val,hr.2⟩ =
      nativeCotangentFittedTimePath A (nativeCotangentFittedTimePath A z s) ⟨r,hr.1⟩ :=
  nativeCotangentFittedClock_add A hA s.val r z s.property hr.1 hr.2

/-- The actual admitted real time-shift of any true representative
germ at s is a representative of the fitted zero germ at the actual
current cotangent point. -/
theorem nativeCotangentFittedTimeGerm_shift_to_zero
    (A : AT) (Z : ActualNativeClockZero A) (hA : NativeCoveredBaseClockLaw A)
    (z : CR) (s : nativeCotangentFittedTimeSource A z) {p : ℝ → CR}
    (hp : IsNativeCotangentFittedTimeGerm A z s.val p) :
    IsNativeCotangentFittedTimeZeroGerm A (nativeCotangentFittedTimePath A z s)
      (fun r : ℝ => p (r+s.val)) := by
  have hW := (nativeCotangentFittedShiftWindow A z s).isOpen.mem_nhds
    (nativeCotangentFittedShiftWindow_contains_zero A Z z s)
  have hC : Continuous (fun r : ℝ => r+s.val) := continuous_id.add continuous_const
  have hT : Tendsto (fun r : ℝ => r+s.val) (𝓝 (0 : ℝ)) (𝓝 s.val) := by
    simpa only [zero_add] using (hC.continuousAt (x := 0)).tendsto
  have hp' : ∀ᶠ t in 𝓝 s.val, ∃ u : nativeCotangentFittedTimeSource A z,
      u.val = t ∧ p t = nativeCotangentFittedTimePath A z u := hp
  filter_upwards [hW,hT.eventually hp'] with r hr hpr
  obtain ⟨u,hu,hpU⟩ := hpr
  have hU : u = (⟨r+s.val,hr.2⟩ : nativeCotangentFittedTimeSource A z) := Subtype.ext hu
  refine ⟨⟨r,hr.1⟩,rfl,?_⟩
  exact hpU.trans ((congrArg (nativeCotangentFittedTimePath A z) hU).trans
    (nativeCotangentFittedTimePath_shift_on_window A hA z s hr))

/-- At every admitted marked time the actual derivative is the same
already constructed native lift field at the current covector. This
is derived from the exact shifted actual germ, not an independently
prescribed Hamilton trajectory. -/
theorem nativeCotangentFittedTimeGerm_velocity
    (A : AT) (Z : ActualNativeClockZero A) (hA : NativeCoveredBaseClockLaw A)
    (z : CR) (s : nativeCotangentFittedTimeSource A z) {p : ℝ → CR}
    (hp : IsNativeCotangentFittedTimeGerm A z s.val p) :
    p s.val = nativeCotangentFittedTimePath A z s ∧ ContMDiffAt IR IC ∞ p s.val ∧
      (mfderiv IR IC p s.val (1 : ℝ) : Phase E) =
        nativeCotangentClockLiftVector A (nativeCotangentFittedTimePath A z s) := by
  let q := fun r : ℝ => p (r+s.val)
  let d := fun t : ℝ => t-s.val
  let w := nativeCotangentFittedTimePath A z s
  have hQ : q 0 = w ∧ ContMDiffAt IR IC ∞ q 0 ∧
      (mfderiv IR IC q 0 (1 : ℝ) : Phase E) = nativeCotangentClockLiftVector A w :=
    nativeCotangentFittedTimeZeroGerm_velocity A Z w (nativeCotangentFittedTimeGerm_shift_to_zero A Z hA z s hp)
  have hd₀ : d s.val = 0 := sub_self s.val
  have hqS : ContMDiffAt IR IC ∞ q (d s.val) := by rw [hd₀]; exact hQ.2.1
  have hD : ContDiffAt ℝ ∞ d s.val := contDiffAt_id.sub contDiffAt_const
  have hE : q ∘ d = p := funext fun t => congrArg p (sub_add_cancel t s.val)
  have hS : ContMDiffAt IR IC ∞ (q ∘ d) s.val := hqS.comp s.val hD.contMDiffAt
  have hqAt : MDifferentiableAt IR IC q (d s.val) := hqS.mdifferentiableAt (by simp)
  have hdAt : MDifferentiableAt IR IR d s.val := hD.contMDiffAt.mdifferentiableAt (by simp)
  have hQm : (mfderiv IR IC q (d s.val) : ℝ →L[ℝ] Phase E) = mfderiv IR IC q 0 :=
    mfderiv_congr_point hd₀
  have hC : (mfderiv IR IC (q ∘ d) s.val : ℝ →L[ℝ] Phase E) =
      (mfderiv IR IC q 0).comp (mfderiv IR IR d s.val) :=
    (mfderiv_comp s.val hqAt hdAt).trans
      (congrArg (fun L : ℝ →L[ℝ] Phase E => L.comp (mfderiv IR IR d s.val)) hQm)
  have hdMap : (mfderiv IR IR d s.val : ℝ →L[ℝ] ℝ) = fderiv ℝ d s.val :=
    mfderiv_eq_fderiv
  have hder : HasDerivAt d 1 s.val := (hasDerivAt_id' s.val).sub_const s.val
  have hd₁ : mfderiv IR IR d s.val (1 : ℝ) = (1 : ℝ) :=
    (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hdMap).trans hder.deriv
  refine ⟨nativeCotangentFittedTimeGerm_value A z s hp, hE ▸ hS, ?_⟩
  calc
    _ = mfderiv IR IC (q ∘ d) s.val (1 : ℝ) := by rw [hE]
    _ = mfderiv IR IC q 0 (mfderiv IR IR d s.val (1 : ℝ)) :=
      congrArg (fun L : ℝ →L[ℝ] Phase E => L 1) hC
    _ = _ := (congrArg (fun v : ℝ => mfderiv IR IC q 0 v) hd₁).trans hQ.2.2

theorem nativeCotangentFittedTimePath_smooth_on_actual_source
    (A : AT) (Z : ActualNativeClockZero A) (hA : NativeCoveredBaseClockLaw A) (z : CR) :
    ContMDiff IR IC ∞ (nativeCotangentFittedTimePath A z) := by
  intro s
  obtain ⟨p,hp⟩ := nativeCotangentFittedTimeGerm_exists A z s
  have hC : ContMDiffAt IR IC ∞ (fun t : nativeCotangentFittedTimeSource A z => p t.val) s :=
    (contMDiffAt_subtype_iff (I := IR) (I' := IC) (U := nativeCotangentFittedTimeSource A z)
      (f := p) (x := s)).mpr (nativeCotangentFittedTimeGerm_velocity A Z hA z s hp).2.1
  exact hC.congr_of_eventuallyEq (nativeCotangentFittedTimeGerm_subtype_agrees A z s hp)

#print axioms nativeCotangentFittedTimeGerm_value
#print axioms nativeCotangentFittedTimeGerm_exists
#print axioms nativeCotangentFittedTimeGerm_subtype_agrees
#print axioms nativeCotangentFittedShiftWindow_contains_zero
#print axioms nativeCotangentFittedTimePath_shift_on_window
#print axioms nativeCotangentFittedTimeGerm_shift_to_zero
#print axioms nativeCotangentFittedTimeGerm_velocity
#print axioms nativeCotangentFittedTimePath_smooth_on_actual_source
end CannasHarness.Smooth.Ch18ActualCotangentLift
