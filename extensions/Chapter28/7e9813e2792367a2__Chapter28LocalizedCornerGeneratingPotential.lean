import CannasHarness.Chapter28ActualGeneratedGaugeSymplectic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace CannasHarness.Chapter28LocalizedCornerGeneratingPotential
open CannasHarness.Chapter28ActualBookPolarDerivative
open CannasHarness.Chapter28ActualRegularBookShearTransfer
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28CornerNativeRadialData
open CannasHarness.Chapter28ActualCornerGeneratingFunction

variable {ι : Type}
local notation "V" => (ι→ℝ)
local notation "C" => (ι→ℂ)

/-- A fixed unit anchor has genuine log coordinates for the purposes
of a constant gauge shift; no smoothly varying branch is needed. -/
def fixedBookPhaseAngles (a : C) : V := fun i↦Complex.arg (a i)/(2*Real.pi)

theorem fixedBookPhaseAngles_factor (a : C) (i : ι) (ha : ‖a i‖=1) :
    bookPolarAngularFactor (fixedBookPhaseAngles a i)=a i := by
  have h : 2*Real.pi*(Complex.arg (a i)/(2*Real.pi))=Complex.arg (a i) := by
    have hn : 2*Real.pi≠0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    field_simp
  change bookPolarAngularFactor (Complex.arg (a i)/(2*Real.pi))=a i
  rw [bookPolarAngularFactor,h,Circle.coe_exp]
  simpa only [ha,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I (a i)

theorem bookPolarScalar_anchor_absorbed (a : C) (i : ι) (ha : ‖a i‖=1) (x u R : ℝ) :
    bookPolarScalar 1 (x+(u+fixedBookPhaseAngles a i),R)=bookPolarScalar (a i) (x+u,R) := by
  rw [←add_assoc,bookPolarScalar_add_angle,one_mul,fixedBookPhaseAngles_factor a i ha]
  unfold bookPolarScalar
  rw [one_mul]

variable [Fintype ι]

/-- Actual compactly localized real generating function, with the
original phase anchor absorbed in a linear summand. -/
def localizedCornerPotential (c : V) (χ : ContDiffBump c) (φ : V→ℝ) (a : C) (q : V) : ℝ :=
  χ q*(φ q+cornerCovector (fixedBookPhaseAngles a) q)

theorem localizedCornerPotential_eventually_zero (c : V) (χ : ContDiffBump c) (φ : V→ℝ) (a : C)
    (q : V) (hq : q∉closedBall c χ.rOut) :
    localizedCornerPotential c χ φ a =ᶠ[𝓝 q] (0 : V→ℝ) := by
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hq] with p hp
  have h : χ.rOut≤dist p c := le_of_lt (lt_of_not_ge hp)
  rw [localizedCornerPotential,χ.zero_of_le_dist h,zero_mul]
  rfl

/-- The extension works by actual local equality off the cutoff support;
no smooth extension of the original corner function is assumed. -/
theorem localizedCornerPotential_contDiffOn (c : V) (χ : ContDiffBump c) (φ : V→ℝ) (a : C)
    (D : Set V) (e : ℝ) (hOut : χ.rOut<e) (hφ : ContDiffOn ℝ ∞ φ (D∩ball c e)) :
    ContDiffOn ℝ ∞ (localizedCornerPotential c χ φ a) D := by
  have hA : ContDiff ℝ ∞ (fun q : V ↦ cornerCovector (fixedBookPhaseAngles a) q) :=
    (cornerCovector (fixedBookPhaseAngles a)).contDiff
  intro q hq
  by_cases hqB : q∈ball c e
  · have he : ContDiffWithinAt ℝ ∞ (localizedCornerPotential c χ φ a) (D∩ball c e) q :=
      χ.contDiff.contDiffWithinAt.mul ((hφ q ⟨hq,hqB⟩).add hA.contDiffWithinAt)
    exact (contDiffWithinAt_inter (isOpen_ball.mem_nhds hqB)).mp he
  · have ho : q∉closedBall c χ.rOut :=
      fun hn ↦ hqB ((mem_closedBall.mp hn).trans_lt hOut)
    have he := (localizedCornerPotential_eventually_zero c χ φ a q ho).filter_mono
      (nhdsWithin_le_nhds : 𝓝[D] q≤𝓝 q)
    have hConst : ContDiffWithinAt ℝ ∞ (0:V→ℝ) D q := contDiffWithinAt_const
    exact hConst.congr_of_eventuallyEq_of_mem he hq

variable [DecidableEq ι]

/-- On the actual inner relative ball the true within-gradient
matches the original lifted phase plus the constant anchor angle. -/
theorem localizedCornerPotential_gradient_inner (c : V) (χ : ContDiffBump c) (φ : V→ℝ) (a : C)
    (D : Set V) (e : ℝ) (hOut : χ.rOut<e) (hD : UniqueDiffOn ℝ D)
    (hφ : ContDiffOn ℝ ∞ φ (D∩ball c e)) (q : V) (hq : q∈D) (hIn : q∈ball c χ.rIn) :
    cornerWithinGradient (localizedCornerPotential c χ φ a) D q =
      cornerWithinGradient φ (D∩ball c e) q+fixedBookPhaseAngles a := by
  let L := cornerCovector (fixedBookPhaseAngles a)
  have hqB : q∈ball c e := (mem_ball.mp hIn).trans (χ.rIn_lt_rOut.trans hOut)
  have he : localizedCornerPotential c χ φ a =ᶠ[𝓝[D] q] (fun x↦φ x+L x) := by
    have he₀ := χ.eventuallyEq_one_of_mem_ball hIn
    filter_upwards [he₀.filter_mono nhdsWithin_le_nhds] with p hp
    unfold localizedCornerPotential
    rw [show χ p=1 from hp,one_mul]
  have hn := isOpen_ball.mem_nhds hqB
  have hφD : DifferentiableWithinAt ℝ φ D q :=
    ((contDiffWithinAt_inter hn).mp (hφ q ⟨hq,hqB⟩)).differentiableWithinAt (by simp)
  have hAdd := (hφD.hasFDerivWithinAt).add L.hasFDerivAt.hasFDerivWithinAt
  have hE := he.fderivWithin_eq_of_mem (𝕜:=ℝ) hq
  have hF := hAdd.fderivWithin (hD q hq)
  change fderivWithin ℝ (fun x : V↦φ x+L x) D q=fderivWithin ℝ φ D q+L at hF
  have hf : fderivWithin ℝ φ (D∩ball c e) q=fderivWithin ℝ φ D q :=
    fderivWithin_inter hn
  funext i
  change fderivWithin ℝ (localizedCornerPotential c χ φ a) D q (Pi.single i (1:ℝ))=
    fderivWithin ℝ φ (D∩ball c e) q (Pi.single i (1:ℝ))+fixedBookPhaseAngles a i
  rw [hE,hF,hf,add_apply]
  change _+cornerCovector (fixedBookPhaseAngles a) (Pi.single i (1:ℝ))=_
  rw [cornerCovector_single]

/-- Outside the actual closed support ball the true gradient vanishes. -/
theorem localizedCornerPotential_gradient_outside (c : V) (χ : ContDiffBump c) (φ : V→ℝ) (a : C)
    (D : Set V) (q : V) (hq : q∈D) (hOut : q∉closedBall c χ.rOut) :
    cornerWithinGradient (localizedCornerPotential c χ φ a) D q=0 := by
  have h := (localizedCornerPotential_eventually_zero c χ φ a q hOut).filter_mono
    (nhdsWithin_le_nhds : 𝓝[D] q≤𝓝 q)
  funext i
  change fderivWithin ℝ (localizedCornerPotential c χ φ a) D q (Pi.single i (1:ℝ))=0
  rw [h.fderivWithin_eq_of_mem hq,fderivWithin_zero]
  rfl
end CannasHarness.Chapter28LocalizedCornerGeneratingPotential
