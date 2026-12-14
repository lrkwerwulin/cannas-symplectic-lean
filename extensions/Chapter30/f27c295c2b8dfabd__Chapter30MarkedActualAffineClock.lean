import CannasHarness.Chapter30MarkedChosenEvaluationDerivative
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! True affine reparametrization of supplied nonautonomous
closed-clock solutions. The scale (b-a) acts on the actual
velocity; reversing the time argument alone is not an inverse
ODE. No solution is manufactured by this lemma. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "I" => (Icc (0:ℝ) 1)

def markedClockBetween (a b u : ℝ) : ℝ :=
  a+(b-a)*u

theorem markedClockBetween_zero (a b : ℝ) : markedClockBetween a b 0 = a := by
  simp [markedClockBetween]

theorem markedClockBetween_one (a b : ℝ) : markedClockBetween a b 1 = b := by
  unfold markedClockBetween
  ring

theorem markedClockBetween_hasDerivAt (a b u : ℝ) :
    HasDerivAt (markedClockBetween a b) (b-a) u := by
  change HasDerivAt (fun t : ℝ => a+(b-a)*t) (b-a) u
  exact (((hasDerivAt_id u).const_mul (b-a)).const_add a).congr_deriv (mul_one _)

theorem markedClockBetween_mapsTo {s : Set ℝ} (hs : Convex ℝ s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : MapsTo (markedClockBetween a b) I s := by
  have he : markedClockBetween a b = AffineMap.lineMap a b := by
    funext t
    rw [markedClockBetween,AffineMap.lineMap_apply_ring']
    ring
  rw [he]
  exact hs.mapsTo_lineMap ha hb

theorem markedClockBetween_comp (a b s t u : ℝ) :
    markedClockBetween a b (markedClockBetween s t u) =
      markedClockBetween (markedClockBetween a b s) (markedClockBetween a b t) u := by
  unfold markedClockBetween
  ring

def markedCurveSolvesOn (F : X × ℝ → X) (γ : ℝ → X) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt γ (F (γ t,t)) s t

def markedClockScaledField (F : X × ℝ → X) (a b : ℝ) (z : X × ℝ) : X :=
  (b-a) • F (z.1,markedClockBetween a b z.2)

/-- The real scalar derivative of the actual clock is used in the
full Banach-valued chain rule. The two clock ends need no interior
extension, and a=b is permitted. -/
theorem marked_clock_between_solves {F : X × ℝ → X} {γ : ℝ → X} {s : Set ℝ}
    (hγ : markedCurveSolvesOn F γ s) (hs : Convex ℝ s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    markedUnitCurveSolves (markedClockScaledField F a b) (fun u => γ (markedClockBetween a b u)) := by
  intro t ht
  have hMap := markedClockBetween_mapsTo hs ha hb
  have hv := hγ (markedClockBetween a b t) (hMap ht)
  have hD := markedClockBetween_hasDerivAt a b t
  exact hv.scomp t hD.hasDerivWithinAt hMap

def markedReverseCurve (γ : ℝ → X) (t : ℝ) : X :=
  γ (1-t)

def markedReverseClockField (F : X × ℝ → X) (z : X × ℝ) : X :=
  -F (z.1,1-z.2)

theorem markedClockReverse_mem {t : ℝ} (ht : t ∈ I) : 1-t ∈ I := by
  exact ⟨by linarith only [ht.2],by linarith only [ht.1]⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem markedReverseCurve_zero (γ : ℝ → X) : markedReverseCurve γ 0 = γ 1 := by
  simp [markedReverseCurve]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem markedReverseCurve_one (γ : ℝ → X) : markedReverseCurve γ 1 = γ 0 := by
  simp [markedReverseCurve]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem markedReverseCurve_involutive (γ : ℝ → X) :
    markedReverseCurve (markedReverseCurve γ) = γ := by
  funext t
  change γ (1-(1-t)) = γ t
  have he : 1-(1-t) = t := by ring
  rw [he]

omit [NormedSpace ℝ X] in
theorem markedReverseClockField_involutive (F : X × ℝ → X) :
    markedReverseClockField (markedReverseClockField F) = F := by
  funext z
  change -(-F (z.1,1-(1-z.2))) = F z
  rw [neg_neg]
  congr 1
  apply Prod.ext
  · rfl
  · change 1-(1-z.2) = z.2
    ring

theorem marked_reverse_clock_solves {F : X × ℝ → X} {γ : ℝ → X}
    (hγ : markedUnitCurveSolves F γ) :
    markedUnitCurveSolves (markedReverseClockField F) (markedReverseCurve γ) := by
  have hh : markedCurveSolvesOn F γ I := hγ
  have h := marked_clock_between_solves hh (convex_Icc (0:ℝ) 1)
    (a := 1) (b := 0) (by norm_num) (by norm_num)
  have hclock (t : ℝ) : markedClockBetween 1 0 t = 1-t := by
    unfold markedClockBetween
    ring
  have hF : markedClockScaledField F 1 0 = markedReverseClockField F := by
    funext z
    rw [markedClockScaledField,hclock,zero_sub,neg_one_smul]
    rfl
  change markedUnitCurveSolves (markedReverseClockField F) (fun t => γ (1-t))
  simpa only [hF,hclock] using h

theorem marked_reverse_clock_solves_iff {F : X × ℝ → X} {γ : ℝ → X} :
    markedUnitCurveSolves (markedReverseClockField F) (markedReverseCurve γ) ↔
      markedUnitCurveSolves F γ := by
  constructor
  · intro h
    have h0 := marked_reverse_clock_solves h
    rwa [markedReverseClockField_involutive,markedReverseCurve_involutive] at h0
  · exact marked_reverse_clock_solves

end Cannas.ActualCoisotropicAffine
