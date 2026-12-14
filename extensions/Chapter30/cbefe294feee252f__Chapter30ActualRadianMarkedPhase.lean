import CannasHarness.Chapter30ActualOriginalTorusNearbyFreeLevels

/-! The actual finite radian group with a POSITIVE period-one real
marking. The analytic hypothesis concerns the exact original action
after this real-clock map, not a chosen abstract infinitesimal map. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open CannasHarness.Chapter24WeightedSupportCircle (Radian RadianGroup circlePhase circlePhase_cast)

variable {ι : Type*}
local notation "Y" => (ι → ℝ)

/-- Angle 2πa_i in the actual i-th R/(2πℤ) factor of the original
#475 torus. There is no separately introduced Circle alias. -/
def bookRadianMarkedPhase (u : Y) : BookRadianTorus ι :=
  fun i => Multiplicative.ofAdd ((2*Real.pi*u i : ℝ) : Radian)

theorem book_radian_marked_phase_zero :
    bookRadianMarkedPhase (0:Y) = 1 := by
  funext i
  change Multiplicative.ofAdd ((2*Real.pi*0 : ℝ) : Radian) = Multiplicative.ofAdd (0:Radian)
  rw [mul_zero,AddCircle.coe_zero]

theorem book_radian_marked_phase_add (u v : Y) :
    bookRadianMarkedPhase (u+v) = bookRadianMarkedPhase u * bookRadianMarkedPhase v := by
  funext i
  change Multiplicative.ofAdd ((2*Real.pi*(u i+v i) : ℝ) : Radian) =
    Multiplicative.ofAdd (((2*Real.pi*u i : ℝ) : Radian) + ((2*Real.pi*v i : ℝ) : Radian))
  rw [mul_add,AddCircle.coe_add]

/-- A nonzero marked direction cannot have identity phase at every
real time: it reaches the genuine phase π in one original factor. -/
theorem book_radian_marked_phase_detect_line (u : Y)
    (h : ∀ t : ℝ, bookRadianMarkedPhase (t • u) = 1) : u = 0 := by
  funext i
  change u i = 0
  by_contra hi
  let t : ℝ := (1/2)/(u i)
  have ht : (t • u) i = (1/2:ℝ) := div_mul_cancel₀ _ hi
  have hangle : 2*Real.pi*(t•u) i = Real.pi := by rw [ht]; ring
  have hc : bookRadianComplexCharacter (bookRadianMarkedPhase (t • u) i) = (-1:ℂ) := by
    rw [actual_book_radian_complexCharacter_value]
    change circlePhase ((2*Real.pi*(t • u) i : ℝ) : Radian) = (-1:ℂ)
    rw [hangle,circlePhase_cast,Complex.exp_pi_mul_I]
  rw [h t] at hc
  change bookRadianComplexCharacter 1 = (-1:ℂ) at hc
  rw [map_one] at hc
  norm_num at hc

variable {M : Type*} [MulAction (BookRadianTorus ι) M]

/-- The real-clock action is literally the original action
evaluated at the marked phase, not a new action on M. -/
def bookRadianRealClockAction (p : Y×M) : M := bookRadianMarkedPhase p.1 • p.2

def bookRadianMarkedOrbitMap (x : M) (u : Y) : M :=
  bookRadianRealClockAction (u,x)

def bookRadianMarkedOrbitLine (x : M) (u : Y) (s : ℝ) : M :=
  bookRadianMarkedOrbitMap x (s • u)

theorem book_radian_marked_orbit_line_zero (x : M) (u : Y) :
    bookRadianMarkedOrbitLine x u 0 = x := by
  change bookRadianMarkedPhase ((0:ℝ) • u) • x = x
  rw [zero_smul,book_radian_marked_phase_zero,one_smul]

theorem book_radian_marked_orbit_line_add (x : M) (u : Y) (s t : ℝ) :
    bookRadianMarkedOrbitLine x u (s+t) =
      bookRadianMarkedPhase (s • u) • bookRadianMarkedOrbitLine x u t := by
  change bookRadianMarkedPhase ((s+t)•u) • x =
    bookRadianMarkedPhase (s•u) • (bookRadianMarkedPhase (t•u) • x)
  rw [add_smul,book_radian_marked_phase_add,mul_smul]

end Cannas.ActualBookNearbyFree
