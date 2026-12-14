import CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportDeformation

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section

open Set Function Topology Complex
namespace CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportPhase
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalCovector
open CannasHarness.Chapter29LiteralBookWPhysicalOrbitQuotient
open CannasHarness.Chapter29LiteralBookWPhysicalResidualAction
open CannasHarness.Chapter29LiteralBookWPhysicalMovingMoment
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportWindow
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportRadius
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportLevel
open CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportDeformation

variable {K F : Type} [Fintype K] (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
local notation "D" => ↥rows
local notation "T" => (K → BookAddCircle)
local notation "P" => bookWPhysicalHalfspace normal bound rows
local notation "β" => bookWPhysicalRealNormal normal rows
local notation "n" => bookWPhysicalNormalRow normal rows
local notation "πw" => bookWPhysicalProject normal bound rows
local notation "μ" => bookWPhysicalQuotientMoment normal bound rows
local notation "τ" => BookWCrossSupportClock
local notation "res" => bookWPhysicalResidualRotation normal bound rows
local notation "m" => bookWPhysicalCrossMoment normal bound rows
local notation "Z₀" => BookWPhysicalCrossWindowLevel normal bound rows
local notation "π₀" => bookWPhysicalCrossProject normal bound rows
local notation "σ" => bookWPhysicalPositiveLevel normal bound rows
local notation "p" => bookWPhysicalPositiveValue normal bound rows
local notation "r" => bookWPhysicalCrossRaw normal bound rows
local notation "v" => bookWPhysicalCrossLevelMoment normal bound rows
local notation "L" => bookWPhysicalCrossLevel normal bound rows
local notation "Fq" => bookWPhysicalCrossDeformation normal bound rows
local notation "Rᑫ" => bookWPhysicalCrossResidual normal bound rows
local notation "Stable" => bookWPhysicalStableAt normal bound rows

def bookWPhysicalCrossPositiveInput (hβ : Surjective β) (q₀ q : P) (hq : Stable q₀ q.val) :
    Z₀ hβ q₀ :=
  ⟨σ q,by
    rw [bookWPhysicalPositiveLevel_moment]
    exact hq⟩

local notation "s" => bookWPhysicalCrossPositiveInput normal bound rows

def bookWPhysicalCrossPositiveTarget (q₀ q : P) (t : τ) : P :=
  ⟨m q₀ t q.val,bookWPhysicalCrossMoment_mem normal bound rows q₀ t q.val q.property⟩

local notation "qₜ" => bookWPhysicalCrossPositiveTarget normal bound rows

/-- Literal radius interpolation takes the actual positive real
representative to the actual positive representative at the new
label, including when a radius collapses at zero time. -/
theorem bookWPhysicalCrossLevel_positive (hβ : Surjective β) (q₀ q : P) (t : τ)
    (hq : Stable q₀ q.val) : (L hβ q₀ t (s hβ q₀ q hq)).val = σ (qₜ q₀ q t) := by
  let w := s hβ q₀ q hq
  have hm : v hβ q₀ t w = m q₀ t q.val := by
    unfold bookWPhysicalCrossLevelMoment
    rw [show w.val = σ q from rfl,bookWPhysicalPositiveLevel_moment]
  apply Subtype.ext
  funext i
  change r hβ q₀ t w i = p (qₜ q₀ q t) i
  by_cases hi : q₀.val (n i) < bound i.val
  · have hz : w.val.val i = (‖w.val.val i‖ : ℂ) := by
      change p q i = (‖p q i‖ : ℂ)
      unfold bookWPhysicalPositiveValue
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hN : ‖w.val.val i‖ ≠ 0 :=
      (bookWPhysicalCrossStableRadius_pos normal bound rows hβ q₀ w i hi).ne'
    rw [bookWPhysicalCrossRaw,bookWPhysicalCrossScale_stable normal bound rows hβ q₀ t w i hi,hm]
    let a := Real.sqrt ((bound i.val - m q₀ t q.val (n i)) / Real.pi)
    change ((a / ‖w.val.val i‖ : ℝ) : ℂ) * w.val.val i = (a : ℂ)
    calc
      _ = ((a / ‖w.val.val i‖ : ℝ) : ℂ) * (‖w.val.val i‖ : ℂ) := congrArg (_ * ·) hz
      _ = (a : ℂ) := by rw [← Complex.ofReal_mul,div_mul_cancel₀ _ hN]
  · have ha : q₀.val (n i) = bound i.val := le_antisymm (q₀.property i) (le_of_not_gt hi)
    rw [bookWPhysicalCrossRaw_active_formula normal bound rows hβ q₀ t w i ha]
    change (Real.sqrt t.val : ℂ) * (Real.sqrt ((bound i.val - q.val (n i)) / Real.pi) : ℂ) =
      (Real.sqrt ((bound i.val - m q₀ t q.val (n i)) / Real.pi) : ℂ)
    rw [bookWPhysicalCrossMoment_slack,ha,sub_self,mul_zero,zero_add,mul_div_assoc,
      Real.sqrt_mul t.property.1,Complex.ofReal_mul]

/-- On the actual quotient the same residual phase is retained as
the moment moves; when a slot collapses its stabilizer is exactly
that at the new label. No new phase choice appears in the formula. -/
theorem bookWPhysicalCrossDeformation_on_positive_orbit (hβ : Surjective β) (q₀ q : P) (t : τ)
    (hq : Stable q₀ q.val) (a : T) :
    (Fq hβ q₀ t (Rᑫ hβ q₀ a (π₀ hβ q₀ (s hβ q₀ q hq)))).val =
      res hβ a (πw (σ (qₜ q₀ q t))) := by
  rw [bookWPhysicalCrossDeformation_equivariant,bookWPhysicalCrossDeformation_project]
  change res hβ a (πw (L hβ q₀ t (s hβ q₀ q hq)).val) = _
  rw [bookWPhysicalCrossLevel_positive]

#print axioms bookWPhysicalCrossLevel_positive
#print axioms bookWPhysicalCrossDeformation_on_positive_orbit
end CannasHarness.Chapter29LiteralBookWPhysicalCrossSupportPhase
