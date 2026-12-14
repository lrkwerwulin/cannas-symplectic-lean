import CannasHarness.Chapter30ActualNativePrincipalPhaseConnections

/-! First native component of a literal flat unit-period product
counterexample. This uses genuine complex Circle, with its existing
smooth atlas and the original period-one generator. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle

local notation "EC" => StockCircleModel
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Z" => EuclideanSpace ℝ (Fin 0)

def actualFlatStockCircleTranslation : SmoothAction StockCircleModel Circle StockCircleModel Circle where
  action := (· * ·)
  one := one_mul
  mul := mul_assoc
  smooth := contMDiff_mul IC ∞

def actualFlatStockCirclePointProjection (_ : Circle) : Z := 0

def actualFlatStockCircleUnitAtlas :
    BookNativeStockCircleAtlas (E:=Z) actualFlatStockCirclePointProjection actualFlatStockCircleTranslation where
  projectionSmooth := contMDiff_const
  free := fun _ _ _ h=>mul_right_cancel h
  cover :=
    { Index := Unit
      opens := fun _=>univ
      open_opens := fun _=>isOpen_univ
      covers := fun _=>⟨(),mem_univ _⟩ }
  sec := fun _ _=>1
  secProject := fun _ _ _=>Subsingleton.elim _ _
  secSmooth := fun _=>contMDiffOn_const
  coord := fun _=>id
  coordSmooth := fun _=>contMDiff_id.contMDiffOn
  coordRecovers := fun _ p _=>mul_one p

/-- Actual globally defined angular one-form, not an angle in ℝ. -/
def actualFlatPeriodOneCircleCovector : Form StockCircleModel Circle 1 :=
  actualFlatStockCircleUnitAtlas.phaseDifferential ()

theorem actual_flat_period_one_circle_covector_smooth : actualFlatPeriodOneCircleCovector.IsSmooth :=
  (book_native_cech_smoothOn_univ _).mp
    (book_native_period_one_phase_differential_smoothOn univ isOpen_univ id contMDiff_id.contMDiffOn)

theorem actual_flat_period_one_circle_covector_exact_derivative_zero :
    Form.exteriorDerivative actualFlatPeriodOneCircleCovector=0 := by
  funext p
  exact book_native_period_one_phase_differential_closedOn univ isOpen_univ id contMDiff_id.contMDiffOn p (mem_univ _)

theorem actual_flat_period_one_circle_covector_invariant (g p : Circle) (v : StockCircleModel) :
    Form.eval₁ actualFlatPeriodOneCircleCovector (g*p)
      ((show EC→L[ℝ]EC from mfderiv IC IC (fun z : Circle=>g*z) p) v)=
        Form.eval₁ actualFlatPeriodOneCircleCovector p v :=
  actualFlatStockCircleUnitAtlas.phaseDifferential_action
    (fun _ _=>rfl) () g p (mem_univ _) v

def actualFlatCircleOrbitJet (p : Circle) : StockCircleModel :=
  (show ℝ→L[ℝ]EC from mfderiv IR IC (fun t : ℝ=>actualBookCircleExp t*p) 0) 1

theorem actual_flat_period_one_circle_covector_on_generator (p : Circle) :
    Form.eval₁ actualFlatPeriodOneCircleCovector p (actualFlatCircleOrbitJet p)=1 :=
  actualFlatStockCircleUnitAtlas.phaseDifferential_period_one (fun _ _=>rfl) () p (mem_univ _)

#print axioms actual_flat_period_one_circle_covector_smooth
#print axioms actual_flat_period_one_circle_covector_exact_derivative_zero
#print axioms actual_flat_period_one_circle_covector_invariant
#print axioms actual_flat_period_one_circle_covector_on_generator
end CannasHarness.Smooth.Ch30NativeChern
