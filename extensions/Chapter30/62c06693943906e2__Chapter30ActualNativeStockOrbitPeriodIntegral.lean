import CannasHarness.Chapter30ActualNativeStockCanonicalChern
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! True ordinary line integration along the original
period-one circle action orbit: at every real time the actual
native derivative is the infinitesimal orbit derivative at the
current point. The unit interval is measured in physical time. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

noncomputable section
open Set Function Topology MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern
open Ch30BookCircle

variable {F P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace F P]
local notation "IP" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

def bookNativeStockPeriodOrbit (act : SmoothAction StockCircleModel Circle F P)
    (z : P) (t : ℝ) : P := act.action (actualBookCircleExp t) z

variable (act : SmoothAction StockCircleModel Circle F P) (z : P)
local notation "Orbit" => bookNativeStockPeriodOrbit act

theorem book_native_stock_period_orbit_smooth : ContMDiff IR IP ∞ (Orbit z) :=
  act.smooth.comp (actual_book_circle_exp_smooth.prodMk contMDiff_const)

theorem book_native_stock_period_orbit_at_zero : Orbit z 0=z := by
  change act.action (actualBookCircleExp 0) z=z
  rw [actual_book_circle_exp_zero,act.one]

theorem book_native_stock_period_orbit_add (t r : ℝ) :
    Orbit z (t+r)=Orbit (Orbit z t) r := by
  change act.action (actualBookCircleExp (t+r)) z=
    act.action (actualBookCircleExp r) (act.action (actualBookCircleExp t) z)
  rw [add_comm t r,actual_book_circle_exp_add,act.mul]

theorem book_native_stock_period_orbit_jet_at_current (t : ℝ) :
    (show ℝ→L[ℝ]F from mfderiv IR IP (Orbit z) t)=
      (show ℝ→L[ℝ]F from mfderiv IR IP (Orbit (Orbit z t)) 0) := by
  let c := Orbit z
  let u := Orbit (Orbit z t)
  let τ : ℝ→ℝ := fun r=>r+t
  have he : c∘τ=u := by
    funext r
    change Orbit z (r+t)=Orbit (Orbit z t) r
    rw [add_comm r t]
    exact book_native_stock_period_orbit_add act z t r
  have hτ : HasMFDerivAt IR IR τ 0 (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (0:ℝ)).add_const t).hasMFDerivAt
  let D : ℝ→(ℝ→L[ℝ]F) := fun r=>by
    change TangentSpace IR r→L[ℝ]TangentSpace IP (c r)
    exact mfderiv IR IP c r
  have hC := (book_native_stock_period_orbit_smooth act z).mdifferentiableAt (x:=τ 0) (by simp)
  have h := (hC.hasMFDerivAt.comp (0:ℝ) hτ).mfderiv
  change (mfderiv IR IP (c∘τ) 0 : ℝ→L[ℝ]F)=(D (τ 0)).comp (ContinuousLinearMap.id ℝ ℝ) at h
  have h0 : τ 0=t := zero_add t
  let J : (ℝ→P)→(ℝ→L[ℝ]F) := fun f=>by
    change TangentSpace IR (0:ℝ)→L[ℝ]TangentSpace IP (f 0)
    exact mfderiv IR IP f 0
  have hD : (D (τ 0)).comp (ContinuousLinearMap.id ℝ ℝ)=D t :=
    (ContinuousLinearMap.comp_id _).trans (congrArg D h0)
  exact (h.trans hD).symm.trans (congrArg J he)

variable (α : Form F P 1)

def bookNativeStockOrbitAlphaIntegrand (t : ℝ) : ℝ :=
  Form.eval₁ α (Orbit z t) ((show ℝ→L[ℝ]F from mfderiv IR IP (Orbit z) t) 1)

def BookNativePeriodOneAlphaNormalized : Prop :=
  ∀ p : P,Form.eval₁ α p
    ((show ℝ→L[ℝ]F from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F) (bookNativeStockPeriodOrbit act p) 0) 1)=1

variable (hNorm : BookNativePeriodOneAlphaNormalized act α)
include hNorm

theorem book_native_stock_orbit_alpha_integrand_eq_one (t : ℝ) :
    bookNativeStockOrbitAlphaIntegrand act z α t=1 := by
  have h := book_native_stock_period_orbit_jet_at_current act z t
  exact (congrArg (fun T : ℝ→L[ℝ]F=>Form.eval₁ α (Orbit z t) (T (1:ℝ))) h).trans
    (hNorm (Orbit z t))

theorem book_native_stock_orbit_alpha_line_integral (a b : ℝ) :
    (∫ t in a..b,bookNativeStockOrbitAlphaIntegrand act z α t)=b-a := by
  calc
    _ = ∫ _ in a..b,(1:ℝ) := intervalIntegral.integral_congr
      (fun t _=>book_native_stock_orbit_alpha_integrand_eq_one act z α hNorm t)
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]

#print axioms book_native_stock_period_orbit_smooth
#print axioms book_native_stock_period_orbit_at_zero
#print axioms book_native_stock_period_orbit_add
#print axioms book_native_stock_period_orbit_jet_at_current
#print axioms book_native_stock_orbit_alpha_integrand_eq_one
#print axioms book_native_stock_orbit_alpha_line_integral
end CannasHarness.Smooth.Ch30NativeChern
