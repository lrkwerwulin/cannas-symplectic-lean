import CannasHarness.Chapter30ActualDHInfiniteKernelSmoothRNFailure
import CannasHarness.Chapter30ActualToricAngularDualHaar

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Topology MeasureTheory Manifold
open scoped ContDiff ENNReal Manifold

namespace CannasHarness.Smooth.Ch30ActualRNTest.Raw
open Ch30ToricAngular Ch30ActualAffineSupport
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "DD" => CircleProductModel (Fin 2)
local notation "GG" => (Fin 2→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "E6" => RealCoordinates 6
local notation "Y" => (Fin 2→ℝ)
local notation "ang" => actualToricAngularDualCoordinates (I:=Fin 2)
local instance rawOriginalRNAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace (Fin 2)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (RealCoordinates 6) M] [IsManifold 𝓘(ℝ,RealCoordinates 6) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel (Fin 2)→L[ℝ]ℝ)]
  [BorelSpace (CircleProductModel (Fin 2)→L[ℝ]ℝ)]

/-- Raw actual rank two in symplectic dimension six: the exact
critical value set is written using the actual full derivative,
and the Lebesgue parts are the restrictions of the original
pushforward itself. No connectedness or kernel premise. -/
theorem raw_rank_two_actual_DH_canonical_split_on_original_critical_values
    (ψ : SmoothAction DD GG E6 M) (w : SymplecticForm E6 M) (η : LiouvilleMeasure (n:=3) w)
    (μ : M→TD) (hm : IsMomentMap ψ w μ) (hp : IsProperMap μ) :
    let f := ang ∘ μ
    let ν := Measure.map f η.measure
    let C := f '' {p : M | ¬Surjective
      (mfderiv 𝓘(ℝ,E6) 𝓘(ℝ,Y) f p : E6→L[ℝ]Y)}
    ν.singularPart volume=ν.restrict C ∧ (volume : Measure Y).withDensity (ν.rnDeriv volume)=ν.restrict Cᶜ :=
  actual_original_proper_coordinate_DH_Lebesgue_split (n:=3) ψ w η μ hm hp ang volume

variable [Nonempty M] [PreconnectedSpace M]

/-- Genuine nontrivial order-two kernel on the original
action, not a free replacement or quotient action. -/
theorem raw_rank_two_order_two_kernel_true_signed_book_identity
    (ψ : SmoothAction DD GG E6 M) (w : SymplecticForm E6 M) (η : LiouvilleMeasure (n:=3) w)
    (μ : M→TD) (hm : IsMomentMap ψ w μ) (hp : IsProperMap μ)
    (hOrder : Nat.card {g : GG // ∀ p : M,ψ.action g p=p}=2)
    (h : Y→ℝ) (hSmooth : ContDiff ℝ ∞ h) (hC : HasCompactSupport h) :
    let ν := Measure.map (ang ∘ μ) η.measure
    Integrable h ν ∧ Integrable (fun x=>h x*(ν.rnDeriv volume x).toReal) volume ∧
      (∫ x,h x ∂ν)=(∫ x,h x*(ν.rnDeriv volume x).toReal ∂volume) := by
  have hK : Nat.card (actualGlobalSmoothActionKernel ψ)=2 := by
    change Nat.card {g : GG // g∈(actualGlobalSmoothActionKernel ψ:Set GG)}=2
    rw [actual_global_smooth_action_kernel_carrier]
    exact hOrder
  have hFin : Finite (actualGlobalSmoothActionKernel ψ) :=
    (Nat.card_pos_iff.mp (by rw [hK]; norm_num)).2
  exact actual_original_coordinate_DH_compact_test_eq_RN_of_finite_kernel (n:=3)
    ψ w η μ hm hp ang volume hFin h hSmooth.continuous hC

omit [PreconnectedSpace M] in
theorem raw_rank_two_infinite_kernel_real_smooth_nonnegative_countertest
    (ψ : SmoothAction DD GG E6 M) (w : SymplecticForm E6 M) (η : LiouvilleMeasure (n:=3) w)
    (μ : M→TD) (hm : IsMomentMap ψ w μ) (hp : IsProperMap μ)
    (hInf : ¬Finite {g : GG // ∀ p : M,ψ.action g p=p}) :
    let ν := Measure.map (ang ∘ μ) η.measure
    ∃ h : Y→ℝ,ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ (∀ x,0≤h x) ∧
      0<(∫ x,h x ∂ν) ∧ (∫ x,h x*(ν.rnDeriv volume x).toReal ∂volume)=0 := by
  have hBad : ¬Finite (actualGlobalSmoothActionKernel ψ) := by
    change ¬Finite {g : GG // g∈(actualGlobalSmoothActionKernel ψ:Set GG)}
    rwa [actual_global_smooth_action_kernel_carrier]
  exact actual_original_coordinate_DH_infinite_kernel_smooth_RN_failure (n:=3)
    ψ w η μ hm hp ang volume hBad

#print axioms raw_rank_two_actual_DH_canonical_split_on_original_critical_values
#print axioms raw_rank_two_order_two_kernel_true_signed_book_identity
#print axioms raw_rank_two_infinite_kernel_real_smooth_nonnegative_countertest
end CannasHarness.Smooth.Ch30ActualRNTest.Raw
