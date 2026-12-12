import CannasHarness.Chapter30ActualFaithfulLinearQuotient
import Mathlib.GroupTheory.Coset.Card
import Mathlib.MeasureTheory.Measure.Map

/-! One Borel pushforward, two finite-group normalizations.
The ineffective kernel is not counted as distinct points of a principal fiber. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30ActualEffectiveLinearModel

variable {K E T Q : Type*} [Group K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_effective_linear_card (ρ : K→*(E≃L[ℝ]E)) :
    Nat.card K=Nat.card (ActualEffectiveLinearGroup ρ)*Nat.card ρ.ker :=
  Subgroup.card_eq_card_quotient_mul_card_subgroup ρ.ker

/-- Cardinality of a true orbit fiber at a free point, even when
the orbit map lands in another concrete realization of the quotient. -/
theorem actual_finite_orbit_fiber_card [MulAction K T] (p : T→Q) (x : T)
    (hF : ∀ y,p y=p x ↔ y∈MulAction.orbit K x)
    (hx : ∀ a : K,a•x=x → a=1) :
    Nat.card (p ⁻¹' {p x})=Nat.card K := by
  let f : K→(p ⁻¹' {p x}) := fun a=>⟨a•x,(hF _).mpr ⟨a,rfl⟩⟩
  symm
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro a b he
    have h : a•x=b•x := congrArg Subtype.val he
    have h' : (b⁻¹*a)•x=x := by rw [mul_smul,h,inv_smul_smul]
    exact (inv_mul_eq_one.mp (hx _ h')).symm
  · intro y
    obtain ⟨a,ha⟩ := (hF y.val).mp y.property
    exact ⟨a,Subtype.ext ha⟩

variable [MeasurableSpace T] [MeasurableSpace Q]

/-- Literal normalized pushforward, retaining the same source measure
and the same map for both full and effective group denominators. -/
def actualFiniteChartPushforward (A : Type*) (p : T→Q) (σ : Measure T) : Measure Q :=
  (Nat.card A : ℝ≥0∞)⁻¹ • Measure.map p σ

theorem actual_finite_chart_pushforward_kernel_factor
    (ρ : K→*(E≃L[ℝ]E)) (p : T→Q) (σ : Measure T) :
    actualFiniteChartPushforward K p σ =
      (Nat.card ρ.ker : ℝ≥0∞)⁻¹ •
        actualFiniteChartPushforward (ActualEffectiveLinearGroup ρ) p σ := by
  unfold actualFiniteChartPushforward
  rw [smul_smul,actual_effective_linear_card ρ,Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm]

theorem actual_finite_chart_pushforward_under_homeomorph
    (A : Type*) {Q' : Type*} [MeasurableSpace Q'] (p : T→Q)
    (p' : T→Q') (e : Q→Q') (σ : Measure T)
    (hp : Measurable p) (he : Measurable e) (h : ∀ x,e (p x)=p' x) :
    Measure.map e (actualFiniteChartPushforward A p σ)=actualFiniteChartPushforward A p' σ := by
  have hcomp : e∘p=p' := funext h
  unfold actualFiniteChartPushforward
  rw [Measure.map_smul,Measure.map_map he hp,hcomp]

#print axioms actual_effective_linear_card
#print axioms actual_finite_orbit_fiber_card
#print axioms actual_finite_chart_pushforward_kernel_factor
#print axioms actual_finite_chart_pushforward_under_homeomorph
end CannasHarness.Smooth.Ch30ActualEffectiveLinearModel
