import CannasHarness.Chapter28ActualBookPeriodAndQuadraticMatch

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped Topology Manifold ContDiff BigOperators
namespace CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction

variable {N J : Type} [Fintype N] [Fintype J]
local notation "T" => (J→Circle)
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel J
local notation "Dɢ" => CircleProductModel N
local notation "Iₜ" => 𝓘(ℝ,D)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local instance stockAngular : ChartedSpace D T := standardCircleProductChartedSpace J
local instance stockAmbient : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

def actualRealPeriodMatrix (A:N→J→ℤ) (u:J→ℝ) (n:N) : ℝ :=
  ∑j:J,(A n j:ℝ)*u j

/-- The true stock integer monomial homomorphism commutes with
the actual period-one exponential on every real period direction.
No replacement stock tangent convention is used. -/
theorem actualIntegerTorusHom_periodLine (A:N→J→ℤ) (u:J→ℝ) (r:ℝ) :
    integerTorusHom A (actualTorusPeriodization (r•u))=
      actualTorusPeriodization (r•actualRealPeriodMatrix A u) := by
  funext n
  let t : J→ℝ := fun j↦2*Real.pi*(r*u j)
  have h (s:Finset J) :
      (∏j∈s,(Circle.exp (t j))^(A n j))=
        Circle.exp (∑j∈s,(A n j:ℝ)*t j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj,Finset.sum_insert hj,ih,Circle.exp_add,
        Circle.exp_intCast_mul (t j) (A n j)]
  change (∏j:J,(Circle.exp (t j))^(A n j))=
    Circle.exp (2*Real.pi*(r*actualRealPeriodMatrix A u n))
  rw [h Finset.univ]
  apply congrArg Circle.exp
  change (∑j:J,(A n j:ℝ)*(2*Real.pi*(r*u j)))=_
  calc
    _=∑j:J,(2*Real.pi*r)*((A n j:ℝ)*u j) := Finset.sum_congr rfl (fun _ _↦by ring)
    _=(2*Real.pi*r)*actualRealPeriodMatrix A u n := (Finset.mul_sum _ _ _).symm
    _=_ := by ring

/-- The native derivative of the actual integer torus map
intertwines true period-one tangent calibrations on all real
directions, with integer signs and the same physical 2π scale. -/
theorem actualIntegerTorusHom_periodJet (A:N→J→ℤ) (u:J→ℝ) :
    (mfderiv Iₜ Iɢ (integerTorusHom A) (1:T):D→L[ℝ]Dɢ)
      (actualStockPeriodExponentialJet u)=
    actualStockPeriodExponentialJet (actualRealPeriodMatrix A u) := by
  let a : ℝ→T := fun r↦actualTorusPeriodization (r•u)
  let b : ℝ→G := fun r↦actualTorusPeriodization (r•actualRealPeriodMatrix A u)
  let ρ : T→*G := integerTorusHom A
  have h0 : a 0=1 := by
    change actualTorusPeriodization ((0:ℝ)•u)=1
    rw [zero_smul,actualTorusPeriodization_zero]
  have hEq : (ρ:T→G) ∘ a=b := funext (fun r↦actualIntegerTorusHom_periodLine A u r)
  have ha : HasMFDerivAt Iᵣ Iₜ a 0
    (ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet u)) :=
    actualStockPeriodLine_hasMFDerivAt u
  have hb : HasMFDerivAt Iᵣ Iɢ b 0
    (ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet (actualRealPeriodMatrix A u))) :=
    actualStockPeriodLine_hasMFDerivAt (actualRealPeriodMatrix A u)
  have hf := ((integerTorusHom_smooth A) (a 0)).mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0)
  have hh : HasMFDerivAt Iᵣ Iɢ ((ρ:T→G) ∘ a) 0
      ((mfderiv Iₜ Iɢ (ρ:T→G) (a 0):D→L[ℝ]Dɢ).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet u))) :=
    hf.hasMFDerivAt.comp (0:ℝ) ha
  rw [hEq,h0] at hh
  have hL := congrArg (fun L:ℝ→L[ℝ]Dɢ↦L (1:ℝ)) (hh.mfderiv.symm.trans hb.mfderiv)
  change (mfderiv Iₜ Iɢ (ρ:T→G) (1:T):D→L[ℝ]Dɢ)
    ((1:ℝ)•actualStockPeriodExponentialJet u)=
       (1:ℝ)•actualStockPeriodExponentialJet (actualRealPeriodMatrix A u) at hL
  simpa only [one_smul] using hL

omit [Fintype N] in
@[simp] theorem actualRealPeriodMatrix_basis (A:N→J→ℤ) [DecidableEq J] (j:J) (n:N) :
    actualRealPeriodMatrix A ((Pi.basisFun ℝ J) j) n=(A n j:ℝ) := by
  change (∑k:J,(A n k:ℝ)*((Pi.basisFun ℝ J) j) k)=_
  rw [Finset.sum_eq_single j]
  · simp [Pi.basisFun_apply]
  · intro k _ hk
    simp [Pi.basisFun_apply,Pi.single_eq_of_ne hk]
  · simp

end CannasHarness.Chapter28ActualStockIntegerPeriodIntertwiner
