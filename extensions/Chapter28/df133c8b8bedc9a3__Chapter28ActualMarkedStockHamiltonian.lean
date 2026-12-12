import CannasHarness.Chapter28ActualStockPeriodScalarCurve
import CannasHarness.Chapter29BookFixedStockAction
import CannasHarness.Chapter29ActualBookMarkedDualCoordinates
import CannasHarness.Chapter28RelativeCornerSymplecticShear
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualMarkedStockHamiltonian
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStockPeriodScalarCurve
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualExponentialPhaseLog
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter29BookFixedStockAction
open CannasHarness.Chapter29IntegralBasisCircleMarking
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualBookMarkedDualCoordinates

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {m : ℕ}
  (R : Basis (Fin m) ℝ D)
local notation "V" => (Fin m→ℝ)
local notation "T" => (Fin m→Circle)
local notation "H" => CircleProductModel (Fin m)
local notation "Iᵀ" => 𝓘(ℝ,H)
local instance actualCircleStockAtlas : ChartedSpace H T := standardCircleProductChartedSpace (Fin m)
local instance actualCircleStockLieGroup : LieGroup Iᵀ ∞ T := standardCircleProductLieGroup (Fin m)

/-- Literal period-one angular path in the same original fixed
real frame, with no unit-period/radian convention substituted. -/
theorem actualMarkedStockExp_line (r : V) (t : ℝ) :
    actualStockPeriodExp (t•r)=fixedBookStockExp R (R.equivFun.symm r) t := by
  funext i
  have h : R.coord i (R.equivFun.symm r)=r i :=
    congrFun (R.equivFun.apply_symm_apply r) i
  change Circle.exp (2*Real.pi*(t*r i))=
    Circle.exp (2*Real.pi*t*R.coord i (R.equivFun.symm r))
  rw [h]
  congr 1
  ring

variable [FiniteDimensional ℝ D]

theorem actualMarkedCornerDot_eval (ξ : D→L[ℝ]ℝ) (r : V) :
    cornerDot (actualBookMarkedDualCoordinates R ξ) r=ξ (R.equivFun.symm r) := by
  change (∑i : Fin m,ξ (R i)*r i)=_
  rw [R.equivFun_symm_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction (Fin m→Circle) M]
local notation "Iᴹ" => 𝓘(ℝ,E)
variable (ψ : SmoothAction (CircleProductModel (Fin m)) (Fin m→Circle) E M)
  (hAct : ∀a : Fin m→Circle,∀x : M,ψ.action a x=a•x)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
include hAct in
/-- The exact actual stock real-generator jet is the native
fundamental vector from the literal period-one curve of the
same fixed marked direction. -/
theorem actualMarkedStockFundamental (r : V) (x : M) :
    actualStockPeriodGenerator (K:=Fin m) (E:=E) x r =
      ψ.fundamental (fixedBookStockGenerator R (R.equivFun.symm r)) x := by
  have he : (fun p : T×M↦ψ.action p.1 p.2)=(fun p : T×M↦p.1•p.2) :=
    funext fun p↦hAct p.1 p.2
  have hS : ContMDiff (Iᵀ.prod Iᴹ) Iᴹ ∞ (fun p : T×M↦p.1•p.2) := he ▸ ψ.smooth
  rw [actualStockPeriodGenerator_eq_scalar_curve hS]
  let v := R.equivFun.symm r
  let g : T→M := fun a↦ψ.action a x
  have hEq : (fun t : ℝ↦actualStockPeriodExp (t•r)•x)=g ∘ fixedBookStockExp R v := by
    funext t
    exact (hAct _ x).symm.trans (congrArg g (actualMarkedStockExp_line R r t))
  rw [hEq]
  have hg : ContMDiff Iᵀ Iᴹ ∞ g := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have he := fixedBookStockExp_contMDiff R v
  have h := mfderiv_comp (0:ℝ)
    (hg.mdifferentiableAt (x:=fixedBookStockExp R v 0) (by simp))
    (he.mdifferentiableAt (x:=(0:ℝ)) (by simp))
  change (mfderiv 𝓘(ℝ,ℝ) Iᴹ (g∘fixedBookStockExp R v) 0 : ℝ→L[ℝ]E)=
    (mfderiv Iᵀ Iᴹ g (fixedBookStockExp R v 0) : H→L[ℝ]E).comp
      (mfderiv 𝓘(ℝ,ℝ) Iᵀ (fixedBookStockExp R v) 0 : ℝ→L[ℝ]H) at h
  rw [fixedBookStockExp_zero] at h
  exact congrArg (fun U : ℝ→L[ℝ]E↦U (1:ℝ)) h

include hAct in
/-- Transfer the actual native Hamiltonian equation into the same
fixed stock moment covector coordinates. The native generator and
the real covector evaluation are compared exactly. -/
theorem actualMarkedStockHamiltonian
    (Ω : SymplecticForm E M) (μ : M→D→L[ℝ]ℝ) (μN : M→H→L[ℝ]ℝ)
    (hN : IsMomentMap ψ Ω μN)
    (hCal : ∀(x : M)(v : D), μN x (fixedBookStockGenerator R v)=μ x v)
    (r : V) (x : M) (u : E) :
    mfderiv Iᴹ 𝓘(ℝ,ℝ)
      (fun y↦cornerDot (actualBookMarkedDualCoordinates R (μ y)) r) x u =
      Ω.form x ![actualStockPeriodGenerator (K:=Fin m) (E:=E) x r,u] := by
  have hF : (fun y↦cornerDot (actualBookMarkedDualCoordinates R (μ y)) r)=
      fun y↦μN y (fixedBookStockGenerator R (R.equivFun.symm r)) := by
    funext y
    exact (actualMarkedCornerDot_eval R (μ y) r).trans (hCal y _).symm
  rw [hF,actualMarkedStockFundamental R ψ hAct]
  exact hN.hamiltonian _ x u

end CannasHarness.Chapter28ActualMarkedStockHamiltonian
