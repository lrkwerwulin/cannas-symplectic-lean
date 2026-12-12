import CannasHarness.Chapter28ActualStockPeriodExponentialJet
import CannasHarness.Chapter27ActualCirclePeriodizationSubgroup
import CannasHarness.Chapter27ActualIntegerTorusHom

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27GeneralConvexity
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K]

local notation "U" => (K→ℝ)
local notation "G" => (K→Circle)
local notation "D" => CircleProductModel K
local notation "G₁" => (Fin 1→Circle)
local notation "D₁" => CircleProductModel (Fin 1)
local notation "I" => 𝓘(ℝ,D)
local notation "I₁" => 𝓘(ℝ,D₁)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local instance stockAtlas : ChartedSpace D G := standardCircleProductChartedSpace K
local instance scalarAtlas : ChartedSpace D₁ G₁ := standardCircleProductChartedSpace (Fin 1)

/-- The native tangent of the actual normalized real period-one path. -/
theorem actualStockPeriodLine_hasMFDerivAt (v:U) :
    HasMFDerivAt Iᵣ I (fun t:ℝ↦actualTorusPeriodization (t•v)) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet v)) := by
  let f : ℝ→U := fun t↦t•v
  let E : U→G := actualStockPeriodExp
  have h0 : f 0=0 := zero_smul ℝ v
  have hf : HasMFDerivAt Iᵣ 𝓘(ℝ,U) f 0 (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).hasFDerivAt).hasMFDerivAt
  have he := (actualStockPeriodExp_native_smooth (K:=K)).mdifferentiableAt (x:=(0:U)) (by simp)
  have hD : HasMFDerivAt 𝓘(ℝ,U) I E (f 0) (actualStockPeriodExponentialJet (K:=K)) :=
    h0.symm ▸ he.hasMFDerivAt
  have h := hD.comp (0:ℝ) hf
  have hc : (actualStockPeriodExponentialJet (K:=K)).comp (ContinuousLinearMap.toSpanSingleton ℝ v)=
      ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet v) := by
    apply ContinuousLinearMap.ext
    intro t
    change actualStockPeriodExponentialJet (t•v)=t•actualStockPeriodExponentialJet v
    rw [map_smul]
  have heq : E∘f=(fun t:ℝ↦actualTorusPeriodization (t•v)) := by
    ext t i
    rfl
  rwa [heq,hc] at h

/-- The actual stock smooth integer circle homomorphism, including
negative and zero components from the original integer column. -/
def actualStockIntegerCircle (z:K→ℤ) : G₁→*G :=
  integerTorusHom (fun i (_:Fin 1)↦z i)

theorem actualStockIntegerCircle_smooth (z:K→ℤ) :
    ContMDiff I₁ I ∞ (actualStockIntegerCircle z) :=
  integerTorusHom_smooth (fun i (_:Fin 1)↦z i)

theorem actualStockIntegerCircle_period (z:K→ℤ) (t:ℝ) (i:K) :
    actualStockIntegerCircle z (actualTorusPeriodization (t•(1:Fin 1→ℝ))) i=
      Circle.exp (2*Real.pi*(t*(z i:ℝ))) := by
  change (∏ j:Fin 1,(Circle.exp (2*Real.pi*(t*1)))^(z i))=_
  rw [Fin.prod_univ_one,mul_one,←Circle.exp_intCast_mul]
  congr 1
  ring

/-- The exact period-one generator of the fundamental clock, not
the velocity of a separately normalized circle. -/
def actualStockCirclePeriodGenerator : D₁ :=
  actualStockPeriodExponentialJet (1:Fin 1→ℝ)

theorem actualStockCirclePeriodGenerator_ne_zero :
    actualStockCirclePeriodGenerator≠0 := by
  intro h
  have h0 : actualStockPeriodExponentialJet (1:Fin 1→ℝ)=actualStockPeriodExponentialJet 0 :=
    h.trans (map_zero _).symm
  exact one_ne_zero (actualStockPeriodExponentialJet_bijective.1 h0)

/-- Ambient native derivative on the ACTUAL period-one scalar
generator. This recovers the original signed, not absolute, rates. -/
theorem actualStockIntegerCircle_native_generator (z:K→ℤ) :
    restrictionDerivative («D»:=D) (D':=D₁) (actualStockIntegerCircle z)
      actualStockCirclePeriodGenerator=actualStockPeriodExponentialJet (realIntegerLatticePoint z) := by
  let γ : ℝ→G₁ := fun t↦actualTorusPeriodization (t•(1:Fin 1→ℝ))
  let η : ℝ→G := fun t↦actualTorusPeriodization (t•realIntegerLatticePoint z)
  let σ := actualStockIntegerCircle z
  have h0 : γ 0=1 := by
    change actualTorusPeriodization ((0:ℝ)•(1:Fin 1→ℝ))=1
    rw [zero_smul,actualTorusPeriodization_zero]
  have hEq : (σ:G₁→G)∘γ=η := by
    funext t i
    exact actualStockIntegerCircle_period z t i
  have hσ := (actualStockIntegerCircle_smooth z).mdifferentiableAt (x:=γ 0) (by simp)
  have hc := hσ.hasMFDerivAt.comp (0:ℝ) (actualStockPeriodLine_hasMFDerivAt (1:Fin 1→ℝ))
  change HasMFDerivAt Iᵣ I ((σ:G₁→G)∘γ) 0
    ((mfderiv I₁ I (σ:G₁→G) (γ 0)).comp (ContinuousLinearMap.toSpanSingleton ℝ actualStockCirclePeriodGenerator)) at hc
  rw [h0,hEq] at hc
  have hf : HasMFDerivAt Iᵣ I η 0
      (ContinuousLinearMap.toSpanSingleton ℝ (actualStockPeriodExponentialJet (realIntegerLatticePoint z))) :=
    actualStockPeriodLine_hasMFDerivAt (realIntegerLatticePoint z)
  have he := congrArg (fun L:ℝ→L[ℝ]D↦L (1:ℝ)) (hc.mfderiv.symm.trans hf.mfderiv)
  change restrictionDerivative («D»:=D) (D':=D₁) σ ((1:ℝ)•actualStockCirclePeriodGenerator)=
    (1:ℝ)•actualStockPeriodExponentialJet (realIntegerLatticePoint z) at he
  simpa only [one_smul] using he

end CannasHarness.Chapter28ActualStockPeriodOneCircleRestriction
