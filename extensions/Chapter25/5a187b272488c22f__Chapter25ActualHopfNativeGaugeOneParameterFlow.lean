import CannasHarness.Chapter25ActualHopfNativeGaugeInfinitesimal

/-! The jointly smooth actual one-parameter flow of the same smooth
base-profile gauge on the original round Hopf bundle, and its genuine
autonomous vertical field. The signed α derivative is inherited. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 240000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeGaugeOneParameterFlow
open Set Function
open CannasHarness.Chapter25ActualHopfNativeGaugeInfinitesimal
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas
open CannasHarness.Chapter24WeightedSupportCircle (Radian RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeVerticalKernel
open CannasHarness.Chapter25ActualHopfNativeConnectionSplit
open CannasHarness.Chapter25ActualHopfNativeSmoothHorizontal
open CannasHarness.Chapter25ActualHopfNativeGaugeClassification
open CannasHarness.Chapter25ActualHopfNativeGaugeConnection
open CannasHarness.Chapter25ActualHopfNativeCapConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
  actualHopfRadianGroupChartedSpace actualHopfRadianGroup_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IRT" => ModelWithCorners.prod IR IT
local notation "ITR" => ModelWithCorners.prod IT IR
local notation "IRR" => ModelWithCorners.prod IR IR

theorem actualHopfGaugeExp_zero (X : HopfS2 → ℝ) (b : HopfS2) :
    actualHopfGaugeExp X 0 b = 1 := by
  change Multiplicative.ofAdd ((0 * X b : ℝ) : Radian) = Multiplicative.ofAdd (0 : Radian)
  rw [zero_mul,AddCircle.coe_zero]

theorem actualHopfGaugeExp_add (X : HopfS2 → ℝ) (s t : ℝ) (b : HopfS2) :
    actualHopfGaugeExp X (s+t) b = actualHopfGaugeExp X s b * actualHopfGaugeExp X t b := by
  have h : (((s+t)*X b : ℝ) : Radian) =
      ((s*X b : ℝ) : Radian) + ((t*X b : ℝ) : Radian) := by
    rw [add_mul,AddCircle.coe_add]
  exact congrArg (fun r : Radian => Multiplicative.ofAdd r) h

/-- The genuine smooth one-parameter action on the original S³. -/
def actualHopfGaugeFlow (X : HopfS2 → ℝ) (t : ℝ) : HopfS3 → HopfS3 :=
  actualHopfGaugeAct (actualHopfGaugeExp X t)

theorem actualHopfGaugeFlow_joint_contMDiff (X : HopfS2 → ℝ) (hX : ContMDiff IB IR ∞ X) :
    ContMDiff IRT IT ∞ (fun p : ℝ × HopfS3 => actualHopfGaugeFlow X p.1 p.2) := by
  let x : ℝ × HopfS3 → ℝ := fun p => X (actualHopfRound p.2)
  let k : ℝ × HopfS3 → ℝ := fun p => p.1 * x p
  have hx : ContMDiff IRT IR ∞ x :=
    (hX.comp actualHopfRound_contMDiff).comp contMDiff_snd
  have hm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1*p.2) :=
    (show ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) from contDiff_fst).mul
      (show ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ) from contDiff_snd)
  have hf : ContMDiff IRT IR ∞ (Prod.fst : ℝ × HopfS3 → ℝ) := contMDiff_fst
  have hPair : ContMDiff IRT 𝓘(ℝ,ℝ × ℝ) ∞ (fun p : ℝ × HopfS3 => (p.1,x p)) :=
    hf.prodMk_space hx
  have hk : ContMDiff IRT IR ∞ k := hm.contMDiff.comp hPair
  have hP : ContMDiff IRT ITR ∞ (fun p : ℝ × HopfS3 => (p.2,k p)) :=
    contMDiff_snd.prodMk hk
  change ContMDiff IRT IT ∞ (actualHopfJointRadianOrbit ∘ fun p : ℝ × HopfS3 => (p.2,k p))
  exact actualHopfJointRadianOrbit_contMDiff.comp hP

theorem actualHopfGaugeFlow_zero (X : HopfS2 → ℝ) : actualHopfGaugeFlow X 0 = id := by
  have he : actualHopfGaugeExp X 0 = (fun _ : HopfS2 => (1 : RadianGroup)) :=
    funext (actualHopfGaugeExp_zero X)
  rw [actualHopfGaugeFlow,he,actualHopfGaugeAct_one]

theorem actualHopfGaugeFlow_add (X : HopfS2 → ℝ) (s t : ℝ) :
    actualHopfGaugeFlow X (s+t) = actualHopfGaugeFlow X s ∘ actualHopfGaugeFlow X t := by
  change actualHopfGaugeAct (actualHopfGaugeExp X (s+t)) =
    actualHopfGaugeAct (actualHopfGaugeExp X s) ∘ actualHopfGaugeAct (actualHopfGaugeExp X t)
  exact (congrArg actualHopfGaugeAct (funext (actualHopfGaugeExp_add X s t))).trans
    (actualHopfGaugeAct_mul (actualHopfGaugeExp X s) (actualHopfGaugeExp X t))

theorem actualHopfGaugeFlow_symm (X : HopfS2 → ℝ) (hX : ContMDiff IB IR ∞ X) (t : ℝ) :
    ((actualHopfGaugeAtTime X hX t).symm : HopfS3 → HopfS3) =
      actualHopfGaugeFlow X (-t) := by
  let E := actualHopfGaugeAtTime X hX t
  have hF : (E : HopfS3 → HopfS3) = actualHopfGaugeFlow X t := rfl
  funext z
  apply E.injective
  have he : actualHopfGaugeFlow X (t+(-t)) = id := by
    rw [add_neg_cancel,actualHopfGaugeFlow_zero]
  have hg : z = actualHopfGaugeFlow X t (actualHopfGaugeFlow X (-t) z) :=
    congrFun (he.symm.trans (actualHopfGaugeFlow_add X t (-t))) z
  exact (Diffeomorph.apply_symm_apply E z).trans
    (hg.trans (congrFun hF (actualHopfGaugeFlow X (-t) z)).symm)

theorem actualHopfGaugeFlow_over_base (X : HopfS2 → ℝ) (t : ℝ) (z : HopfS3) :
    actualHopfRound (actualHopfGaugeFlow X t z) = actualHopfRound z :=
  actualHopfGaugeAct_over_base (actualHopfGaugeExp X t) z

private theorem flowTrace_as_orbit (X : HopfS2 → ℝ) (z : HopfS3) :
    (fun t : ℝ => actualHopfGaugeFlow X t z) =
      actualHopfRadianOrbit z ∘ (fun t : ℝ => X (actualHopfRound z)*t) := by
  funext t
  let r : ℝ := X (actualHopfRound z)
  change rotate (Multiplicative.ofAdd ((t*r : ℝ) : Radian)) z =
    rotate (Multiplicative.ofAdd ((r*t : ℝ) : Radian)) z
  rw [mul_comm t r]

/-- The original one-parameter change of total-space points has the
actual vertical generator multiplied by X at its original base point. -/
theorem actualHopfGaugeFlow_generator_at_zero (X : HopfS2 → ℝ) (z : HopfS3) :
    mfderiv IR IT (fun t : ℝ => actualHopfGaugeFlow X t z) 0 (1 : ℝ) =
      ((· • ·) : ℝ → X3 → X3) (X (actualHopfRound z)) (actualHopfVerticalGenerator z) := by
  let r : ℝ := X (actualHopfRound z)
  let γ := actualHopfRadianOrbit z
  let k := fun t : ℝ => r*t
  have h : (fun t : ℝ => actualHopfGaugeFlow X t z) = γ ∘ k :=
    flowTrace_as_orbit X z
  have hL : HasFDerivAt k (r • ContinuousLinearMap.id ℝ ℝ) 0 :=
    (r • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
  have hD : MDifferentiableAt IR IR k 0 := hL.hasMFDerivAt.mdifferentiableAt
  have hγ : MDifferentiableAt IR IT γ (0 : ℝ) :=
    (actualHopfRadianOrbit_contMDiff z).mdifferentiableAt (by simp)
  have hz : k 0 = 0 := mul_zero r
  have hC := mfderiv_comp_apply_of_eq (f := k) (g := γ) (0 : ℝ) hγ hD hz (1 : ℝ)
  rw [h]
  refine hC.trans ?_
  have hl : mfderiv IR IR k 0 (1 : ℝ) = r • (1 : ℝ) :=
    congrArg (fun L : ℝ →L[ℝ] ℝ => L (1 : ℝ)) hL.hasMFDerivAt.mfderiv
  let L : ℝ →L[ℝ] X3 := mfderiv IR IT γ 0
  change L (mfderiv IR IR k 0 (1 : ℝ)) = r • L (1 : ℝ)
  exact (congrArg L hl).trans (L.map_smul r (1 : ℝ))

/-- The same one-parameter maps integrate the actual autonomous
vertical field, at every supplied time, not merely at the identity. -/
theorem actualHopfGaugeFlow_generator (X : HopfS2 → ℝ)
    (t : ℝ) (z : HopfS3) :
    mfderiv IR IT (fun s : ℝ => actualHopfGaugeFlow X s z) t (1 : ℝ) =
      ((· • ·) : ℝ → X3 → X3) (X (actualHopfRound (actualHopfGaugeFlow X t z)))
        (actualHopfVerticalGenerator (actualHopfGaugeFlow X t z)) := by
  let γ : ℝ → HopfS3 := fun s => actualHopfGaugeFlow X s z
  let e : ℝ → ℝ := fun s => t+s
  let q := actualHopfGaugeFlow X t z
  let r : ℝ := X (actualHopfRound z)
  let k : ℝ → ℝ := fun s => r*s
  have hK : ContMDiff IR IR ∞ k :=
    (r • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ).contDiff.contMDiff
  have hO : ContMDiff IR IT ∞ (actualHopfRadianOrbit z ∘ k) :=
    (actualHopfRadianOrbit_contMDiff z).comp hK
  have hEq : γ = actualHopfRadianOrbit z ∘ k := flowTrace_as_orbit X z
  have hγ : ContMDiff IR IT ∞ γ := hEq.symm ▸ hO
  have hd : HasFDerivAt e (ContinuousLinearMap.id ℝ ℝ) 0 :=
    (hasFDerivAt_id (0 : ℝ)).const_add t
  have he : e 0 = t := add_zero t
  have hm : MDifferentiableAt IR IR e 0 := hd.hasMFDerivAt.mdifferentiableAt
  have hD := mfderiv_comp_apply_of_eq (f := e) (g := γ) (0 : ℝ)
    (hγ.mdifferentiableAt (x := t) (by simp)) hm he (1 : ℝ)
  have hU : mfderiv IR IR e 0 (1 : ℝ) = (1 : ℝ) :=
    congrArg (fun L : ℝ →L[ℝ] ℝ => L (1 : ℝ)) hd.hasMFDerivAt.mfderiv
  have hC : γ ∘ e = (fun s : ℝ => actualHopfGaugeFlow X s q) := by
    funext s
    change actualHopfGaugeFlow X (t+s) z = actualHopfGaugeFlow X s q
    rw [add_comm t s]
    exact congrFun (actualHopfGaugeFlow_add X s t) z
  rw [hC] at hD
  have hJ := actualHopfGaugeFlow_generator_at_zero X q
  exact (congrArg (fun u : ℝ => mfderiv IR IT γ t u) hU).symm.trans
    (hD.symm.trans hJ)

#print axioms actualHopfGaugeFlow_joint_contMDiff
#print axioms actualHopfGaugeFlow_add
#print axioms actualHopfGaugeFlow_symm
#print axioms actualHopfGaugeFlow_generator_at_zero
#print axioms actualHopfGaugeFlow_generator

end CannasHarness.Chapter25ActualHopfNativeGaugeOneParameterFlow
