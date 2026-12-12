import CannasHarness.Chapter27ActualHW21OriginalSubgroupSymplecticComponents
import CannasHarness.Chapter27NativeCriticalFixedCircle
import CannasHarness.Chapter28ActualStockPeriodExponentialJet

/-! Literal normalized exponential of an arbitrary real direction of the
actual coordinate torus, including the zero and all irrational directions.
The critical locus is attached to the exact closed subgroup, without
assuming rationality or a subgroup chart. This bridge is not counted anew. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousLinearMap
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HW21RealHessian
open Ch27HW21ArbitraryFixed Ch27GeneralConvexity
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodActionJet

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "T" => K → Circle
local notation "V" => K → ℝ
local notation "B" => CircleProductModel K
local notation "IT" => 𝓘(ℝ,B)
local notation "IV" => 𝓘(ℝ,V)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance hw21FlowTorusAtlas : ChartedSpace B T := standardCircleProductChartedSpace K

def hw21RealLine (x : V) (t : ℝ) : T := actualStockPeriodExp (t • x)

omit [Fintype K] in
theorem hw21RealLine_zero (x : V) : hw21RealLine x 0 = 1 := by
  rw [hw21RealLine,zero_smul,actualStockPeriodExp_zero]

omit [Fintype K] in
theorem hw21RealLine_add (x : V) (s t : ℝ) :
    hw21RealLine x (s+t) = hw21RealLine x s * hw21RealLine x t := by
  rw [hw21RealLine,add_smul,actualStockPeriodExp_add]
  rfl

omit [Fintype K] in
theorem hw21RealLine_neg (x : V) (t : ℝ) :
    hw21RealLine x (-t) = (hw21RealLine x t)⁻¹ := by
  have h : hw21RealLine x (-t) * hw21RealLine x t = 1 := by
    rw [←hw21RealLine_add,neg_add_cancel,hw21RealLine_zero]
  exact eq_inv_of_mul_eq_one_left h

theorem hw21RealLine_smooth (x : V) : ContMDiff IR IT ∞ (hw21RealLine x) :=
  (actualStockPeriodExp_native_smooth (K := K)).comp
    (((contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)).smul contDiff_const).contMDiff)

theorem hw21RealLine_unitJet (x : V) :
    HasMFDerivAt IR IT (hw21RealLine x) 0 (toSpanSingleton ℝ (actualStockPeriodExponentialJet x)) := by
  let v : ℝ → V := fun t => t • x
  have hv : HasMFDerivAt IR IV v 0 (toSpanSingleton ℝ x) := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const x).hasFDerivAt).hasMFDerivAt
  have he : HasMFDerivAt IV IT (actualStockPeriodExp (K := K)) (v 0) (actualStockPeriodExponentialJet (K := K)) := by
    change HasMFDerivAt IV IT (actualStockPeriodExp (K := K)) ((0 : ℝ) • x) _
    rw [zero_smul]
    exact ((actualStockPeriodExp_native_smooth (K := K)).mdifferentiableAt (by simp)).hasMFDerivAt
  exact (he.comp 0 hv).congr_mfderiv (comp_toSpanSingleton _ _)

def hw21RealLineGroup (x : V) : Subgroup T where
  carrier := range (hw21RealLine x)
  one_mem' := ⟨0,hw21RealLine_zero x⟩
  mul_mem' := by
    rintro _ _ ⟨s,rfl⟩ ⟨t,rfl⟩
    exact ⟨s+t,hw21RealLine_add x s t⟩
  inv_mem' := by
    rintro _ ⟨s,rfl⟩
    exact ⟨-s,hw21RealLine_neg x s⟩

def hw21RealClosureGroup (x : V) : Subgroup T := (hw21RealLineGroup x).topologicalClosure

omit [Fintype K] in
theorem hw21RealClosureGroup_carrier (x : V) :
    (hw21RealClosureGroup x : Set T) = closure (range (hw21RealLine x)) := rfl

omit [Fintype K] in
theorem hw21RealLine_mem_closure (x : V) (t : ℝ) :
    hw21RealLine x t ∈ hw21RealClosureGroup x := subset_closure (mem_range_self t)

theorem hw21RealOrbit_unitJet (ψ : SmoothAction B T E M) (x : V) (p : M) :
    HasMFDerivAt IR IM (fun t : ℝ => ψ.action (hw21RealLine x t) p) 0
      (toSpanSingleton ℝ (ψ.fundamental (actualStockPeriodExponentialJet x) p)) := by
  let f : T → M := fun g => ψ.action g p
  have hf : ContMDiff IT IM ∞ f := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hF : HasMFDerivAt IT IM f (hw21RealLine x 0) (mfderiv IT IM f 1) := by
    rw [hw21RealLine_zero]
    exact (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  exact (hF.comp 0 (hw21RealLine_unitJet x)).congr_mfderiv (comp_toSpanSingleton _ _)

section geometry
variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem hw21RealOrbit_fixed_iff (ψ : SmoothAction B T E M) (x : V) (p : M) :
    ψ.fundamental (actualStockPeriodExponentialJet x) p = 0 ↔
      p ∈ hw21SubgroupFix ψ (hw21RealClosureGroup x) := by
  rw [hw21RealClosureGroup,hw21SubgroupFix_closure]
  let O : ℝ → M := fun t => ψ.action (hw21RealLine x t) p
  have hS : ContMDiff IR IM ∞ O :=
    ψ.smooth.comp ((hw21RealLine_smooth x).prodMk contMDiff_const)
  have hO0 : O 0 = p := by simp only [O,hw21RealLine_zero,ψ.one]
  constructor
  · intro h
    have hZ0 : HasMFDerivAt IR IM O 0 0 := by
      simpa only [h,toSpanSingleton_zero] using hw21RealOrbit_unitJet ψ x p
    have hZ (t : ℝ) : (mfderiv IR IM O t : ℝ →L[ℝ] E) = 0 := by
      let s : ℝ → ℝ := fun u => t+u
      let a : M → M := ψ.action (hw21RealLine x t)
      have hs0 : s 0 = t := add_zero _
      have hs : HasMFDerivAt IR IR s 0 (ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id (0:ℝ)).const_add t).hasMFDerivAt
      have hA : ContMDiff IM IM ∞ a := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
      have hq : MDifferentiableAt IR IM O (s 0) := hS.mdifferentiableAt (by simp)
      have hleft : (mfderiv IR IM (O ∘ s) 0 : ℝ →L[ℝ] E) =
          (mfderiv IR IM O t : ℝ →L[ℝ] E) := by
        have hd := (hq.hasMFDerivAt.comp 0 hs).mfderiv
        change (mfderiv IR IM (O ∘ s) 0 : ℝ →L[ℝ] E) =
          (show ℝ →L[ℝ] E from mfderiv IR IM O (s 0)).comp (ContinuousLinearMap.id ℝ ℝ) at hd
        rw [ContinuousLinearMap.comp_id] at hd
        let D : ℝ → (ℝ →L[ℝ] E) := fun u => mfderiv IR IM O u
        have hD : D (s 0) = D t := congrArg D hs0
        exact hd.trans hD
      have hright : (mfderiv IR IM (a ∘ O) 0 : ℝ →L[ℝ] E) = 0 := by
        have hd := ((hA.mdifferentiableAt (x := O 0) (by simp)).hasMFDerivAt.comp 0 hZ0).mfderiv
        simpa only [ContinuousLinearMap.comp_zero] using hd
      have he : O ∘ s = a ∘ O := by
        funext u
        change ψ.action (hw21RealLine x (t+u)) p = ψ.action (hw21RealLine x t) (O u)
        rw [hw21RealLine_add,ψ.mul]
      rw [← hleft,he,hright]
    have hloc := native_zero_derivative_locallyConstant O hS hZ
    rintro ⟨g,⟨t,ht⟩⟩
    change ψ.action g p = p
    rw [← ht]
    exact (hloc.apply_eq_of_preconnectedSpace t 0).trans hO0
  · intro h
    have he : O = fun _ : ℝ => p :=
      funext (fun t => h ⟨hw21RealLine x t,mem_range_self t⟩)
    have hd := (hw21RealOrbit_unitJet ψ x p).mfderiv
    change (mfderiv IR IM O 0 : ℝ →L[ℝ] E) =
      toSpanSingleton ℝ (ψ.fundamental (actualStockPeriodExponentialJet x) p) at hd
    rw [he,mfderiv_const] at hd
    have hEval := congrArg (fun L : ℝ →L[ℝ] E => L 1) hd.symm
    change (1:ℝ) • ψ.fundamental (actualStockPeriodExponentialJet x) p = (0:E) at hEval
    simpa only [one_smul] using hEval

variable [FiniteDimensional ℝ E]

theorem hw21RealMomentCritical_actual (ψ : SmoothAction B T E M) (w : SymplecticForm E M)
    (μ : M → B →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (x : V) (p : M) :
    (mfderiv IM IR (fun q : M => μ q (actualStockPeriodExponentialJet x)) p : E →L[ℝ] ℝ) = 0 ↔
      p ∈ hw21SubgroupFix ψ (hw21RealClosureGroup x) :=
  (moment_component_critical_iff ψ w μ hμ _ p).trans (hw21RealOrbit_fixed_iff ψ x p)

theorem hw21RealMomentCritical_set (ψ : SmoothAction B T E M) (w : SymplecticForm E M)
    (μ : M → B →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (x : V) :
    {p | (mfderiv IM IR (fun q : M => μ q (actualStockPeriodExponentialJet x)) p : E →L[ℝ] ℝ) = 0} =
      hw21SubgroupFix ψ (hw21RealClosureGroup x) := by
  ext p
  exact hw21RealMomentCritical_actual ψ w μ hμ x p
end geometry

#print axioms hw21RealLine_unitJet
#print axioms hw21RealClosureGroup_carrier
#print axioms hw21RealOrbit_fixed_iff
#print axioms hw21RealMomentCritical_set
end CannasHarness.Smooth.Ch27HW21RealHessian
