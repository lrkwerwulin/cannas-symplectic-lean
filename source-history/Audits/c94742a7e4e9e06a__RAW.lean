import CannasHarness.Chapter27ActualHW21RealMomentHessianKernel
/-! Independent exact source scope: arbitrary REAL moment direction,
actual one-parameter closure and actual second derivative kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27HW21ArbitraryFixed
open CannasHarness.Smooth.Ch27HW21OriginalFixed
open CannasHarness.Smooth.Ch27HW21RealHessian
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {K E M : Type} [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "T" => (K → Circle)
local notation "B" => CircleProductModel K
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance : ChartedSpace B T := standardCircleProductChartedSpace K

theorem rawOriginalHW21_3_RealCriticalHessian
    (ψ : SmoothAction B T E M)
    (w : SymplecticForm E M) (μ : M → B →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (X : B) :
    ∃ x : K → ℝ, actualStockPeriodExponentialJet x = X ∧
      {p | (mfderiv IM IR (fun q : M => μ q X) p : E →L[ℝ] ℝ) = 0} =
        {p : M | ∀ g ∈ closure (Set.range (fun t : ℝ => fun i : K =>
          Circle.exp (2 * Real.pi * (t * x i)))), ψ.action g p = p} ∧
      ∀ (p : M) (_hc : (mfderiv IM IR (fun q : M => μ q X) p : E →L[ℝ] ℝ) = 0),
        ∃ C : PartialDiffeomorph IM IM M E ∞, p ∈ C.source ∧ C p = 0 ∧
          (mfderiv IM IM C p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E ∧
          ∀ u : E, fderiv ℝ (fderiv ℝ (fun y : E => μ (C.symm y) X)) 0 u = 0 ↔
            ∀ g ∈ closure (Set.range (fun t : ℝ => fun i : K =>
              Circle.exp (2 * Real.pi * (t * x i)))), (mfderiv IM IM (ψ.action g) p : E →L[ℝ] E) u = u := by
  obtain ⟨x,rfl⟩ := (actualStockPeriodExponentialJet_bijective (K := K)).2 X
  let S : Set T := closure (Set.range (fun t : ℝ => fun i : K =>
    Circle.exp (2 * Real.pi * (t * x i))))
  have hS : (hw21RealClosureGroup x : Set T) = S := hw21RealClosureGroup_carrier x
  have hS1 (g : T) : g ∈ hw21RealClosureGroup x ↔ g ∈ S := by
    change g ∈ (hw21RealClosureGroup x : Set T) ↔ g ∈ S
    rw [hS]
  refine ⟨x,rfl,?_,?_⟩
  · rw [hw21RealMomentCritical_set ψ w μ hμ x]
    ext p
    change (p ∈ hw21SubgroupFix ψ (hw21RealClosureGroup x)) ↔ ∀ g ∈ S, ψ.action g p = p
    constructor
    · intro hp g hg
      exact hp ⟨g,(hS1 g).mpr hg⟩
    · intro hp g
      exact hp g.val ((hS1 g.val).mp g.property)
  · intro p hc
    obtain ⟨C,hp,hC,_,hd,_,hker⟩ := hw21RealMomentHessianKernel ψ w μ hμ x p hc
    refine ⟨C,hp,hC,hd,?_⟩
    intro u
    have he : (fderiv ℝ (fderiv ℝ (fun y : E => μ (C.symm y) (actualStockPeriodExponentialJet x))) 0 u = 0) ↔
        u ∈ hw21SubgroupFixedTangent ψ (hw21RealClosureGroup x) p := by
      change u ∈ (fderiv ℝ (fderiv ℝ
        (fun y : E => μ (C.symm y) (actualStockPeriodExponentialJet x))) 0).ker ↔ _
      rw [hker]
    change (fderiv ℝ (fderiv ℝ
      (fun y : E => μ (C.symm y) (actualStockPeriodExponentialJet x))) 0 u = 0) ↔
        ∀ g ∈ S, (mfderiv IM IM (ψ.action g) p : E →L[ℝ] E) u = u
    constructor
    · intro hu g hg
      exact he.mp hu ⟨g,(hS1 g).mpr hg⟩
    · intro hu
      apply he.mpr
      intro g
      exact hu g.val ((hS1 g.val).mp g.property)

theorem rawOriginalHW21_3_RealCriticalTangent
    (ψ : SmoothAction B T E M)
    (w : SymplecticForm E M) (μ : M → B →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ) (x : K → ℝ)
    (p : M) (hc : (mfderiv IM IR (fun q : M => μ q (actualStockPeriodExponentialJet x)) p : E →L[ℝ] ℝ) = 0) :
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    let G := hw21RealClosureGroup x
    let p' : HW21OriginalFix ψ G := ⟨p,(hw21RealMomentCritical_actual ψ w μ hμ x p).mp hc⟩
    letI := hw21ComponentChartedSpace ψ G p'
    let q : HW21FixedComponent ψ G p' := ⟨p',mem_connectedComponent⟩
    ∃ C : PartialDiffeomorph IM IM M E ∞, p ∈ C.source ∧ C p = 0 ∧
      (mfderiv IM IM C p : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E ∧
      (fderiv ℝ (fderiv ℝ (fun y : E => μ (C.symm y) (actualStockPeriodExponentialJet x))) 0).ker =
        (mfderiv 𝓘(ℝ,HW21FixedSpace ψ G p'.val) IM
          (hw21ComponentInclusion ψ G p') q).toLinearMap.range := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact hw21RealMomentHessian_is_original_component_tangent ψ w μ hμ x p hc

#print axioms rawOriginalHW21_3_RealCriticalHessian
#print axioms rawOriginalHW21_3_RealCriticalTangent
