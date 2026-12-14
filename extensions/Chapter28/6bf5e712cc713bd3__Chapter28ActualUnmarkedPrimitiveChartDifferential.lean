import CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualUnmarkedPrimitiveChartDifferential
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualStockStabilizerNativeKernel
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner

variable {K N E M : Type} [Fintype K] [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "G" => (N → Circle)
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N
local instance phaseAtlas : ChartedSpace (CircleProductModel K) T := standardCircleProductChartedSpace K

/-- Literal infinitesimal native tangent action of the true
primitive line, calculated in the original ambient tangent frame. -/
def actualUnmarkedPrimitiveCircleLinearization
    (ψ : SmoothAction D G E M) (p : M) (a : K → N → ℤ) (k : K) : E →L[ℝ] E :=
  deriv (fun t : ℝ ↦ (mfderiv Iₘ Iₘ
    (ψ.action (actualOriginalStockCircleLine (realIntegerLatticePoint (a k)) t)) p : E →L[ℝ] E)) 0

/-- The actual original native derivative curve really has the
named continuous-linear-map derivative at time zero. Smoothness
is on its true p-fixed monomial parameter, not on a fitted model. -/
theorem actualUnmarkedPrimitiveCircleLinearization_hasDerivAt
    (ψ : SmoothAction D G E M) (p : M) (a : K → N → ℤ)
    (hp : ∀ t : T, ψ.action (actualIntegerArrayMonomial a t) p = p) (k : K) (u : E) :
    HasDerivAt (fun t : ℝ ↦ (mfderiv Iₘ Iₘ
      (ψ.action (actualOriginalStockCircleLine (realIntegerLatticePoint (a k)) t)) p : E →L[ℝ] E) u)
      (actualUnmarkedPrimitiveCircleLinearization ψ p a k u) 0 := by
  let θ := actualUnmarkedOriginalPhaseAction ψ a
  let hpθ : ∀ t : T, θ.action t p = p := hp
  let ρ := actualStockOriginalTangentHom θ p hpθ
  let R : ℝ → (E →L[ℝ] E) := fun t ↦ ρ (actualOriginalStockCircleLine (Pi.basisFun ℝ K k) t)
  have hs : ContDiff ℝ ∞ R :=
    ((actualStockOriginalTangentHom_contMDiff θ p hpθ).comp
      (actualOriginalStockCircleLine_smooth (Pi.basisFun ℝ K k))).contDiff
  have hEq : R = fun t : ℝ ↦ (mfderiv Iₘ Iₘ
      (ψ.action (actualOriginalStockCircleLine (realIntegerLatticePoint (a k)) t)) p : E →L[ℝ] E) := by
    funext t
    change (mfderiv Iₘ Iₘ (ψ.action
      (actualIntegerArrayMonomial a (actualOriginalStockCircleLine (Pi.basisFun ℝ K k) t))) p : E →L[ℝ] E) = _
    rw [actualUnmarkedPrimitiveMonomial_period_line]
  have hR := (hs.differentiable (by simp) (0 : ℝ)).hasDerivAt
  rw [hEq] at hR
  exact (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hR

/-- Differentiated exact original Bochner equivariance: the
fundamental field of the original ambient period direction is
the exact linearized field throughout the genuine open chart. -/
theorem actualUnmarkedPrimitive_chart_fundamental
    (ψ : SmoothAction D G E M) (p : M) (a : K → N → ℤ)
    (hp : ∀ t : T, ψ.action (actualIntegerArrayMonomial a t) p = p)
    (e : PartialDiffeomorph Iₘ Iₘ M E ∞)
    (hEquiv : ∀ q ∈ e.source, ∀ t : T,
      e (ψ.action (actualIntegerArrayMonomial a t) q) =
        (mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p : E →L[ℝ] E) (e q))
    (k : K) (q : M) (hq : q ∈ e.source) :
    (mfderiv Iₘ Iₘ e q : E →L[ℝ] E) (ψ.fundamental (actualUnmarkedPrimitiveAmbientVelocity a k) q) =
      actualUnmarkedPrimitiveCircleLinearization ψ p a k (e q) := by
  let g := actualOriginalStockCircleLine (realIntegerLatticePoint (a k))
  let c (t : ℝ) := ψ.action (g t) q
  have hq0 : c 0 = q := by simp only [c,g,actualOriginalStockCircleLine_zero,ψ.one]
  have he : HasMFDerivAt Iₘ Iₘ e (c 0) (mfderiv Iₘ Iₘ e q) := by
    rw [hq0]
    exact (((e.contMDiffOn_toFun q hq).contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hc : HasMFDerivAt Iᵣ Iₘ c 0
      (ContinuousLinearMap.toSpanSingleton ℝ (ψ.fundamental (actualUnmarkedPrimitiveAmbientVelocity a k) q)) :=
    actualUnmarkedAmbientCircleAction_hasJet ψ q (realIntegerLatticePoint (a k))
  have h1 := (he.comp (0 : ℝ) hc).hasFDerivAt.hasDerivAt
  have h2 := actualUnmarkedPrimitiveCircleLinearization_hasDerivAt ψ p a hp k (e q)
  have heq : (e ∘ c) =
      fun t : ℝ ↦ (mfderiv Iₘ Iₘ (ψ.action (g t)) p : E →L[ℝ] E) (e q) := by
    funext t
    have ht := hEquiv q hq (actualOriginalStockCircleLine (Pi.basisFun ℝ K k) t)
    rw [actualUnmarkedPrimitiveMonomial_period_line] at ht
    exact ht
  change HasDerivAt (e ∘ c)
    (((mfderiv Iₘ Iₘ e q : E →L[ℝ] E).comp
      (ContinuousLinearMap.toSpanSingleton ℝ (ψ.fundamental (actualUnmarkedPrimitiveAmbientVelocity a k) q))) 1) 0 at h1
  rw [heq] at h1
  have h := h1.deriv.symm.trans h2.deriv
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using h

variable [FiniteDimensional ℝ E]

/-- On the real inverse chart, the native differential of the
actual moment component is contraction by the actual linearized
field with the literal original pulled-back form. -/
theorem actualUnmarkedPrimitive_chart_moment_differential
    (ψ : SmoothAction D G E M) (p : M) (a : K → N → ℤ)
    (hp : ∀ t : T, ψ.action (actualIntegerArrayMonomial a t) p = p)
    (Ω : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ)
    (e : PartialDiffeomorph Iₘ Iₘ M E ∞)
    (hEquiv : ∀ q ∈ e.source, ∀ t : T,
      e (ψ.action (actualIntegerArrayMonomial a t) q) =
        (mfderiv Iₘ Iₘ (ψ.action (actualIntegerArrayMonomial a t)) p : E →L[ℝ] E) (e q))
    (k : K) (y : E) (hy : y ∈ e.target) (w : E) :
    fderiv ℝ (fun y' : E ↦ μ (e.symm y') (actualUnmarkedPrimitiveAmbientVelocity a k)) y w =
      (Form.pullback (E := E) e.symm Ω.form y) ![actualUnmarkedPrimitiveCircleLinearization ψ p a k y,w] := by
  let q := e.symm y
  let Y := actualUnmarkedPrimitiveCircleLinearization ψ p a k
  let v := actualUnmarkedPrimitiveAmbientVelocity a k
  let A : E →L[ℝ] E := mfderiv Iₘ Iₘ e.symm y
  let dH : E →L[ℝ] ℝ := mfderiv Iₘ Iᵣ (fun q' : M ↦ μ q' v) q
  have hq : q ∈ e.source := e.map_target hy
  have hMd : e.toOpenPartialHomeomorph.MDifferentiable Iₘ Iₘ :=
    ⟨e.contMDiffOn_toFun.mdifferentiableOn (by simp),e.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  have hd := actualUnmarkedPrimitive_chart_fundamental ψ p a hp e hEquiv k q hq
  have hqTarget : e q = y := e.right_inv hy
  rw [hqTarget] at hd
  have hh := congrArg (fun L : E →L[ℝ] E ↦ L (ψ.fundamental v q)) (hMd.symm_comp_deriv hq)
  change (mfderiv Iₘ Iₘ e.symm (e q) : E →L[ℝ] E)
    ((mfderiv Iₘ Iₘ e q : E →L[ℝ] E) (ψ.fundamental v q)) = ψ.fundamental v q at hh
  rw [hqTarget,hd] at hh
  have hS : ContMDiff Iₘ Iᵣ ∞ (fun q' : M ↦ μ q' v) := hμ.smooth.clm_apply contMDiff_const
  have hInv : HasMFDerivAt Iₘ Iₘ e.symm y A :=
    (((e.contMDiffOn_invFun y hy).contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hD : HasMFDerivAt Iₘ Iᵣ (fun q' : M ↦ μ q' v) q dH :=
    (hS.mdifferentiableAt (x := q) (by simp)).hasMFDerivAt
  have hcomp := (hD.comp y hInv).hasFDerivAt.fderiv
  have hStep : fderiv ℝ (fun y' : E ↦ μ (e.symm y') v) y w = dH (A w) :=
    congrArg (fun L : E →L[ℝ] ℝ ↦ L w) hcomp
  have hHam : dH (A w) = Form.eval₂ Ω.form q (ψ.fundamental v q) (A w) :=
    hμ.hamiltonian v q (A w)
  rw [hStep,hHam]
  change Ω.form q ![ψ.fundamental v q,A w] = Ω.form q (fun j ↦ A (![Y y,w] j))
  have hh' : A (Y y) = ψ.fundamental v q := hh
  rw [←hh']
  apply congrArg (Ω.form q)
  funext j
  fin_cases j <;> rfl

#print axioms actualUnmarkedPrimitiveCircleLinearization_hasDerivAt
#print axioms actualUnmarkedPrimitive_chart_fundamental
#print axioms actualUnmarkedPrimitive_chart_moment_differential
end CannasHarness.Chapter28ActualUnmarkedPrimitiveChartDifferential
