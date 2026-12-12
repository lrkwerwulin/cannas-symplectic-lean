import CannasHarness.Chapter11ReebCoordinateConservation
import CannasHarness.Chapter10GrayFlowCoordinateRepair
import CannasHarness.Chapter18NativeCoordinateField
import CannasHarness.CodexAIGCChapter11Unnumbered
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact native preservation by a given Reeb flow

Cannas §11.1, print63/PDF71:b007. Proves the unchanged historical statement.
The all-time isotopy and its actual integral-curve equation are exactly the
premises printed with the claim; no completeness on arbitrary noncompact
manifolds is inferred. No spatial variation or preservation is supplied.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11ReebFlowPreservation
open Ch10GrayNativeContactCoordinates Ch10GrayNativeAtlasRepair
open Ch10GrayCoordinateVariationRepair Ch10GrayFlowCoordinateRepair
open Ch18NativeCoordinateField Ch11ReebCoordinateConservation
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The actual pulled-back covector evaluated on a fixed initial tangent. -/
def observed (α : Form E M 1) (ρ : Isotopy E M) (x : M) (v : E) (t : ℝ) : ℝ :=
  Form.eval₁ α (ρ.atTime t x) (mfderiv IE IE (ρ.atTime t) x v)

private theorem observed_eq_chart_germ (α : Form E M 1) (ρ : Isotopy E M) (x : M)
    (v : E) (t : ℝ) :
    let y := chartAt E x x
    let p := ρ.atTime t x
    let f := flowCoordinate ρ x p
    (observed α ρ x v) =ᶠ[𝓝 t] fun s =>
      chartCovector α p (f (s,y)) (dx f (s,y) (chartDerivative x x v)) := by
  let p := ρ.atTime t x
  let c := chartAt E p
  have hnear : ∀ᶠ s : ℝ in 𝓝 t, ρ.atTime s x ∈ c.source :=
    (isotopy_time_contMDiff ρ x).continuous.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds (mem_chart_source E p))
  filter_upwards [hnear] with s hs
  exact (flowCoordinate_eval₁ ρ α x p (mem_chart_source E x) hs v).symm

/-- The pullback coefficient has actual derivative zero at every real time.
The constant-one contraction is differentiated, rather than mistaken for
Gray's horizontal zero contraction. -/
theorem observed_hasDerivAt_zero [FiniteDimensional ℝ E] (α : Form E M 1)
    (hα : α.IsSmooth) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (ρ : Isotopy E M) (hFlow : IsFlowOf ρ R) (x : M) (v : E) (t : ℝ) :
    HasDerivAt (observed α ρ x v) 0 t := by
  let e := chartAt E x
  let y := e x
  let p := ρ.atTime t x
  let c := chartAt E p
  let f := flowCoordinate ρ x p
  let a := chartCovector α p
  let V := coordField R p
  let q : ℝ × E := (t,y)
  let w := chartDerivative x x v
  have hx : x ∈ e.source := mem_chart_source E x
  have hy : y ∈ e.target := e.map_source hx
  have hp : p ∈ c.source := mem_chart_source E p
  have hPoint : flowPoint ρ x q = p := congrArg (fun u : M => ρ.atTime t u) (e.left_inv hx)
  have hMap : f q = c p := congrArg (fun u : M => c u) hPoint
  have hr : f q ∈ c.target := c.map_source (hPoint.symm ▸ hp)
  have hF := flowCoordinate_contDiffAt ρ x p (z := q) hy (hPoint.symm ▸ hp)
  have hY : ∀ᶠ z : ℝ × E in 𝓝 q, z.2 ∈ e.target :=
    continuous_snd.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hy)
  have hC : ∀ᶠ z : ℝ × E in 𝓝 q, flowPoint ρ x z ∈ c.source :=
    (flowPoint_contMDiffAt ρ x (z := q) hy).continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds (hPoint.symm ▸ hp))
  have hODE : dt f =ᶠ[𝓝 q] fun z => V (f z) := by
    filter_upwards [hY,hC] with z hz hzc
    rcases z with ⟨s,u⟩
    let r := flowPoint ρ x (s,u)
    rw [flowCoordinate_dt ρ x p hz hzc]
    change chartDerivative (E := E) p r
      (show E from mfderiv IR IE (fun s' : ℝ => flowPoint ρ x (s',u)) s (1 : ℝ)) =
      chartDerivative (E := E) p (c.symm (c r)) (show E from R.atPoint (c.symm (c r)))
    rw [c.left_inv hzc]
    have hD := (hFlow (e.symm u) s).mfderiv
    have hVel := congrArg (fun A => A (1 : ℝ)) hD
    have hVel' : mfderiv IR IE (fun s' : ℝ => flowPoint ρ x (s',u)) s (1 : ℝ) =
        R.atPoint r := by
      change mfderiv IR IE (fun s' : ℝ => flowPoint ρ x (s',u)) s (1 : ℝ) =
        (1 : ℝ) • R.atPoint r at hVel
      simpa only [one_smul] using hVel
    exact congrArg (fun z : E => chartDerivative p r z) hVel'
  have hu : ContDiff ℝ ∞ (unbundleOne (E := E)) := (unbundleOne (E := E)).contDiff
  have ha : DifferentiableAt ℝ a (f q) :=
    (hu.contDiffAt.differentiableAt (by simp)).comp _
      (((hα p).contDiffAt (c.open_target.mem_nhds hr)).differentiableAt (by simp))
  have hv : DifferentiableAt ℝ V (f q) :=
    ((coordField_contDiffOn R p).contDiffAt (c.open_target.mem_nhds hr)).differentiableAt (by simp)
  have hInv {u : E} (hu : u ∈ c.target) (z : E) :
      chartInverseDerivative p u (chartDerivative p (c.symm u) z) = z := by
    have h := chartDerivative_left_inv p (c.map_target hu) z
    change chartInverseDerivative p (c (c.symm u)) (chartDerivative p (c.symm u) z) = z at h
    simpa only [c.right_inv hu] using h
  have hNorm : ∀ᶠ u : E in 𝓝 (f q), a u (V u) = 1 := by
    filter_upwards [show ∀ᶠ u : E in 𝓝 (f q), u ∈ c.target from c.open_target.mem_nhds hr] with u hu
    rw [chartCovector_eval]
    change Form.eval₁ α (c.symm u)
      (chartInverseDerivative p u (chartDerivative p (c.symm u) (show E from R.atPoint (c.symm u)))) = 1
    rw [hInv hu]
    exact (hR (c.symm u)).1
  have hRad (z : E) : dCoordinate a (f q) (V (f q)) z = 0 := by
    rw [chartExterior_eval α hα p hr]
    change Form.eval₂ α.exteriorDerivative (c.symm (f q))
      (chartInverseDerivative p (f q) (chartDerivative p (c.symm (f q))
        (show E from R.atPoint (c.symm (f q))))) (chartInverseDerivative p (f q) z) = 0
    rw [hInv hr]
    exact (hR (c.symm (f q))).2 _
  have hLocal := coordinate_pullback_hasDerivAt_zero a V f hF ha hv hODE 1 hNorm hRad w
  exact hLocal.congr_of_eventuallyEq (observed_eq_chart_germ α ρ x v t)

/-- The literal archived §11.1 claim, with its exact native flow premise.
No compactness, complete-flow existence theorem, or coordinate hypothesis
is added. -/
theorem reeb_flow_preserves_contact_form [FiniteDimensional ℝ E]
    (α : Form E M 1) (R : SmoothVectorField E M) (ρ : Isotopy E M) :
    reebFlowPreservesContactFormStatement α R ρ := by
  intro hα hR hFlow t
  funext x
  apply ContinuousAlternatingMap.ext
  intro args
  have hv : args = ![args 0] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [hv]
  change ((α (ρ.atTime t x)).compContinuousLinearMap (mfderiv IE IE (ρ.atTime t) x)) ![args 0] = _
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have htup : (mfderiv IE IE (ρ.atTime t) x) ∘ (![args 0] : Fin 1 → E) =
      ![mfderiv IE IE (ρ.atTime t) x (args 0)] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  apply (congrArg (α (ρ.atTime t x)) htup).trans
  change observed α ρ x (args 0) t = Form.eval₁ α x (args 0)
  have hD := observed_hasDerivAt_zero α hα.1 R hR ρ hFlow x (args 0)
  have he := is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
    (fun s => (hD s).deriv) t 0
  have h0 : (fun z : M => ρ.atTime 0 z) = id := funext ρ.starts
  change observed α ρ x (args 0) t = observed α ρ x (args 0) 0 at he
  rw [he]
  unfold observed
  change Form.eval₁ α ((fun z : M => ρ.atTime 0 z) x)
    (mfderiv IE IE (fun z : M => ρ.atTime 0 z) x (args 0)) = _
  rw [h0,mfderiv_id]
  rfl

#print axioms observed_hasDerivAt_zero
#print axioms reeb_flow_preserves_contact_form
end CannasHarness.Smooth.Ch11ReebFlowPreservation
