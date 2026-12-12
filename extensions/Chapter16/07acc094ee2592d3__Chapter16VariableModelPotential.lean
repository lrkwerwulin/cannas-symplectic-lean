import CannasHarness.Chapter16RealPotentialNormalization
import CannasHarness.Chapter16RealPrimitiveDbarClosed

/-! Genuine arbitrary-variable real(1,1) local potential on any actual
finite-dimensional complex normed model. A true global smooth cutoff
extension is constructed for later local chart transport. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch16VariableModelPotential
open Ch16NativeDbarProjection Ch16NativeDbarDictionary Ch16NativeDolbeaultFiniteSpace
open Ch16RealPotentialNormalization Ch16RealPrimitiveDbarClosed Ch16ConstantLevi Ch13MetricChartCutoff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A genuine globally smooth scalar extension which agrees with the
original local scalar on a neighborhood. No extension witness is supplied. -/
theorem exists_smooth_scalar_extension (g : E → ℝ) {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (p : E) (hp : p ∈ U) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ h =ᶠ[𝓝 p] g := by
  obtain ⟨β,hβ,hβK,hβU,hβOne⟩ := exists_contDiff_cutoff hU hp
  let h (x : E) := β x * g x
  have hh : ContDiff ℝ ∞ h := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact hβ.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds hx))
    · have ht : x ∉ tsupport β := fun h => hx (hβU h)
      have heq : h =ᶠ[𝓝 x] (fun _ : E => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds ht] with y hy
        change β y * g y = 0
        rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  refine ⟨h,hh,?_⟩
  filter_upwards [hβOne] with x hx
  change β x * g x = g x
  rw [hx,one_mul]

/-- Every actual smooth closed real(1,1) form in a finite-dimensional
complex normed coordinate model has a genuine local potential in the EXACT
historical1/4 d d^c convention. The chosen potential is globally C∞, using
an actually constructed compact cutoff, not a global-extension premise. -/
theorem exists_ball_variable_model_potential
    (W : E → E [⋀^Fin 2]→L[ℝ] ℝ) {O : Set E} (hO : IsOpen O)
    (hW : ContDiffOn ℝ ∞ W O) (hClosed : ∀ x ∈ O, extDeriv W x = 0)
    (hInv : ∀ x ∈ O, ∀ v w, W x ![standardJ v,standardJ w] = W x ![v,w])
    (p : E) (hp : p ∈ O) :
    ∃ r : ℝ, 0 < r ∧ ball p r ⊆ O ∧ ∃ rho : E → ℝ, ContDiff ℝ ∞ rho ∧
      ∀ x ∈ ball p r, W x = potentialForm (constantJ standardJ standardJ_square) rho x := by
  obtain ⟨s,hs,hsO,hl,_,hRealPrimitive,_,hAnti,hProjection⟩ :=
    exists_ball_realPrimitive_dbarClosed standardJ standardJ_square W hO hW hClosed hInv p hp
  let l := realPrimitive W p
  let a (x : E) := barCovectorOperator standardJ (l x)
  have ha : ContDiffOn ℝ ∞ a (ball p s) :=
    (barCovectorOperator standardJ).contDiff.comp_contDiffOn hl
  have hAntiA (x : E) (hx : x ∈ ball p s) (v : E) :
      a x (Complex.I • v) = -Complex.I * a x v := hAnti x hx v
  have hClosedA (x : E) (hx : x ∈ ball p s) :
      projection02 standardJ (extDeriv (oneForm a) x) = 0 := hProjection x hx
  obtain ⟨V,hV,hpV,hVs,f,hf,hBar⟩ :=
    exists_local_covector_primitive_finite a isOpen_ball ha hAntiA hClosedA p (mem_ball_self hs)
  have hlV := hl.mono hVs
  have hPotential (x : E) (hx : x ∈ V) :
      W x = potentialForm (constantJ standardJ standardJ_square) (potentialScalar f) x := by
    rw [← hRealPrimitive x (hVs hx)]
    exact real_primitive_potential l f hV hlV hf hBar x hx
  have hRho : ContDiffOn ℝ ∞ (potentialScalar f) V :=
    (Complex.imCLM.contDiff.comp_contDiffOn hf).const_smul (4 : ℝ)
  obtain ⟨rho,hrho,hNear⟩ := exists_smooth_scalar_extension (potentialScalar f) hV hRho p hpV
  have hHess := (hNear.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hPotNear : (show E → E [⋀^Fin 2]→L[ℝ] ℝ from
      potentialForm (constantJ standardJ standardJ_square) rho) =ᶠ[𝓝 p]
      (show E → E [⋀^Fin 2]→L[ℝ] ℝ from
        potentialForm (constantJ standardJ standardJ_square) (potentialScalar f)) := by
    filter_upwards [hV.mem_nhds hpV,hHess] with x hx hDx
    ext vs
    let v := vs 0
    let w := vs 1
    have hvs : vs = ![v,w] := by funext i; fin_cases i <;> rfl
    rw [hvs]
    change Form.eval₂ (potentialForm (constantJ standardJ standardJ_square) rho) x v w =
      Form.eval₂ (potentialForm (constantJ standardJ standardJ_square) (potentialScalar f)) x v w
    rw [potential_pair standardJ standardJ_square _ x hrho.contDiffAt,
      potential_pair standardJ standardJ_square _ x (hRho.contDiffAt (hV.mem_nhds hx)),hDx]
  have hEq : ∀ᶠ x in 𝓝 p, x ∈ O ∧ W x = potentialForm (constantJ standardJ standardJ_square) rho x := by
    filter_upwards [hV.mem_nhds hpV,hPotNear] with x hx hEqx
    exact ⟨hsO (hVs hx),(hPotential x hx).trans hEqx.symm⟩
  obtain ⟨r,hr,hrBall⟩ := Metric.mem_nhds_iff.mp hEq
  exact ⟨r,hr,(fun x hx => (hrBall hx).1),rho,hrho,(fun x hx => (hrBall hx).2)⟩

#print axioms exists_smooth_scalar_extension
#print axioms exists_ball_variable_model_potential
end CannasHarness.Smooth.Ch16VariableModelPotential
