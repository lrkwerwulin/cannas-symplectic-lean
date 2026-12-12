import CannasHarness.Chapter28ActualNativeComparisonPencilWindow

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeComparisonInvariantPencil
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07TwoFormNondegenerateOpen
open CannasHarness.Chapter28ActualMomentRestrictionAlongTorus
open CannasHarness.Chapter28ActualHamiltonianComparisonInvariant
open CannasHarness.Chapter28ActualLocalNativeComparisonSmooth
open CannasHarness.Chapter28ActualLocalNativeComparisonClosed
open CannasHarness.Chapter28ActualNativeComparisonPencilCoefficients
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow

variable {E F M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "unitTime" => (Icc (0:ℝ) 1)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Actual local affine linearity of the exterior derivative in
the original native differentiable coefficient fields. -/
theorem actualNativeExterior_add_smul_at {k:ℕ}
    (A B:Form E M k) (p:M) (t:ℝ)
    (hA:DifferentiableWithinAt ℝ (Form.inChart A p) (chartAt E p).target ((chartAt E p) p))
    (hB:DifferentiableWithinAt ℝ (Form.inChart B p) (chartAt E p).target ((chartAt E p) p)) :
    Form.exteriorDerivative (A+t•B) p=Form.exteriorDerivative A p+t•Form.exteriorDerivative B p := by
  let c := chartAt E p
  let y := c p
  let d : E→L[ℝ]E := mfderiv I₀ I₀ c p
  let a := Form.inChart A p
  let b := Form.inChart B p
  have hU : UniqueDiffWithinAt ℝ c.target y :=
    c.open_target.uniqueDiffWithinAt (c.map_source (mem_chart_source E p))
  have he : Form.inChart (A+t•B) p=(fun x:E↦a x+t•b x) := by
    funext u
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  have hb : DifferentiableWithinAt ℝ (fun x:E↦t•b x) c.target y := hB.const_smul t
  have h : extDerivWithin (Form.inChart (A+t•B) p) c.target y=
      extDerivWithin a c.target y+t•extDerivWithin b c.target y := by
    rw [he,extDerivWithin_fun_add hU hA hb,extDerivWithin_fun_smul t b hU]
  change (extDerivWithin (Form.inChart (A+t•B) p) c.target y).compContinuousLinearMap d=
    (extDerivWithin a c.target y).compContinuousLinearMap d+
      t•(extDerivWithin b c.target y).compContinuousLinearMap d
  rw [h]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem actualNativeComparisonAffinePencil_closed_at
    (C:PartialDiffeomorph I₀ I₁ M N ∞) (A:SymplecticForm E M) (B:SymplecticForm F N)
    (p:M) (hp:p∈C.source) (t:ℝ) :
    Form.exteriorDerivative (actualNativeComparisonAffinePencil C A.form B.form t) p=0 := by
  let Δ : Form E M 2 := Form.pullback (C:M→N) B.form-A.form
  let c := chartAt E p
  let y := c p
  let W := actualNativeCoefficientDomain (E:=E) C.source p
  have hcs : p∈c.source := mem_chart_source E p
  have hy : y∈c.target := c.map_source hcs
  have hU : c.symm y∈C.source := (c.left_inv hcs).symm ▸ hp
  have hyW : y∈W := ⟨hy,hU⟩
  have hS : ContDiffOn ℝ ∞ (Form.inChart Δ p) W :=
    actualNativeComparisonDifference_coefficients_smooth C A.form B.form A.isSymplectic.1 B.isSymplectic.1 p
  have hd : DifferentiableWithinAt ℝ (Form.inChart Δ p) c.target y :=
    ((hS y hyW).contDiffAt ((actualNativeCoefficientDomain_open C.source C.open_source p).mem_nhds hyW)
      |>.differentiableAt (by simp)).differentiableWithinAt
  have ha : DifferentiableWithinAt ℝ (Form.inChart A.form p) c.target y :=
    (A.isSymplectic.1 p y hy).differentiableWithinAt (by simp)
  have hD : Form.exteriorDerivative Δ p=0 :=
    (actualNativeSymplecticComparisonDifference_smooth_closed C A B).2 p hp
  change Form.exteriorDerivative (A.form+t•Δ) p=0
  rw [actualNativeExterior_add_smul_at A.form Δ p t ha hd,
    actualNativeExterior_eq_zero_of_closed A.form A.isSymplectic.2.1 p,hD,smul_zero,add_zero]

section Action
variable {D G:Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]

/-- Pointwise preservation of the genuine original affine pencil. -/
theorem actualNativeComparisonAffinePencil_preserved
    (ψ₀:SmoothAction D G E M) (η₀:SymplecticForm E M) (hη₀:ψ₀.IsSymplectic η₀)
    (ψ₁:SmoothAction D G F N) (η₁:SymplecticForm F N) (hη₁:ψ₁.IsSymplectic η₁)
    (C:PartialDiffeomorph I₀ I₁ M N ∞)
    (hEq:∀g:G,∀x∈C.source,ψ₀.action g x∈C.source ∧ C (ψ₀.action g x)=ψ₁.action g (C x))
    (t:ℝ) (g:G) (x:M) (hx:x∈C.source) (u v:E) :
    let A : E→L[ℝ]E := mfderiv I₀ I₀ (ψ₀.action g) x
    Form.eval₂ (actualNativeComparisonAffinePencil C η₀.form η₁.form t) (ψ₀.action g x) (A u) (A v)=
      Form.eval₂ (actualNativeComparisonAffinePencil C η₀.form η₁.form t) x u v := by
  let A : E→L[ℝ]E := mfderiv I₀ I₀ (ψ₀.action g) x
  let Δ : Form E M 2 := Form.pullback (C:M→N) η₁.form-η₀.form
  have ha := actualSmoothAction_preservesEval₂ ψ₀ η₀.form hη₀ g x u v
  have hd := actualHamiltonianComparisonDifference_invariant ψ₀ η₀ hη₀ ψ₁ η₁ hη₁ C hEq g x hx u v
  change Form.eval₂ η₀.form (ψ₀.action g x) (A u) (A v)+t*Form.eval₂ Δ (ψ₀.action g x) (A u) (A v)=
    Form.eval₂ η₀.form x u v+t*Form.eval₂ Δ x u v
  exact congrArg₂ (fun a d:ℝ↦a+t*d) ha hd

/-- The actual uniform open window is invariant under every
element of the unchanged original ambient group, and all
closed-unit-time pencil forms are genuinely closed and
nondegenerate on it. -/
theorem exists_actualNativeInvariantComparisonPencilWindow
    (ψ₀:SmoothAction D G E M) (η₀:SymplecticForm E M) (hη₀:ψ₀.IsSymplectic η₀)
    (ψ₁:SmoothAction D G F N) (η₁:SymplecticForm F N) (hη₁:ψ₁.IsSymplectic η₁)
    (C:PartialDiffeomorph I₀ I₁ M N ∞)
    (hEq:∀g:G,∀x∈C.source,ψ₀.action g x∈C.source ∧ C (ψ₀.action g x)=ψ₁.action g (C x))
    (Z:Set M) (hZ:∀p∈Z,p∈C.source ∧ Form.pullback (C:M→N) η₁.form p=η₀.form p) :
    ∃U:Set M,IsOpen U ∧ Z⊆U ∧ U⊆C.source ∧
      (∀g:G,∀x∈U,ψ₀.action g x∈U) ∧
      ∀x∈U,∀t∈unitTime,
        actualNativeComparisonPointRadicalZero (actualNativeComparisonAffinePencil C η₀.form η₁.form t) x ∧
        Form.exteriorDerivative (actualNativeComparisonAffinePencil C η₀.form η₁.form t) x=0 := by
  let U := actualNativeComparisonPencilWindow C η₀.form η₁.form
  have hU : IsOpen U := actualNativeComparisonPencilWindow_open C η₀.form η₁.form
    η₀.isSymplectic.1 η₁.isSymplectic.1
  refine ⟨U,hU,?_,fun x hx↦hx.1,?_,?_⟩
  · intro x hx
    exact actualNativeComparisonPencilWindow_mem_of_center C η₀.form η₁.form x
      (hZ x hx).1 (η₀.isSymplectic.2.2 x) (hZ x hx).2
  · intro g x hx
    refine ⟨(hEq g x hx.1).1,?_⟩
    intro t ht
    let σ := actualNativeSmoothActionElementDiffeomorphism ψ₀ g
    let A : E≃L[ℝ]E := σ.mfderivToContinuousLinearEquiv (by simp : (∞:ℕ∞ω)≠0) x
    let P := actualNativeComparisonAffinePencil C η₀.form η₁.form t
    intro u hu
    obtain ⟨v,hv⟩ := A.surjective u
    have hz : v=0 := hx.2 t ht v (fun w↦by
      have he : Form.eval₂ P (ψ₀.action g x) (A v) (A w)=Form.eval₂ P x v w :=
        actualNativeComparisonAffinePencil_preserved ψ₀ η₀ hη₀ ψ₁ η₁ hη₁ C hEq t g x hx.1 v w
      have h0 : Form.eval₂ P (ψ₀.action g x) u (A w)=0 := hu (A w)
      exact he.symm.trans ((congrArg (fun y:E↦Form.eval₂ P (ψ₀.action g x) y (A w)) hv).trans h0))
    rw [←hv,hz,map_zero]
  · intro x hx t ht
    exact ⟨hx.2 t ht,actualNativeComparisonAffinePencil_closed_at C η₀ η₁ x hx.1 t⟩
end Action

end CannasHarness.Chapter28ActualNativeComparisonInvariantPencil
