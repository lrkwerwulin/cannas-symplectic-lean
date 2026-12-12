import CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualHamiltonianComparisonInvariant
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualMomentRestrictionAlongTorus
open CannasHarness.Chapter28ActualOrbitTensorFromCenter
open CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal

variable {D G E F M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)

/-- The actual original group element and its genuine inverse
are native diffeomorphisms. -/
def actualNativeSmoothActionElementDiffeomorphism (ψ:SmoothAction D G E M) (g:G) :
    Diffeomorph I₀ I₀ M M ∞ where
  toEquiv :=
    ⟨ψ.action g,ψ.action g⁻¹,
      (by intro x; rw [←ψ.mul,inv_mul_cancel,ψ.one]),
      (by intro x; rw [←ψ.mul,mul_inv_cancel,ψ.one])⟩
  contMDiff_toFun := actualSmoothAction_element_contMDiff ψ g
  contMDiff_invFun := actualSmoothAction_element_contMDiff ψ g⁻¹

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- The full target-minus-source pulled-back difference is
invariant on the actual open comparison domain. The two source
and target tensors are evaluated on the literal native physical
derivatives and no global regularity of the partial comparison is
used. Coupled with horizontality this is the actual basicness
condition at singular points as well as regular ones. -/
theorem actualHamiltonianComparisonDifference_invariant
    (ψ₀:SmoothAction D G E M) (η₀:SymplecticForm E M) (hη₀:ψ₀.IsSymplectic η₀)
    (ψ₁:SmoothAction D G F N) (η₁:SymplecticForm F N) (hη₁:ψ₁.IsSymplectic η₁)
    (C:PartialDiffeomorph I₀ I₁ M N ∞)
    (hEq:∀g:G,∀x∈C.source,ψ₀.action g x∈C.source ∧ C (ψ₀.action g x)=ψ₁.action g (C x))
    (g:G) (x:M) (hx:x∈C.source) (u v:E) :
    let Δ := Form.pullback (C:M→N) η₁.form-η₀.form
    let A : E→L[ℝ]E := mfderiv I₀ I₀ (ψ₀.action g) x
    Form.eval₂ Δ (ψ₀.action g x) (A u) (A v)=Form.eval₂ Δ x u v := by
  let σ : Diffeomorph I₀ I₀ M M ∞ := actualNativeSmoothActionElementDiffeomorphism ψ₀ g
  let A : E→L[ℝ]E := mfderiv I₀ I₀ (ψ₀.action g) x
  let wPull : Form E M 2 := Form.pullback (E:=E) (F:=F) (C:M→N) η₁.form
  have hs : σ x∈C.source := (hEq g x hx).1
  have ht := actualChartTensor_transport C η₁.form σ (ψ₁.action g)
    (actualSmoothAction_element_contMDiff ψ₁ g) (fun y hy↦(hEq g y hy).2)
    (actualSmoothAction_preservesEval₂ ψ₁ η₁.form hη₁ g) x hx hs u v
  have hp (y:M) (a b:E) : Form.eval₂ wPull y a b=actualChartTensor C η₁.form y a b :=
    actualLocalPullback_eval₂ η₁.form (C:M→N) y a b
  have hω : Form.eval₂ wPull (ψ₀.action g x) (A u) (A v)=Form.eval₂ wPull x u v :=
    (hp (ψ₀.action g x) (A u) (A v)).trans (ht.trans (hp x u v).symm)
  have hη := actualSmoothAction_preservesEval₂ ψ₀ η₀.form hη₀ g x u v
  change Form.eval₂ wPull (ψ₀.action g x) (A u) (A v)-Form.eval₂ η₀.form (ψ₀.action g x) (A u) (A v)=
    Form.eval₂ wPull x u v-Form.eval₂ η₀.form x u v
  exact congrArg₂ (·-·) hω hη

end CannasHarness.Chapter28ActualHamiltonianComparisonInvariant
