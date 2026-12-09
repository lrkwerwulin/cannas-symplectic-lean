import CannasHarness.CodexAIGCChapter30CircleCechRealCast
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace CannasHarness.Smooth.Ch30Chern

variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B] {k : ℕ}

abbrev ChartDifferentiableAt (A : Form E B k) (x : B) : Prop :=
  DifferentiableAt ℝ (Form.inChart A x) (chartAt E x x)

private theorem inChart_sub (A H : Form E B k) (x : B) :
    Form.inChart (A - H) x = Form.inChart A x - Form.inChart H x := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem inChart_add (A H : Form E B k) (x : B) :
    Form.inChart (A + H) x = Form.inChart A x + Form.inChart H x := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem exteriorDerivative_sub_at (A H : Form E B k) (x : B)
    (hA : ChartDifferentiableAt A x) (hH : ChartDifferentiableAt H x) :
    Form.exteriorDerivative (A - H) x =
      Form.exteriorDerivative A x - Form.exteriorDerivative H x := by
  let e := chartAt E x
  have ht : e x ∈ e.target := e.map_source (mem_chart_source E x)
  change (extDerivWithin (Form.inChart (A - H) x) e.target (e x)).compContinuousLinearMap _ = _
  rw [inChart_sub]
  have hs : extDerivWithin (Form.inChart A x - Form.inChart H x) e.target (e x) =
    extDerivWithin (Form.inChart A x) e.target (e x) - extDerivWithin (Form.inChart H x) e.target (e x) := by
    simp only [extDerivWithin, fderivWithin_sub (e.open_target.uniqueDiffWithinAt ht)
      hA.differentiableWithinAt hH.differentiableWithinAt]
    apply eq_sub_of_add_eq
    rw [← ContinuousAlternatingMap.alternatizeUncurryFin_add, sub_add_cancel]
  rw [hs]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem exteriorDerivative_add_at (A H : Form E B k) (x : B)
    (hA : ChartDifferentiableAt A x) (hH : ChartDifferentiableAt H x) :
    Form.exteriorDerivative (A + H) x =
      Form.exteriorDerivative A x + Form.exteriorDerivative H x := by
  let e := chartAt E x
  have ht : e x ∈ e.target := e.map_source (mem_chart_source E x)
  change (extDerivWithin (Form.inChart (A + H) x) e.target (e x)).compContinuousLinearMap _ = _
  rw [inChart_add, extDerivWithin_add (e.open_target.uniqueDiffWithinAt ht)
    hA.differentiableWithinAt hH.differentiableWithinAt]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- The native vertical differential commutes with the Čech differential from
patches to pair overlaps. Representatives need only be differentiable locally. -/
theorem exteriorDerivative_cechDeltaZero_at {U : ι → Set B} (a : ι → Form E B k)
    (ha : ∀ i (x : U i), ChartDifferentiableAt (a i) x)
    (i j : ι) (x : ↥(U i ∩ U j)) :
    Form.exteriorDerivative (a j - a i) x =
      Form.exteriorDerivative (a j) x - Form.exteriorDerivative (a i) x :=
  exteriorDerivative_sub_at (a j) (a i) (x : B)
    (ha j ⟨(x : B),x.property.2⟩) (ha i ⟨(x : B),x.property.1⟩)

/-- The native vertical differential commutes with the Čech differential from
pair to triple overlaps, in every form degree. -/
theorem exteriorDerivative_cechDeltaOne_at {U : ι → Set B} (a : ι → ι → Form E B k)
    (ha : ∀ i j (x : ↥(U i ∩ U j)), ChartDifferentiableAt (a i j) x)
    (i j l : ι) (x : triple U i j l) :
    Form.exteriorDerivative (a j l - a i l + a i j) x =
      Form.exteriorDerivative (a j l) x - Form.exteriorDerivative (a i l) x +
        Form.exteriorDerivative (a i j) x := by
  have h1 := ha j l ⟨x,⟨x.property.1.2,x.property.2⟩⟩
  have h2 := ha i l ⟨x,⟨x.property.1.1,x.property.2⟩⟩
  have h3 := ha i j ⟨x,x.property.1⟩
  have h12 : ChartDifferentiableAt (a j l - a i l) (x : B) := by
    unfold ChartDifferentiableAt
    rw [inChart_sub]
    exact h1.sub h2
  rw [exteriorDerivative_add_at (a j l - a i l) (a i j) (x : B) h12 h3,
    exteriorDerivative_sub_at (a j l) (a i l) (x : B) h1 h2]

/-- Native exterior differentiation depends only on the germ of the form. -/
theorem exteriorDerivative_germ_at {A H : Form E B k} (x : B) (h : ∀ᶠ y in 𝓝 x, A y = H y) :
    Form.exteriorDerivative A x = Form.exteriorDerivative H x := by
  let e := chartAt E x
  have hm : x ∈ e.source := mem_chart_source E x
  have ht : e x ∈ e.target := e.map_source hm
  have hc : ContinuousAt e.symm (e x) := e.symm.continuousAt ht
  have hev : Form.inChart A x =ᶠ[𝓝 (e x)] Form.inChart H x := by
    have hc' : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have hc' := hc.tendsto
      rw [e.left_inv hm] at hc'
      exact hc'
    filter_upwards [hc'.eventually h] with y hy
    unfold Form.inChart Form.pullback
    rw [hy]
  change (extDerivWithin (Form.inChart A x) e.target (e x)).compContinuousLinearMap _ =
    (extDerivWithin (Form.inChart H x) e.target (e x)).compContinuousLinearMap _
  simp only [extDerivWithin, fderivWithin_of_mem_nhds (e.open_target.mem_nhds ht)]
  rw [hev.fderiv_eq]

theorem exteriorDerivative_restrict_at {A H : Form E B k} {U : Set B}
    (hU : IsOpen U) (h : ∀ y ∈ U, A y = H y) (x : U) :
    Form.exteriorDerivative A x = Form.exteriorDerivative H x :=
  exteriorDerivative_germ_at (x : B) (Filter.Eventually.mono (hU.mem_nhds x.property) h)

#print axioms exteriorDerivative_restrict_at

#print axioms exteriorDerivative_cechDeltaZero_at
#print axioms exteriorDerivative_cechDeltaOne_at
end CannasHarness.Smooth.Ch30Chern
