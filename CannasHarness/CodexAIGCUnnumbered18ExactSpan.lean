import CannasHarness.CodexAIGCUnnumbered18Obstruction

/-! §18.1, printed p.106, blocks p000114:b008–b009 and b013.
The global degree-one boundaries in the existing de Rham quotient
are already the exterior derivatives of individual smooth zero-forms,
not just formal finite linear combinations of such derivatives. -/

noncomputable section
set_option autoImplicit false
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private theorem inChart_add_zeroForms (a b : Form E M 0) (p : M) :
    Form.inChart (a + b) p = Form.inChart a p + Form.inChart b p := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem inChart_smul_zeroForm (c : ℝ) (a : Form E M 0) (p : M) :
    Form.inChart (c • a) p = c • Form.inChart a p := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem inChart_zero_zeroForm (p : M) :
    Form.inChart (0 : Form E M 0) p = 0 := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private theorem zeroForm_smooth_add {a b : Form E M 0} (ha : Form.IsSmooth a)
    (hb : Form.IsSmooth b) : Form.IsSmooth (a + b) := by
  intro p
  rw [inChart_add_zeroForms]
  exact (ha p).add (hb p)

private theorem zeroForm_smooth_smul (c : ℝ) {a : Form E M 0} (ha : Form.IsSmooth a) :
    Form.IsSmooth (c • a) := by
  intro p
  rw [inChart_smul_zeroForm]
  exact contDiffOn_const.smul (ha p)

private theorem zeroForm_smooth_zero : Form.IsSmooth (0 : Form E M 0) := by
  intro p
  rw [inChart_zero_zeroForm]
  exact contDiffOn_const

/-- The exterior derivative is additive on smooth zero-forms. -/
theorem exteriorDerivative_add_smoothZeroForms {a b : Form E M 0}
    (ha : Form.IsSmooth a) (hb : Form.IsSmooth b) :
    Form.exteriorDerivative (a + b) = Form.exteriorDerivative a + Form.exteriorDerivative b := by
  funext p
  let e := chartAt E p
  have ht : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have hd := e.open_target.uniqueDiffWithinAt (𝕜 := ℝ) ht
  have h1 := (ha p).differentiableOn (by simp) _ ht
  have h2 := (hb p).differentiableOn (by simp) _ ht
  change ContinuousAlternatingMap.compContinuousLinearMap
    (extDerivWithin (Form.inChart (a + b) p) e.target (e p))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p) = _
  rw [inChart_add_zeroForms, extDerivWithin_add hd h1 h2]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem exteriorDerivative_smul_zeroForm (c : ℝ) (a : Form E M 0) :
    Form.exteriorDerivative (c • a) = c • Form.exteriorDerivative a := by
  funext p
  let e := chartAt E p
  have ht : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have hd := e.open_target.uniqueDiffWithinAt (𝕜 := ℝ) ht
  change ContinuousAlternatingMap.compContinuousLinearMap
    (extDerivWithin (Form.inChart (c • a) p) e.target (e p))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p) = _
  rw [inChart_smul_zeroForm, extDerivWithin_smul c _ hd]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem exteriorDerivative_zero_zeroForm :
    Form.exteriorDerivative (0 : Form E M 0) = 0 := by
  have h := exteriorDerivative_smul_zeroForm (0 : ℝ) (0 : Form E M 0)
  simpa only [zero_smul] using h

private theorem zeroForm_isSmoothOn_univ (a : Form E M 0) :
    Form.IsSmoothOn a univ ↔ Form.IsSmooth a := by
  simp only [Form.IsSmoothOn, Form.IsSmooth, preimage_univ, inter_univ]

/-- Every genuine global degree-one boundary is one smooth exterior derivative. -/
theorem mem_deRhamBoundaries_one_iff_exactZeroForm (a : Form E M 1) :
    a ∈ deRhamBoundaries E M univ 1 ↔
      ∃ b : Form E M 0, Form.IsSmooth b ∧ a = Form.exteriorDerivative b := by
  change a ∈ Submodule.span ℝ
    {a : Form E M 1 | ∃ b : Form E M 0, Form.IsSmoothOn b univ ∧
      ∀ p ∈ (univ : Set M), a p = Form.exteriorDerivative b p} ↔ _
  constructor
  · intro ha
    refine Submodule.span_induction
      (p := fun a _ => ∃ b : Form E M 0, Form.IsSmooth b ∧ a = Form.exteriorDerivative b)
      ?_ ?_ ?_ ?_ ha
    · rintro a ⟨b, hb, hab⟩
      exact ⟨b, (zeroForm_isSmoothOn_univ b).mp hb, funext (fun p => hab p (mem_univ p))⟩
    · exact ⟨0, zeroForm_smooth_zero, exteriorDerivative_zero_zeroForm.symm⟩
    · rintro a a' _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
      exact ⟨b+b', zeroForm_smooth_add hb hb', (exteriorDerivative_add_smoothZeroForms hb hb').symm⟩
    · rintro c a _ ⟨b, hb, rfl⟩
      exact ⟨c • b, zeroForm_smooth_smul c hb, (exteriorDerivative_smul_zeroForm c b).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact Submodule.subset_span ⟨b, (zeroForm_isSmoothOn_univ b).mpr hb, fun _ _ => rfl⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The actual contraction class vanishes precisely if the contraction
has an exterior primitive that is a smooth zero-form. -/
theorem contractionDeRhamClass_eq_zero_iff_exactZeroForm (w : SymplecticForm E M)
    (X : SmoothVectorField E M) (hs : Form.IsSmooth (Form.contract w.form X.atPoint))
    (hx : IsSymplecticVectorField w X) :
    contractionDeRhamClass w X hs hx = 0 ↔
      ∃ b : Form E M 0, Form.IsSmooth b ∧ Form.contract w.form X.atPoint = Form.exteriorDerivative b :=
  (contractionDeRhamClass_eq_zero_iff w X hs hx).trans
    (mem_deRhamBoundaries_one_iff_exactZeroForm _)

#print axioms exteriorDerivative_add_smoothZeroForms
#print axioms mem_deRhamBoundaries_one_iff_exactZeroForm
#print axioms contractionDeRhamClass_eq_zero_iff_exactZeroForm

end CannasHarness.Smooth
