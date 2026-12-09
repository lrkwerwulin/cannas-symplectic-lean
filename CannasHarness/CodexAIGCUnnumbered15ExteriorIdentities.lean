import CannasHarness.CodexAIGCUnnumbered15ChartNaturality

/-! Additivity and square-zero for the actual atlas exterior derivative. -/
set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open Set

namespace CannasHarness.Smooth.Ch15ChartNaturality

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {k : ℕ}

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The chart pullback of a sum is the sum of the two pullbacks,
including outside the chart target. -/
theorem inChart_add (A B : ComplexForm E M k) (p : M) :
    ComplexForm.inChart (A+B) p =
      fun y => ComplexForm.inChart A p y + ComplexForm.inChart B p y := by
  funext y
  ext v
  rfl

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The actual exterior derivative is additive on smooth forms. -/
theorem exteriorDerivative_add (A B : ComplexForm E M k)
    (hA : ComplexForm.IsSmooth A) (hB : ComplexForm.IsSmooth B) :
    ComplexForm.exteriorDerivative (A+B) =
      ComplexForm.exteriorDerivative A + ComplexForm.exteriorDerivative B := by
  funext p
  let e := chartAt E p
  have hp : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have hs : UniqueDiffOn ℝ e.target := e.open_target.uniqueDiffOn
  have h :=
    extDerivWithin_fun_add (hs _ hp)
      ((hA p).differentiableOn (by simp) _ hp)
      ((hB p).differentiableOn (by simp) _ hp)
  change (extDerivWithin (ComplexForm.inChart (A+B) p) e.target (e p)).compContinuousLinearMap _ =
    (extDerivWithin (ComplexForm.inChart A p) e.target (e p)).compContinuousLinearMap _ +
    (extDerivWithin (ComplexForm.inChart B p) e.target (e p)).compContinuousLinearMap _
  rw [inChart_add, h]
  ext v
  rfl

/-- The actual twice-iterated exterior derivative of a smooth form is zero. -/
theorem exteriorDerivative_sq (A : ComplexForm E M k) (hA : ComplexForm.IsSmooth A) :
    ComplexForm.exteriorDerivative (ComplexForm.exteriorDerivative A) = 0 := by
  funext p
  let e := chartAt E p
  have hp : e p ∈ e.target := e.map_source (mem_chart_source E p)
  have hc := inChart_exteriorDerivative_eqOn A hA p
  have hd : extDerivWithin (extDerivWithin (ComplexForm.inChart A p) e.target)
      e.target (e p) = 0 :=
    extDerivWithin_extDerivWithin_apply (hA p _ hp) (by simp; change ((2 : ENat) : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat); exact WithTop.coe_le_coe.mpr le_top) e.open_target.uniqueDiffOn
      (subset_closure (by rwa [e.open_target.interior_eq])) hp
  change (extDerivWithin (ComplexForm.inChart (ComplexForm.exteriorDerivative A) p)
    e.target (e p)).compContinuousLinearMap _ = 0
  rw [extDerivWithin_congr' hc hp, hd]
  ext v
  rfl

#print axioms exteriorDerivative_add
#print axioms exteriorDerivative_sq

end CannasHarness.Smooth.Ch15ChartNaturality
