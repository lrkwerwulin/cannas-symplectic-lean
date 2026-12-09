import CannasHarness.CodexAIGCChapter10ContactElements

/-! Homework 7, physical pp.69–70: normalized representatives in actual
unoriented cotangent projective fibers. This is the algebraic affine-chart
construction, not yet a smooth atlas or its contact hyperplane field. -/

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Smooth.Ch10ContactElements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Covector := E →L[ℝ] ℝ

/-- The chart domain where evaluation at the fixed tangent direction is nonzero. -/
def EvalChart (v : E) :=
  {a : Projectivization ℝ (Covector (E := E)) // a.rep v ≠ 0}

/-- The affine slice consisting of covectors normalized to evaluate to one. -/
def EvalSlice (v : E) := {a : Covector (E := E) // a v = 1}

theorem projective_mk_eq_iff_proportional (f g : Covector (E := E))
    (hf : f ≠ 0) (hg : g ≠ 0) :
    Projectivization.mk ℝ f hf = Projectivization.mk ℝ g hg ↔
      ∃ c : ℝ, c ≠ 0 ∧ c • g = f := by
  rw [Projectivization.mk_eq_mk_iff' ℝ]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c, ?_, hc⟩
    intro hz
    rw [hz, zero_smul] at hc
    exact hf hc.symm
  · rintro ⟨c,_,hc⟩
    exact ⟨c,hc⟩

/-- Chart membership depends only on the projective class. -/
theorem evalChart_mk_iff (v : E) (f : Covector (E := E)) (hf : f ≠ 0) :
    (Projectivization.mk ℝ f hf).rep v ≠ 0 ↔ f v ≠ 0 := by
  let a := Projectivization.mk ℝ f hf
  obtain ⟨c,hc,h⟩ :=
    (projective_mk_eq_iff_proportional a.rep f a.rep_nonzero hf).mp
      (Projectivization.mk_rep a)
  change a.rep v ≠ 0 ↔ f v ≠ 0
  rw [← h]
  change c * f v ≠ 0 ↔ f v ≠ 0
  simp [hc]

/-- Actual equivalence between a projective chart domain and its affine covector slice. -/
def evalChartEquiv (v : E) : EvalChart v ≃ EvalSlice v where
  toFun a := ⟨(a.1.rep v)⁻¹ • a.1.rep, by
    change (a.1.rep v)⁻¹ * a.1.rep v = 1
    exact inv_mul_cancel₀ a.2⟩
  invFun f := by
    have hf : f.1 ≠ 0 := by
      intro h
      have hz := f.2
      change f.1 v = 1 at hz
      simp [h] at hz
    refine ⟨Projectivization.mk ℝ f.1 hf, (evalChart_mk_iff v f.1 hf).mpr ?_⟩
    rw [show f.1 v = 1 from f.2]
    exact one_ne_zero
  left_inv a := by
    apply Subtype.ext
    change Projectivization.mk ℝ ((a.1.rep v)⁻¹ • a.1.rep) _ = a.1
    calc
      _ = Projectivization.mk ℝ a.1.rep a.1.rep_nonzero :=
        (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨_, rfl⟩
      _ = a.1 := Projectivization.mk_rep _
  right_inv f := by
    apply Subtype.ext
    let a := Projectivization.mk ℝ f.1 (by
      intro h
      have hz := f.2
      change f.1 v = 1 at hz
      simp [h] at hz)
    obtain ⟨c,hc,he⟩ :=
      (projective_mk_eq_iff_proportional a.rep f.1 a.rep_nonzero _).mp
        (Projectivization.mk_rep a)
    have hcv : a.rep v = c := by
      rw [← he]
      change c * f.1 v = c
      rw [show f.1 v = 1 from f.2, mul_one]
    change (a.rep v)⁻¹ • a.rep = f.1
    rw [hcv, ← he, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- These chart domains cover the entire projective fiber. -/
theorem evalChart_cover (a : Projectivization ℝ (Covector (E := E))) :
    ∃ v : E, a.rep v ≠ 0 := by
  by_contra! h
  exact a.rep_nonzero (ContinuousLinearMap.ext h)

end CannasHarness.Smooth.Ch10ContactElements

#print axioms CannasHarness.Smooth.Ch10ContactElements.evalChart_mk_iff
#print axioms CannasHarness.Smooth.Ch10ContactElements.evalChartEquiv
#print axioms CannasHarness.Smooth.Ch10ContactElements.evalChart_cover
