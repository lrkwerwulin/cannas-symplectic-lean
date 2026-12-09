import CannasHarness.CodexAIGCUnnumbered15GlobalPointwise

/-! Smoothness of actual bidegree components on the fixed atlas. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch15GlobalPointwise
open Ch15CoordinateExtDeriv Ch15WirtingerBasis

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Ch15Chart n) M]
    [IsManifold 𝓘(ℝ, Ch15Chart n) ∞ M]

/-- In every fixed chart a component witness is exactly the explicit
finite coordinate projection of the parent form on the chart target. -/
theorem complexForm_isComponent_inChart_eqOn
    (J : AlmostComplexStructure (Ch15Chart n) M) (hJ : SameAtlasCompatible J)
    {A B : ComplexForm (Ch15Chart n) M k} {i : Fin (k+1)}
    (hB : ComplexForm.IsComponent J A i B) (x : M) :
    Set.EqOn (ComplexForm.inChart B x) (fun y => mixedComponent (ComplexForm.inChart A x y) i)
      (chartAt (Ch15Chart n) x).target := by
  obtain ⟨a, ha, hs, rfl⟩ := hB
  intro y hy
  have hf (j : Fin (k+1)) :
      PointwiseBidegree Ch15Wirtinger.mulI j.val (k-j.val)
        (ComplexForm.inChart (a j) x y) :=
    inChart_pointwiseBidegree_of_inverseCompatibility J (a j) x j (ha j)
      (inverseChartDifferential_intertwines J x (hJ x)) y hy
  have he : ∑ j, ComplexForm.inChart (a j) x y = ComplexForm.inChart A x y := by
    ext u
    simp only [ContinuousAlternatingMap.sum_apply, ComplexForm.inChart,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [← hs]
    simp only [Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  exact congrFun (pointwiseBidegree_sum_unique Ch15Wirtinger.mulI
    (fun j => ComplexForm.inChart (a j) x y) (mixedComponent (ComplexForm.inChart A x y))
    hf (mixedComponent_bidegree _) (he.trans (mixedComponent_sum _))) i

/-- The existing section-valued component relation preserves smoothness
for the same compatible atlas. -/
theorem complexForm_isComponent_isSmooth
    (J : AlmostComplexStructure (Ch15Chart n) M) (hJ : SameAtlasCompatible J)
    {A B : ComplexForm (Ch15Chart n) M k} {i : Fin (k+1)}
    (hA : ComplexForm.IsSmooth A) (hB : ComplexForm.IsComponent J A i B) :
    ComplexForm.IsSmooth B := by
  intro x
  have h : ContDiffOn ℝ ∞ (fun y => mixedComponent (ComplexForm.inChart A x y) i)
      (chartAt (Ch15Chart n) x).target := by
    unfold mixedComponent groupedMixedWedge
    apply ContDiffOn.sum
    intro u _
    exact (contDiffOn_mixedCoefficient (hA x) u).smul contDiffOn_const
  exact h.congr (complexForm_isComponent_inChart_eqOn J hJ hB x)

#print axioms complexForm_isComponent_inChart_eqOn
#print axioms complexForm_isComponent_isSmooth

end CannasHarness.Smooth.Ch15GlobalPointwise
