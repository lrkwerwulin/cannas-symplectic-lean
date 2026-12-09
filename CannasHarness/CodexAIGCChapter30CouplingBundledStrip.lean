import CannasHarness.CodexAIGCChapter30CouplingUniformStrip

/-! Cannas da Silva §30.2 Lemma 30.5, PDF 201 / printed 193, b002.
The actual restricted coupling tensor as a bundled native symplectic form. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch30CouplingNearZero
open Ch17HodgeCovector Ch30Chern

section Restriction
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The derivative of a genuine open-submanifold inclusion is the identity
in the native model, not a chosen trivialization of a general immersion. -/
theorem opens_subtype_val_mfderiv (U : Opens M) (z : U) :
    (mfderiv IM IM (Subtype.val : U → M) z : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  let c := chartAt E z.val
  let d := chartAt E z
  have hm : MDifferentiableAt IM IM (Subtype.val : U → M) z :=
    (contMDiff_subtype_val (I := IM) (U := U) (n := ∞)).mdifferentiableAt (by simp)
  have hz : z.val ∈ c.source := mem_chart_source E z.val
  have hT : c z.val ∈ c.target := c.map_source hz
  have hD : (d : U → E) z = c z.val := by rfl
  have h := U.chartAt_subtype_val_symm_eventuallyEq (H := E) (x := z)
  have hEq : writtenInExtChartAt IM IM z (Subtype.val : U → M) =ᶠ[𝓝 (c z.val)] id := by
    filter_upwards [h, c.open_target.mem_nhds hT] with y hy hy'
    change c ((d.symm y).val) = y
    exact (congrArg c hy.symm).trans (c.right_inv hy')
  have hC : (extChartAt IM z) z = c z.val := hD
  have hR : Set.range (IM : E → E) = Set.univ := by simp
  simp only [mfderiv,hm,if_pos,hR,fderivWithin_univ,hC]
  change fderiv ℝ (writtenInExtChartAt IM IM z (Subtype.val : U → M)) (c z.val) = _
  rw [hEq.fderiv_eq, fderiv_id]

omit [FiniteDimensional ℝ E] in
/-- For a smooth native form, dA=0 as a tensor implies the full chartwise
closedness predicate of a bundled symplectic form. -/
theorem isClosed_of_native_exteriorDerivative_zero {k : ℕ}
    (A : Form E M k) (hA : A.IsSmooth) (hD : ∀ x : M, A.exteriorDerivative x = 0) :
    A.IsClosed := by
  intro p y hy
  have hs : A.IsSmoothOn (univ : Set M) := fun q => (hA q).mono inter_subset_left
  have H := exteriorDerivative_inChart_onOpen A isOpen_univ hs p
    (show y ∈ formChartDomain (univ : Set M) p from ⟨hy,mem_univ _⟩)
  have hS : formChartDomain (univ : Set M) p = (chartAt E p).target := by
    simp [formChartDomain]
  change Form.inChart A.exteriorDerivative p y =
    extDerivWithin (Form.inChart A p) (formChartDomain (univ : Set M) p) y at H
  rw [hS] at H
  rw [← H]
  unfold Form.inChart Form.pullback
  rw [hD]
  rfl

/-- Genuine restriction of a smooth closed native two-form to an open
symplectic locus. Its form is the literal pullback along subtype inclusion. -/
theorem exists_bundled_open_restriction
    (U : Opens M) (A : Form E M 2) (hA : A.IsSmooth)
    (hD : ∀ x : M, A.exteriorDerivative x = 0)
    (hN : ∀ x ∈ (U : Set M), leftNondegenerate (show AlternatingFiber E 2 from A x)) :
    ∃ W : SymplecticForm E U, W.form = Form.pullback (Subtype.val : U → M) A := by
  let e : U → M := Subtype.val
  let A' : Form E U 2 := Form.pullback e A
  have he : ContMDiff IM IM ∞ e := contMDiff_subtype_val
  have ha : A'.IsSmooth := Ch23ProperSlice.form₂_pullback_smooth e he A hA
  have hd : ∀ z : U, A'.exteriorDerivative z = 0 := by
    intro z
    change (Form.pullback e A).exteriorDerivative z = 0
    rw [Ch02Cotangent.exteriorDerivative_pullback_real e he A hA z,hD]
    rfl
  have hn : A'.IsNondegenerate := by
    intro z u hu
    apply hN z.val z.property u
    intro v
    have hv := hu v
    change (A z.val) ((mfderiv IM IM e z : E →L[ℝ] E) ∘ ![u,v]) = 0 at hv
    rw [opens_subtype_val_mfderiv U z] at hv
    exact hv
  exact ⟨⟨A',ha,isClosed_of_native_exteriorDerivative_zero A' ha hd,hn⟩,rfl⟩
end Restriction

section Cylinder
variable {E F Z B G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z] [CompactSpace Z]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
local instance (priority := 10) bundledStripCharts : ChartedSpace (E × ℝ) (Z × ℝ) :=
  prodChartedSpace E Z ℝ ℝ
local instance bundledStripManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  have h : IsManifold (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- Actual open strip in the native cylinder, not a substitute carrier. -/
def momentOpenStrip (Z : Type*) [TopologicalSpace Z] (ε : ℝ) : Opens (Z × ℝ) :=
  ⟨{p | |p.2| < ε},isOpen_lt continuous_snd.abs continuous_const⟩

/-- The actual coupling form on the genuine open subtype is a bundled
symplectic form in its native product model. No measure has yet been chosen. -/
theorem couplingForm_bundledOpenStrip
    (ψ : SmoothAction ℝ G E Z) (π : Z → B) (P : IsPrincipalBundle (F := F) ψ π)
    (w : SymplecticForm F B) (α : Form E Z 1) (hα : IsNormalizedCircleConnection ψ α) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ W : SymplecticForm (E × ℝ) (momentOpenStrip Z ε),
      W.form = Form.pullback (Subtype.val : momentOpenStrip Z ε → Z × ℝ) (couplingForm π w α) := by
  obtain ⟨ε,hε,_,hstrip⟩ := couplingForm_uniformStrip ψ π w α P hα
  obtain ⟨hs,hD⟩ := couplingForm_smooth_closed_native π P.projection_smooth w α hα.1
  refine ⟨ε,hε,exists_bundled_open_restriction (momentOpenStrip Z ε) (couplingForm π w α) hs hD ?_⟩
  intro z hz u hu
  exact (hstrip z hz).2 u hu
end Cylinder

#print axioms opens_subtype_val_mfderiv
#print axioms isClosed_of_native_exteriorDerivative_zero
#print axioms exists_bundled_open_restriction
#print axioms couplingForm_bundledOpenStrip
end CannasHarness.Smooth.Ch30CouplingNearZero
