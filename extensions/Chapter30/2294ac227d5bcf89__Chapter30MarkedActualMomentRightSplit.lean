import CannasHarness.Chapter30MarkedActualNeighboringRegularMomentCharts

/-! Native derivative data at every actual point of an open moment
projection chart. In contrast with pointwise rank, this gives the
literal chart-induced bounded right inverse and the two actual
inverse ambient Jacobians. No finite-dimensionality is used here. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Topology

variable {V F K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Compatibility of the actual original moment derivative and both
ambient coordinate derivatives. Every map in this data is named. -/
structure MarkedActualProductChartJet
    (D : V →L[ℝ] F) (J : V →L[ℝ] (F × K)) (I : (F × K) →L[ℝ] V) : Prop where
  momentOnForward : D = (ContinuousLinearMap.fst ℝ F K).comp J
  momentOnInverse : D.comp I = ContinuousLinearMap.fst ℝ F K
  inverseAfterForward : I.comp J = ContinuousLinearMap.id ℝ V
  forwardAfterInverse : J.comp I = ContinuousLinearMap.id ℝ (F × K)

/-- The local inverse theorem relations use actual open neighborhoods
on the ambient source and target of the *given genuine chart*. -/
theorem marked_actual_product_chart_jet_at
    (a : OpenPartialHomeomorph V (F × K)) (μ : V → F) (c : F)
    (hμ : ∀ y ∈ a.source, μ y = c+(a y).1)
    (ha : ContDiffOn ℝ ∞ a a.source) (hi : ContDiffOn ℝ ∞ a.symm a.target)
    {q : V} (hq : q ∈ a.source) :
    MarkedActualProductChartJet (fderiv ℝ μ q) (fderiv ℝ a q) (fderiv ℝ a.symm (a q)) := by
  let D := fderiv ℝ μ q
  let J := fderiv ℝ a q
  let I := fderiv ℝ a.symm (a q)
  let P := ContinuousLinearMap.fst ℝ F K
  have hqa : a q ∈ a.target := a.map_source hq
  have hJ : HasFDerivAt a J q :=
    (((ha q hq).contDiffAt (a.open_source.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hI : HasFDerivAt a.symm I (a q) :=
    (((hi _ hqa).contDiffAt (a.open_target.mem_nhds hqa)).differentiableAt (by simp)).hasFDerivAt
  have hP : HasFDerivAt (fun z : V => c+P (a z)) (P.comp J) q :=
    (hasFDerivAt_const_add_iff c).mpr (P.hasFDerivAt.comp q hJ)
  have hNear : μ =ᶠ[𝓝 q] fun z => c+P (a z) :=
    Filter.mem_of_superset (a.open_source.mem_nhds hq) hμ
  have hD : D = P.comp J := (hP.congr_of_eventuallyEq hNear).fderiv
  have hNearL : (id : V → V) =ᶠ[𝓝 q] a.symm ∘ a :=
    Filter.mem_of_superset (a.open_source.mem_nhds hq) fun z hz => (a.left_inv hz).symm
  have hL : I.comp J = ContinuousLinearMap.id ℝ V :=
    ((hI.comp q hJ).congr_of_eventuallyEq hNearL).unique (hasFDerivAt_id q)
  have hJ' : HasFDerivAt a J (a.symm (a q)) :=
    Eq.mpr (congrArg (fun z : V => HasFDerivAt a J z) (a.left_inv hq)) hJ
  have hNearR : (id : F × K → F × K) =ᶠ[𝓝 (a q)] a ∘ a.symm :=
    Filter.mem_of_superset (a.open_target.mem_nhds hqa) fun z hz => (a.right_inv hz).symm
  have hR : J.comp I = ContinuousLinearMap.id ℝ (F × K) :=
    ((hJ'.comp (a q) hI).congr_of_eventuallyEq hNearR).unique (hasFDerivAt_id (a q))
  have hDI : D.comp I = P := by
    apply ContinuousLinearMap.ext
    intro z
    change D (I z) = P z
    rw [hD,ContinuousLinearMap.comp_apply]
    exact congrArg P (congrArg (fun B : (F × K) →L[ℝ] (F × K) => B z) hR)
  exact ⟨hD,hDI,hL,hR⟩

/-- The actual right splitting: vary the prescribed moment vector in
the ambient inverse chart, with the old kernel coordinate fixed. -/
def markedActualChartMomentRightInverse (a : OpenPartialHomeomorph V (F × K))
    (q : V) : F →L[ℝ] V :=
  (fderiv ℝ a.symm (a q)).comp (ContinuousLinearMap.inl ℝ F K)

theorem marked_actual_chart_moment_right_inverse_value
    (a : OpenPartialHomeomorph V (F × K)) (q : V) (w : F) :
    markedActualChartMomentRightInverse a q w = fderiv ℝ a.symm (a q) (w,0) :=
  rfl

/-- A genuine bounded right inverse of the original Fréchet derivative,
not just separate existential preimages of moment directions. -/
theorem marked_actual_chart_moment_right_inverse
    (a : OpenPartialHomeomorph V (F × K)) (μ : V → F) (c : F)
    (hμ : ∀ y ∈ a.source, μ y = c+(a y).1)
    (ha : ContDiffOn ℝ ∞ a a.source) (hi : ContDiffOn ℝ ∞ a.symm a.target)
    {q : V} (hq : q ∈ a.source) :
    (fderiv ℝ μ q).comp (markedActualChartMomentRightInverse a q) =
      ContinuousLinearMap.id ℝ F := by
  have h := (marked_actual_product_chart_jet_at a μ c hμ ha hi hq).momentOnInverse
  apply ContinuousLinearMap.ext
  intro w
  exact congrArg (fun T : (F × K) →L[ℝ] F => T (w,0)) h

end Cannas.ActualCoisotropicAffine
