import CannasHarness.Chapter30MarkedActualNormalizedSliceShear

/-! Apply the native transition jet to the two charts actually
constructed by recentering two independent choices at one point.
The other ambient model has the same true transition germ through
the original comparison. No quotient or full neighborhood model
is inferred. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Topology

section Jets
variable {F K : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The two original sides of the genuine local comparison, with
both actual signed derivatives and agreement as germs. -/
structure MarkedActualChartChoiceJetFacts
    (τ₀ τ₁ : OpenPartialHomeomorph (F × K) (F × K)) (Δ : F →L[ℝ] K) : Prop where
  sourceCenter : (0,0) ∈ τ₀.source
  sourceInverseCenter : (0,0) ∈ τ₀.target
  targetCenter : (0,0) ∈ τ₁.source
  targetInverseCenter : (0,0) ∈ τ₁.target
  forwardCenter : τ₀ (0,0) = (0,0)
  inverseCenter : τ₀.symm (0,0) = (0,0)
  forwardGerm : (τ₁ : (F × K) → (F × K)) =ᶠ[𝓝 (0,0)] τ₀
  inverseGerm : (τ₁.symm : (F × K) → (F × K)) =ᶠ[𝓝 (0,0)] τ₀.symm
  sourceForwardJet : HasFDerivAt τ₀ (markedMomentKernelShear Δ).toContinuousLinearMap (0,0)
  sourceInverseJet : HasFDerivAt τ₀.symm (markedMomentKernelShear Δ).symm.toContinuousLinearMap (0,0)
  targetForwardJet : HasFDerivAt τ₁ (markedMomentKernelShear Δ).toContinuousLinearMap (0,0)
  targetInverseJet : HasFDerivAt τ₁.symm (markedMomentKernelShear Δ).symm.toContinuousLinearMap (0,0)

end Jets

section Recenter
variable {X Y F K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
variable {e : OpenPartialHomeomorph X Y} {μ₀ : X → F} {μ₁ : Y → F} {c : F} {q : X}
variable {a : OpenPartialHomeomorph X (F × K)} {b : OpenPartialHomeomorph Y (F × K)}
local notation "Kq" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (fderiv ℝ μ₀ q)))

/-- The exact source recenter from the actual native kernel packet. -/
def markedActualNativeChoiceSource
    (C : MarkedActualMomentOverlapPair e μ₀ μ₁ c a b) (hq : q ∈ a.source) :
    OpenPartialHomeomorph X (F × Kq) :=
  markedActualPostcomposeChart a
    (markedActualCenteredProductHomeomorph (markedActualChartKernelRebase C hq) (a q))

/-- The source-selected coordinate rebase used on the exact target
side of the same prior matched pair. -/
def markedActualNativeChoiceTarget
    (C : MarkedActualMomentOverlapPair e μ₀ μ₁ c a b) (hq : q ∈ a.source) :
    OpenPartialHomeomorph Y (F × Kq) :=
  markedActualPostcomposeChart b
    (markedActualCenteredProductHomeomorph (markedActualChartKernelRebase C hq) (a q))

/-- Use the previous actual normalized rebase on the original opens,
retaining its matched comparison with the other ambient side. -/
theorem marked_actual_native_choice_recenter_data
    (C : MarkedActualMomentOverlapPair e μ₀ μ₁ c a b) (hq : q ∈ a.source) :
    let A := markedActualNativeChoiceSource C hq
    let B := markedActualNativeChoiceTarget C hq
    MarkedNormalizedActualMomentChart μ₀ q A (markedActualChartMomentRightInverse a q)
      (fderiv ℝ μ₀ q).toLinearMap.ker.subtypeL ∧
      MarkedActualMomentOverlapPair e μ₀ μ₁ (μ₀ q) A B ∧
      e q ∈ B.source ∧ B (e q) = (0,0) := by
  obtain ⟨C',_,_,_,_,hqa,hqb,haz,hbz,_,hK,hW⟩ :=
    marked_actual_native_kernel_recenter_pair_at C hq
  exact ⟨⟨hqa,haz,C'.sourceMomentCoordinate,C'.sourceChartSmooth,C'.sourceChartInverseSmooth,hK,hW⟩,
    C',hqb,hbz⟩

end Recenter

section Comparison
variable {X Y F K₀ K₁ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K₀] [NormedSpace ℝ K₀] [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
variable {e : OpenPartialHomeomorph X Y} {μ₀ : X → F} {μ₁ : Y → F} {c₀ c₁ : F} {q : X}
variable {a₀ : OpenPartialHomeomorph X (F × K₀)} {b₀ : OpenPartialHomeomorph Y (F × K₀)}
variable {a₁ : OpenPartialHomeomorph X (F × K₁)} {b₁ : OpenPartialHomeomorph Y (F × K₁)}
local notation "Kq" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (fderiv ℝ μ₀ q)))

/-- The local tangent comparison for two independently chosen
original charts. Both recentered charts are the actual native
kernel constructions. Their physical overlap contains the center
on both original models, and both real transition jets are the
shear of the chart-selected original lift difference. -/
theorem marked_actual_recentered_two_choice_shear
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    (hq₀ : q ∈ a₀.source) (hq₁ : q ∈ a₁.source) :
    let A₀ := markedActualNativeChoiceSource C₀ hq₀
    let A₁ := markedActualNativeChoiceSource C₁ hq₁
    let B₀ := markedActualNativeChoiceTarget C₀ hq₀
    let B₁ := markedActualNativeChoiceTarget C₁ hq₁
    MarkedActualChartChoiceJetFacts (A₀.symm.trans A₁) (B₀.symm.trans B₁)
      (markedActualChartLiftDifference C₀ C₁ hq₀ hq₁) := by
  let A₀ := markedActualNativeChoiceSource C₀ hq₀
  let A₁ := markedActualNativeChoiceSource C₁ hq₁
  let B₀ := markedActualNativeChoiceTarget C₀ hq₀
  let B₁ := markedActualNativeChoiceTarget C₁ hq₁
  let τ₀ := A₀.symm.trans A₁
  let τ₁ := B₀.symm.trans B₁
  let Δ := markedActualChartLiftDifference C₀ C₁ hq₀ hq₁
  obtain ⟨N₀,D₀,ht₀,hb₀⟩ := marked_actual_native_choice_recenter_data C₀ hq₀
  obtain ⟨N₁,D₁,ht₁,hb₁⟩ := marked_actual_native_choice_recenter_data C₁ hq₁
  obtain ⟨hMem₀,hz₀,_,_⟩ := marked_actual_normalized_transition_forward_geometry N₀ N₁
  obtain ⟨hMem₀',hz₀',_,_⟩ := marked_actual_normalized_transition_forward_geometry N₁ N₀
  have hT₀ : (0,0) ∈ B₀.target := hb₀ ▸ B₀.map_source ht₀
  have hT₁ : (0,0) ∈ B₁.target := hb₁ ▸ B₁.map_source ht₁
  have hq₀T : B₀.symm (0,0) = e q := by rw [← hb₀,B₀.left_inv ht₀]
  have hq₁T : B₁.symm (0,0) = e q := by rw [← hb₁,B₁.left_inv ht₁]
  have hMem₁ : (0,0) ∈ τ₁.source := by
    change (0,0) ∈ (B₀.symm.trans B₁).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hT₀,Eq.mpr (congrArg (fun y : Y => y ∈ B₁.source) hq₀T) ht₁⟩
  have hMem₁' : (0,0) ∈ τ₁.target := by
    change (0,0) ∈ (B₁.symm.trans B₀).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hT₁,Eq.mpr (congrArg (fun y : Y => y ∈ B₀.source) hq₁T) ht₀⟩
  have hEq : (τ₁ : (F × Kq) → (F × Kq)) =ᶠ[𝓝 (0,0)] τ₀ := by
    filter_upwards [τ₀.open_source.mem_nhds hMem₀] with z hz
    have hz' : z ∈ A₀.target ∧ A₀.symm z ∈ A₁.source := by
      change z ∈ (A₀.symm.trans A₁).source at hz
      rw [OpenPartialHomeomorph.trans_source] at hz
      exact hz
    change B₁ (B₀.symm z) = A₁ (A₀.symm z)
    calc
      B₁ (B₀.symm z) = B₁ (e (A₀.symm z)) :=
        congrArg (fun y : Y => B₁ y) (congrFun D₀.inverseChartComparison z)
      _ = A₁ (A₀.symm z) := D₁.sourceComparisonCoordinate _ hz'.2
  have hEq' : (τ₁.symm : (F × Kq) → (F × Kq)) =ᶠ[𝓝 (0,0)] τ₀.symm := by
    filter_upwards [τ₀.open_target.mem_nhds hMem₀'] with z hz
    have hz' : z ∈ A₁.target ∧ A₁.symm z ∈ A₀.source := by
      change z ∈ (A₁.symm.trans A₀).source at hz
      rw [OpenPartialHomeomorph.trans_source] at hz
      exact hz
    change B₀ (B₁.symm z) = A₀ (A₁.symm z)
    calc
      B₀ (B₁.symm z) = B₀ (e (A₁.symm z)) :=
        congrArg (fun y : Y => B₀ y) (congrFun D₁.inverseChartComparison z)
      _ = A₀ (A₁.symm z) := D₀.sourceComparisonCoordinate _ hz'.2
  have hΔ (w : F) : (Δ w : X) =
      markedActualChartMomentRightInverse a₀ q w-markedActualChartMomentRightInverse a₁ q w :=
    marked_actual_chart_lift_difference_value C₀ C₁ hq₀ hq₁ w
  have hF : HasFDerivAt τ₀ (markedMomentKernelShear Δ).toContinuousLinearMap (0,0) :=
    marked_actual_normalized_transition_hasFDerivAt N₀ N₁ Δ hΔ
  have hI : HasFDerivAt τ₀.symm (markedMomentKernelShear Δ).symm.toContinuousLinearMap (0,0) :=
    marked_actual_normalized_transition_inverse_hasFDerivAt N₀ N₁ Δ hΔ
  exact ⟨hMem₀,hMem₀',hMem₁,hMem₁',hz₀,hz₀',hEq,hEq',hF,hI,
    hF.congr_of_eventuallyEq hEq,hI.congr_of_eventuallyEq hEq'⟩

/-- On the actual source level, two independently chosen and then
normalized charts induce identity linear transitions on the actual
zero slice, even when their transverse lift changes. -/
theorem marked_actual_recentered_zero_slice_identity_jet
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    (hq₀ : q ∈ a₀.source) (hq₁ : q ∈ a₁.source) :
    let A₀ := markedActualNativeChoiceSource C₀ hq₀
    let A₁ := markedActualNativeChoiceSource C₁ hq₁
    let N₀ := (marked_actual_native_choice_recenter_data C₀ hq₀).1
    let N₁ := (marked_actual_native_choice_recenter_data C₁ hq₁).1
    let τ := markedNativeLevelCoordinateOverlap A₀ A₁ μ₀ (t:=0) (s:=0)
      N₀.momentCoordinate N₁.momentCoordinate rfl
    (0 : Kq) ∈ τ.source ∧ (0 : Kq) ∈ τ.target ∧
      HasFDerivAt τ (ContinuousLinearMap.id ℝ Kq) 0 ∧
      HasFDerivAt τ.symm (ContinuousLinearMap.id ℝ Kq) 0 := by
  let Δ := markedActualChartLiftDifference C₀ C₁ hq₀ hq₁
  have hΔ (w : F) : (Δ w : X) =
      markedActualChartMomentRightInverse a₀ q w-markedActualChartMomentRightInverse a₁ q w :=
    marked_actual_chart_lift_difference_value C₀ C₁ hq₀ hq₁ w
  obtain ⟨hS,hT,_,_,hF,hI⟩ := marked_actual_normalized_zero_slice_transition_jet
    (marked_actual_native_choice_recenter_data C₀ hq₀).1
    (marked_actual_native_choice_recenter_data C₁ hq₁).1 Δ hΔ
  exact ⟨hS,hT,hF,hI⟩

end Comparison

end Cannas.ActualCoisotropicAffine
