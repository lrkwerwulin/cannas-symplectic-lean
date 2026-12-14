import CannasHarness.Chapter30MarkedNativeLevelSignedOverlap

/-! The overlap can genuinely contain a point at a new center,
including when its moment value differs from the first chart center.
Regularity follows at every point of the actual chart by the
original coordinate formula and its differentiable local inverse. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Manifold Topology

section Projection
variable {V F K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Every actual point of a product projection chart is regular.
The derivative of the real ambient inverse applied to (w,0)
supplies an original preimage of the prescribed moment vector w. -/
theorem marked_actual_moment_chart_surjective_at
    (a : OpenPartialHomeomorph V (F × K)) (μ : V → F) (c : F)
    (hμ : ∀ y ∈ a.source, μ y = c+(a y).1)
    (ha : ContDiffOn ℝ ∞ a a.source) (hi : ContDiffOn ℝ ∞ a.symm a.target)
    {q : V} (hq : q ∈ a.source) : Surjective (fderiv ℝ μ q) := by
  let P := ContinuousLinearMap.fst ℝ F K
  have hq' : a q ∈ a.target := a.map_source hq
  have haD : DifferentiableAt ℝ a q :=
    ((ha q hq).contDiffAt (a.open_source.mem_nhds hq)).differentiableAt (by simp)
  have hiD : DifferentiableAt ℝ a.symm (a q) :=
    ((hi _ hq').contDiffAt (a.open_target.mem_nhds hq')).differentiableAt (by simp)
  have hμNear : μ =ᶠ[𝓝 q] fun y => c+P (a y) := by
    filter_upwards [a.open_source.mem_nhds hq] with y hy
    exact hμ y hy
  have hμD : DifferentiableAt ℝ μ q := by
    have hA := differentiableAt_const (𝕜 := ℝ) (x := q) c
    exact (hA.add (P.differentiableAt.comp q haD)).congr_of_eventuallyEq hμNear
  have hD : HasFDerivAt μ (fderiv ℝ μ q) (a.symm (a q)) := by
    rw [a.left_inv hq]
    exact hμD.hasFDerivAt
  have hDec : (fun v : F × K => c+P v) =ᶠ[𝓝 (a q)] μ ∘ a.symm := by
    filter_upwards [a.open_target.mem_nhds hq'] with v hv
    show c+P v = μ (a.symm v)
    exact (congrArg (fun z => c+P z) (a.right_inv hv)).symm.trans (hμ _ (a.map_target hv)).symm
  have hComp := ((hD.comp (a q) hiD.hasFDerivAt).congr_of_eventuallyEq hDec).fderiv
  have hP : HasFDerivAt (fun v : F × K => c+P v) P (a q) :=
    (hasFDerivAt_const_add_iff c).mpr P.hasFDerivAt
  rw [hP.fderiv] at hComp
  intro w
  refine ⟨fderiv ℝ a.symm (a q) (w,0),?_⟩
  exact (congrArg (fun l : F × K →L[ℝ] F => l (w,0)) hComp).symm

end Projection

variable {X Y F K₀ K₁ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K₀] [NormedSpace ℝ K₀]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
variable {e : OpenPartialHomeomorph X Y} {μ₀ : X → F} {μ₁ : Y → F} {c : F} {q : X}
variable {a₀ : OpenPartialHomeomorph X (F × K₀)} {b₀ : OpenPartialHomeomorph Y (F × K₀)}
variable {a₁ : OpenPartialHomeomorph X (F × K₁)} {b₁ : OpenPartialHomeomorph Y (F × K₁)}

/-- When the second genuine matched chart is centered at an actual
point of the first, its own original value is an actual nonempty
overlap, and the old kernel coordinate maps to zero on both sides.
This is the entry-point assertion, not another one-chart IFT proof. -/
theorem actual_matched_neighbor_center_on_overlap
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ (μ₀ q) a₁ b₁)
    (_hq : q ∈ a₀.source) (_hq₁ : q ∈ a₁.source) (_hCenter : a₁ q = (0,0)) :
    let h : c+(a₀ q).1 = μ₀ q+0 :=
      (C₀.sourceMomentCoordinate q _hq).symm.trans (add_zero (μ₀ q)).symm
    let τ₀ := markedNativeLevelCoordinateOverlap a₀ a₁ μ₀
      C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h
    let τ₁ := markedNativeLevelCoordinateOverlap b₀ b₁ μ₁
      C₀.targetMomentCoordinate C₁.targetMomentCoordinate h
    (a₀ q).2 ∈ τ₀.source ∧ (a₀ q).2 ∈ τ₁.source ∧
      τ₀ (a₀ q).2 = 0 ∧ τ₁ (a₀ q).2 = 0 :=
  let h : c+(a₀ q).1 = μ₀ q+0 :=
    (C₀.sourceMomentCoordinate q _hq).symm.trans (add_zero (μ₀ q)).symm
  let τ₀ := markedNativeLevelCoordinateOverlap a₀ a₁ μ₀
    C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h
  let τ₁ := markedNativeLevelCoordinateOverlap b₀ b₁ μ₁
    C₀.targetMomentCoordinate C₁.targetMomentCoordinate h
  let hInv : a₀.symm ((a₀ q).1,(a₀ q).2) = q := a₀.left_inv _hq
  let hm : (a₀ q).2 ∈ τ₀.source :=
    ⟨a₀.map_source _hq,Eq.mpr (congrArg (fun z : X => z ∈ a₁.source) hInv) _hq₁⟩
  let hm' : (a₀ q).2 ∈ τ₁.source := (actual_matched_regular_level_overlap_source C₀ C₁ h) ▸ hm
  let hf : τ₀ (a₀ q).2 = 0 :=
    (congrArg (fun y : X => (a₁ y).2) hInv).trans (congrArg Prod.snd _hCenter)
  let hf' : τ₁ (a₀ q).2 = 0 := (actual_matched_regular_level_overlap_forward C₀ C₁ h hm).symm.trans hf
  ⟨hm,hm',hf,hf'⟩

end Cannas.ActualCoisotropicAffine
