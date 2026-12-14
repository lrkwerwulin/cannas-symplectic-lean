import CannasHarness.Chapter30MarkedActualMatchedRegularLevelOverlap

/-! The same original signed restricted two-form in two independently
centered level coordinates. This is an actual derivative change
of coordinates on the common original overlap, not a new form
assumption or a symplectic form on an orbit quotient. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Manifold Topology

section OneAmbient
variable {V F K L : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Literal ambient two-form pulled back by the actual fixed-level
parameterization. No choice of a horizontal complement is made. -/
def markedNativeLevelPullback (a : OpenPartialHomeomorph V (F × K)) (t : F)
    (B : V → (V [⋀^Fin 2]→L[ℝ] ℝ)) (u : K) : K [⋀^Fin 2]→L[ℝ] ℝ :=
  (B (markedLevelPoint a t u)).compContinuousLinearMap (fderiv ℝ (markedLevelPoint a t) u)

variable {a : OpenPartialHomeomorph V (F × K)} {b : OpenPartialHomeomorph V (F × L)}
  {μ : V → F} {c d t s : F}
  (h₁ : ∀ q ∈ a.source, μ q = c+(a q).1)
  (h₂ : ∀ q ∈ b.source, μ q = d+(b q).1) (h : c+t = d+s)

local notation "T" => (markedNativeLevelCoordinateOverlap a b μ h₁ h₂ h)

theorem marked_native_level_signed_coordinate_transition
    (B : V → (V [⋀^Fin 2]→L[ℝ] ℝ))
    (ha : ContDiffOn ℝ ∞ a.symm a.target)
    (hb : ContDiffOn ℝ ∞ b b.source) (hi : ContDiffOn ℝ ∞ b.symm b.target) :
    EqOn (fun u => (markedNativeLevelPullback b s B (T u)).compContinuousLinearMap (fderiv ℝ T u))
      (markedNativeLevelPullback a t B) ((T)).source := by
  intro u hu
  have hTu := ((T)).map_source hu
  have hT : DifferentiableAt ℝ T u :=
    (((marked_native_level_overlap_forward_smooth h₁ h₂ h ha hb) u hu).contDiffAt
      (((T)).open_source.mem_nhds hu)).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ (markedLevelPoint b s) (T u) :=
    (((marked_native_moment_slice_inverse_contDiffOn b s hi) _ hTu.1).contDiffAt
      ((markedNativeMomentSlice b s).2.mem_nhds hTu.1)).differentiableAt (by simp)
  have hPt := marked_native_level_overlap_same_point h₁ h₂ h u hu
  have hNear : markedLevelPoint a t =ᶠ[𝓝 u] markedLevelPoint b s ∘ T := by
    filter_upwards [((T)).open_source.mem_nhds hu] with v hv
    exact (marked_native_level_overlap_same_point h₁ h₂ h v hv).symm
  have hDf := ((hB.hasFDerivAt.comp u hT.hasFDerivAt).congr_of_eventuallyEq hNear).fderiv
  change (markedNativeLevelPullback b s B (T u)).compContinuousLinearMap (fderiv ℝ T u) =
    markedNativeLevelPullback a t B u
  ext v
  change B (markedLevelPoint b s (T u))
    ((fderiv ℝ (markedLevelPoint b s) (T u) : L → V) ∘ ((fderiv ℝ T u : K → L) ∘ v)) =
      B (markedLevelPoint a t u) ((fderiv ℝ (markedLevelPoint a t) u : K → V) ∘ v)
  rw [hPt,hDf]
  rfl

end OneAmbient

variable {X Y F K₀ K₁ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K₀] [NormedSpace ℝ K₀]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁]
variable {e : OpenPartialHomeomorph X Y} {μ₀ : X → F} {μ₁ : Y → F} {c₀ c₁ : F}
variable {a₀ : OpenPartialHomeomorph X (F × K₀)} {b₀ : OpenPartialHomeomorph Y (F × K₀)}
variable {a₁ : OpenPartialHomeomorph X (F × K₁)} {b₁ : OpenPartialHomeomorph Y (F × K₁)}
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)

/-- On the genuine overlap of two matched level patches, all four
representations of the original tensor coincide after the actual
coordinate changes. In particular the two genuine change maps
have equal derivative there, not just matching fiber labels.
The already proved same-chart signed comparison is the input;
it is not reproved, and no overlap law is assumed. -/
theorem actual_matched_regular_level_overlap_signed_restriction
    (C₀ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₀ a₀ b₀)
    (C₁ : MarkedActualMomentOverlapPair e μ₀ μ₁ c₁ a₁ b₁)
    {t s : F} (h : c₀+t = c₁+s)
    {B₀ : X → Two} {B₁ : Y → Two'}
    (_hBase : EqOn (markedNativeLevelPullback b₀ t B₁)
      (markedNativeLevelPullback a₀ t B₀) (markedNativeMomentSlice a₀ t))
    (u : K₀) (_hu : u ∈ (markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h).source) :
    u ∈ (markedNativeLevelCoordinateOverlap b₀ b₁ μ₁ C₀.targetMomentCoordinate C₁.targetMomentCoordinate h).source ∧ fderiv ℝ (markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h) u = fderiv ℝ (markedNativeLevelCoordinateOverlap b₀ b₁ μ₁ C₀.targetMomentCoordinate C₁.targetMomentCoordinate h) u ∧
    markedNativeLevelPullback a₀ t B₀ u = markedNativeLevelPullback b₀ t B₁ u ∧
    (markedNativeLevelPullback a₁ s B₀ ((markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h) u)).compContinuousLinearMap (fderiv ℝ (markedNativeLevelCoordinateOverlap a₀ a₁ μ₀ C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h) u) =
      markedNativeLevelPullback a₀ t B₀ u ∧
    (markedNativeLevelPullback b₁ s B₁ ((markedNativeLevelCoordinateOverlap b₀ b₁ μ₁ C₀.targetMomentCoordinate C₁.targetMomentCoordinate h) u)).compContinuousLinearMap (fderiv ℝ (markedNativeLevelCoordinateOverlap b₀ b₁ μ₁ C₀.targetMomentCoordinate C₁.targetMomentCoordinate h) u) =
      markedNativeLevelPullback a₀ t B₀ u :=
  let τ₀ := markedNativeLevelCoordinateOverlap a₀ a₁ μ₀
    C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate h
  let τ₁ := markedNativeLevelCoordinateOverlap b₀ b₁ μ₁
    C₀.targetMomentCoordinate C₁.targetMomentCoordinate h
  let hU : u ∈ τ₁.source := (actual_matched_regular_level_overlap_source C₀ C₁ h) ▸ _hu
  let hNear : (τ₁ : K₀ → K₁) =ᶠ[𝓝 u] τ₀ :=
    Filter.mem_of_superset (τ₀.open_source.mem_nhds _hu) fun _v hv =>
      (actual_matched_regular_level_overlap_forward C₀ C₁ h hv).symm
  let h0Diff : DifferentiableAt ℝ τ₀ u :=
    (((actual_matched_regular_level_overlap_smooth C₀ C₁ h).1 u _hu).contDiffAt
      (τ₀.open_source.mem_nhds _hu)).differentiableAt
        (fun hZero => ENat.top_ne_zero (WithTop.coe_injective hZero))
  let hD : fderiv ℝ τ₁ u = fderiv ℝ τ₀ u :=
    (h0Diff.hasFDerivAt.congr_of_eventuallyEq hNear).fderiv
  let hOrigin : markedNativeLevelPullback b₀ t B₁ u = markedNativeLevelPullback a₀ t B₀ u :=
    _hBase _hu.1
  let hSourceChange :=
    marked_native_level_signed_coordinate_transition C₀.sourceMomentCoordinate C₁.sourceMomentCoordinate
      h B₀ C₀.sourceChartInverseSmooth C₁.sourceChartSmooth C₁.sourceChartInverseSmooth _hu
  let hTargetChange :=
    marked_native_level_signed_coordinate_transition C₀.targetMomentCoordinate C₁.targetMomentCoordinate
      h B₁ C₀.targetChartInverseSmooth C₁.targetChartSmooth C₁.targetChartInverseSmooth hU
  ⟨hU,hD.symm,hOrigin.symm,hSourceChange,hTargetChange.trans hOrigin⟩

end Cannas.ActualCoisotropicAffine
