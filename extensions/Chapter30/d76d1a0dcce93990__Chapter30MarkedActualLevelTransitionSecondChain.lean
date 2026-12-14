import CannasHarness.Chapter30MarkedActualNormalizedLevelGerm

/-! The genuine normalized level transition measures the entire
tangential difference of the physical second derivatives. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Topology

variable {V F K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Twice differentiate the physical representative identity. There
is no independent second jet assigned to the coordinate change. -/
theorem marked_level_transition_second_chain_from_germ
    {μ : V → F} {q : V} {g₀ g₁ : K → V} {j : K →L[ℝ] V} {σ : K → K}
    (G₁ : MarkedActualLevelParametrizationGerm μ q g₁ j)
    (hs : ContDiffAt ℝ 2 σ 0) (h0 : σ 0 = 0)
    (hD : HasFDerivAt σ (ContinuousLinearMap.id ℝ K) 0)
    (hEq : (g₁ ∘ σ) =ᶠ[𝓝 0] g₀) (k l : K) :
    j (markedAffineSecondJet σ 0 k l) =
      markedAffineSecondJet g₀ 0 k l - markedAffineSecondJet g₁ 0 k l := by
  have H₁ : ContDiffAt ℝ 2 g₁ (σ 0) := h0.symm ▸ G₁.smoothAt
  have HH := marked_affine_second_chain hs H₁ k l
  have EJ : markedAffineSecondJet (g₁ ∘ σ) 0 = markedAffineSecondJet g₀ 0 :=
    (hEq.fderiv (𝕜:=ℝ)).fderiv_eq
  rw [EJ,h0,hD.fderiv,G₁.jet.fderiv] at HH
  change markedAffineSecondJet g₀ 0 k l =
    j (markedAffineSecondJet σ 0 k l) + markedAffineSecondJet g₁ 0 k l at HH
  exact eq_sub_of_add_eq HH.symm

/-- A jet description on the actual forward and reverse domains of
the genuine open level transition. -/
structure MarkedNativeLevelSecondTransitionFacts
    (τ : OpenPartialHomeomorph K K) (g₀ g₁ : K → V) (j : K →L[ℝ] V) : Prop where
  sourceCenter : (0:K) ∈ τ.source
  targetCenter : (0:K) ∈ τ.target
  forwardAcceleration : ∀ k l : K, j (markedAffineSecondJet τ 0 k l) =
    markedAffineSecondJet g₀ 0 k l - markedAffineSecondJet g₁ 0 k l
  inverseAcceleration : ∀ k l : K, j (markedAffineSecondJet τ.symm 0 k l) =
    markedAffineSecondJet g₁ 0 k l - markedAffineSecondJet g₀ 0 k l

/-- Use the exact physical representative identity on each true
overlap domain, the validated identity first jet, and the actual
twice-differentiability of the two coordinate functions there. -/
theorem marked_actual_normalized_level_second_transition
    {μ : V → F} {q : V} {a₀ a₁ : OpenPartialHomeomorph V (F × K)}
    {R₀ R₁ : F →L[ℝ] V} {j : K →L[ℝ] V}
    (C₀ : MarkedNormalizedActualMomentChart μ q a₀ R₀ j)
    (C₁ : MarkedNormalizedActualMomentChart μ q a₁ R₁ j)
    (Δ : F →L[ℝ] K) (hΔ : ∀ w, j (Δ w) = R₀ w-R₁ w) :
    let τ := markedNativeLevelCoordinateOverlap a₀ a₁ μ (t:=0) (s:=0)
      C₀.momentCoordinate C₁.momentCoordinate rfl
    MarkedNativeLevelSecondTransitionFacts τ (markedLevelPoint a₀ 0)
      (markedLevelPoint a₁ 0) j := by
  let τ := markedNativeLevelCoordinateOverlap a₀ a₁ μ (t:=0) (s:=0)
    C₀.momentCoordinate C₁.momentCoordinate rfl
  let g₀ := markedLevelPoint a₀ (0 : F)
  let g₁ := markedLevelPoint a₁ (0 : F)
  obtain ⟨hS,hT,h0,h1,hF,hI⟩ := marked_actual_normalized_zero_slice_transition_jet C₀ C₁ Δ hΔ
  have hsF : ContDiffOn ℝ ∞ τ τ.source :=
    marked_native_level_overlap_forward_smooth C₀.momentCoordinate C₁.momentCoordinate rfl
      C₀.inverseSmooth C₁.forwardSmooth
  have hsI : ContDiffOn ℝ ∞ τ.symm τ.target :=
    marked_native_level_overlap_inverse_smooth C₀.momentCoordinate C₁.momentCoordinate rfl
      C₀.forwardSmooth C₁.inverseSmooth
  have hrep : (g₁ ∘ τ) =ᶠ[𝓝 (0:K)] g₀ := by
    filter_upwards [τ.open_source.mem_nhds hS] with z hz
    exact marked_native_level_overlap_same_point C₀.momentCoordinate C₁.momentCoordinate rfl z hz
  have hrep' : (g₀ ∘ τ.symm) =ᶠ[𝓝 (0:K)] g₁ := by
    filter_upwards [τ.open_target.mem_nhds hT] with z hz
    exact marked_native_level_overlap_same_point C₁.momentCoordinate C₀.momentCoordinate rfl z hz
  have hn : (2 : ℕ∞ω) ≤ ∞ := by
    change ((2 : ENat) : ℕ∞ω) ≤ ∞
    exact WithTop.coe_le_coe.mpr le_top
  have hFF := (hsF.contDiffAt (τ.open_source.mem_nhds hS)).of_le hn
  have hII := (hsI.contDiffAt (τ.open_target.mem_nhds hT)).of_le hn
  exact ⟨hS,hT,
    marked_level_transition_second_chain_from_germ
      (marked_actual_normalized_level_decode_germ C₁) hFF h0 hF hrep,
    marked_level_transition_second_chain_from_germ
      (marked_actual_normalized_level_decode_germ C₀) hII h1 hI hrep'⟩

end Cannas.ActualCoisotropicAffine
