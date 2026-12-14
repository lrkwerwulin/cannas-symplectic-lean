import CannasHarness.Chapter30MarkedActualSignedWindowUnion

/-! Actual local solutions in the invariant core, their equality
on overlaps of different marked windows, and true equivariance in
both clock signs. Equality uses the proved trapping and uniqueness
of actual curves, not a chosen family of coordinate identifications. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 580000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Topology

local notation "I" => (Icc (0 : ℝ) 1)

section ActualCurves

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

structure MarkedOrbitSelectedCurve (F : X × ℝ → X) (D : Set (X × ℝ)) (p : X) : Prop where
  initial : markedPicardLimit F p 0 = p
  solves : markedUnitCurveSolves F (markedPicardLimit F p)
  graphIn : MapsTo (fun t : ℝ => (markedPicardLimit F p t,t)) I D
  unique : ∀ γ : ℝ → X, markedUnitCurveSolves F γ → γ 0 = p → EqOn (markedPicardLimit F p) γ I

theorem MarkedSpatialSmallWindow.orbit_selected_curve
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.ball c (r/2)) :
    MarkedOrbitSelectedCurve F D p := by
  obtain ⟨h0,hPath,hSol⟩ := W.picard.limit_solves_unit (Metric.ball_subset_closedBall hp)
  exact ⟨h0,hSol,W.picard.path_in_domain hPath,fun _ hζ hs => W.picard.limit_unique_actual hp hζ hs⟩

theorem marked_actual_local_window_curve_overlap
    {F : X × ℝ → X} {D₁ D₂ : Set (X × ℝ)} {c₁ c₂ p : X} {r₁ r₂ : ℝ}
    (W₁ : MarkedSpatialSmallWindow F D₁ c₁ r₁) (W₂ : MarkedSpatialSmallWindow F D₂ c₂ r₂)
    (hp₁ : p ∈ Metric.ball c₁ (r₁/2)) (hp₂ : p ∈ Metric.ball c₂ (r₂/2))
    {γ₁ γ₂ : ℝ → X} (h₁ : markedUnitCurveSolves F γ₁) (h₂ : markedUnitCurveSolves F γ₂)
    (h₁₀ : γ₁ 0 = p) (h₂₀ : γ₂ 0 = p) : EqOn γ₁ γ₂ I :=
  (W₁.picard.limit_unique_actual hp₁ h₁ h₁₀).symm.trans (W₂.picard.limit_unique_actual hp₂ h₂ h₂₀)

omit [CompleteSpace X] in
theorem MarkedOrbitSelectedCurve.commute_with_linear_action
    {F : X × ℝ → X} {D : Set (X × ℝ)} {p : X}
    (H : MarkedOrbitSelectedCurve F D p) (L : X →L[ℝ] X) (H' : MarkedOrbitSelectedCurve F D (L p))
    (hCov : ∀ (q : X) (t : ℝ), (q,t) ∈ D → F (L q,t) = L (F (q,t))) :
    EqOn (markedPicardLimit F (L p)) (fun t => L (markedPicardLimit F p t)) I := by
  apply H'.unique
  · intro t ht
    let γ := markedPicardLimit F p
    have hL : HasFDerivAt L L (γ t) := L.hasFDerivAt
    have hd := hL.comp_hasDerivWithinAt t (H.solves t ht)
    change HasDerivWithinAt (fun u => L (γ u)) (L (F (γ t,t))) I t at hd
    rw [← hCov (γ t) t (H.graphIn ht)] at hd
    exact hd
  · exact congrArg L H.initial

end ActualCurves

section ActualSigned

variable {G : Type} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "V" => (E × N)
local notation "Two" => (V [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (V →L[ℝ] ℝ)
local notation "R" => (splitLinearRepresentation ρ η)
local notation "F(" B "," δ "," α ")" => (markedRelativeMoserVector B δ α)
local notation "Fb(" B "," δ "," α ")" =>
  (markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α))
local notation "D(" O "," B "," δ ")" => (markedPencilLocus B δ (markedRadialCore O))
local notation "Db(" O "," B "," δ ")" =>
  (markedPencilLocus (markedReversePencilBase B δ) (-δ) (markedRadialCore O))

theorem marked_signed_orbit_core_selected_curves
    {O : Set V} {B δ : V → Two} {α : V → Cov} {p : V}
    (hp : p ∈ markedActualSignedOrbitCore ρ η O B δ α) :
    MarkedOrbitSelectedCurve F(B,δ,α) D(O,B,δ) p ∧ MarkedOrbitSelectedCurve Fb(B,δ,α) Db(O,B,δ) p := by
  obtain ⟨_,_,W,hp'⟩ := markedActualSignedOrbitCore_subset_union ρ η O B δ α hp
  exact ⟨W.forward.orbit_selected_curve hp',W.reflected.orbit_selected_curve hp'⟩

theorem marked_actual_signed_centered_window_overlap
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    {y₁ y₂ : E} {r₁ r₂ : ℝ} {p : V}
    (W₁ : MarkedActualCenteredSignedWindow O B δ α y₁ r₁)
    (W₂ : MarkedActualCenteredSignedWindow O B δ α y₂ r₂)
    (hp₁ : p ∈ Metric.ball (y₁,(0:N)) (r₁/2)) (hp₂ : p ∈ Metric.ball (y₂,(0:N)) (r₂/2))
    {γ₁ γ₂ ζ₁ ζ₂ : ℝ → V}
    (hf₁ : markedUnitCurveSolves F(B,δ,α) γ₁) (hf₂ : markedUnitCurveSolves F(B,δ,α) γ₂)
    (hb₁ : markedUnitCurveSolves Fb(B,δ,α) ζ₁) (hb₂ : markedUnitCurveSolves Fb(B,δ,α) ζ₂)
    (hf₁₀ : γ₁ 0 = p) (hf₂₀ : γ₂ 0 = p) (hb₁₀ : ζ₁ 0 = p) (hb₂₀ : ζ₂ 0 = p) :
    EqOn γ₁ γ₂ I ∧ EqOn ζ₁ ζ₂ I :=
  ⟨marked_actual_local_window_curve_overlap W₁.forward W₂.forward hp₁ hp₂ hf₁ hf₂ hf₁₀ hf₂₀,
   marked_actual_local_window_curve_overlap W₁.reflected W₂.reflected hp₁ hp₂ hb₁ hb₂ hb₁₀ hb₂₀⟩

theorem MarkedActualMoserPencilData.signed_orbit_core_curves_equivariant
    {O : Set V} {B δ : V → Two} {α : V → Cov}
    (h : MarkedActualMoserPencilData ρ η O B δ α)
    {p : V} (hp : p ∈ markedActualSignedOrbitCore ρ η O B δ α) (g : G) :
    EqOn (markedPicardLimit F(B,δ,α) (R g p))
        (fun t => R g (markedPicardLimit F(B,δ,α) p t)) I ∧
      EqOn (markedPicardLimit Fb(B,δ,α) (R g p))
        (fun t => R g (markedPicardLimit Fb(B,δ,α) p t)) I := by
  have hg := markedActualSignedOrbitCore_mapsTo ρ η O B δ α g hp
  obtain ⟨Hf,Hb⟩ := marked_signed_orbit_core_selected_curves ρ η hp
  obtain ⟨Hfg,Hbg⟩ := marked_signed_orbit_core_selected_curves ρ η hg
  let L : V →L[ℝ] V := (R g).toContinuousLinearMap
  refine ⟨Hf.commute_with_linear_action L Hfg (h.fieldCovariance g),?_⟩
  refine Hb.commute_with_linear_action L Hbg ?_
  intro q t hqt
  have hd := (marked_reverse_pencil_locus_iff B δ (markedRadialCore O) q t).1 hqt
  change Fb(B,δ,α) (R g q,t) = R g (Fb(B,δ,α) (q,t))
  simp only [marked_reverse_relative_field_at_clock,h.fieldCovariance g q (1-t) hd,map_neg]

end ActualSigned

end Cannas.ActualCoisotropicAffine
