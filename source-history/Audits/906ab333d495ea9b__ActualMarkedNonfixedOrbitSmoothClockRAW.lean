import CannasHarness.Chapter30MarkedNonfixedOrbitSmoothClock

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 610000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Topology

private abbrev G := Multiplicative (Fin 2)
private abbrev X := ℝ × ℝ
private abbrev Ω := X [⋀^Fin 2]→L[ℝ] ℝ
local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩
local notation "I" => (Icc (0 : ℝ) 1)

private def phaseSeed (g : G) : ℝ ≃L[ℝ] ℝ :=
  if g.toAdd = 0 then 1 else ContinuousLinearEquiv.neg ℝ

private theorem phaseSeed_pos (g : G) (h : g.toAdd = 0) (a : ℝ) :
    phaseSeed g a = a := by
  change (if g.toAdd = 0 then (1 : ℝ ≃L[ℝ] ℝ) else ContinuousLinearEquiv.neg ℝ) a =
    (1 : ℝ ≃L[ℝ] ℝ) a
  rw [if_pos h]

private theorem phaseSeed_neg (g : G) (h : g.toAdd ≠ 0) (a : ℝ) :
    phaseSeed g a = -a := by simp [phaseSeed,h]

private def phase : G →* ℝ ≃L[ℝ] ℝ where
  toFun := phaseSeed
  map_one' := by
    change phaseSeed (Multiplicative.ofAdd (0 : Fin 2)) = 1
    simp [phaseSeed]
  map_mul' g h := by
    have hcases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    have t00 : (0 : Fin 2) + 0 = 0 := by decide
    have t01 : (0 : Fin 2) + 1 = 1 := by decide
    have t10 : (1 : Fin 2) + 0 = 1 := by decide
    have t11 : (1 : Fin 2) + 1 = 0 := by decide
    have hne : (1 : Fin 2) ≠ 0 := by decide
    apply ContinuousLinearEquiv.ext
    funext x
    change phaseSeed (Multiplicative.ofAdd (g.toAdd+h.toAdd)) x =
      phaseSeed (Multiplicative.ofAdd g.toAdd) (phaseSeed (Multiplicative.ofAdd h.toAdd) x)
    have h0 (a : ℝ) : phaseSeed (Multiplicative.ofAdd (0 : Fin 2)) a = a :=
      phaseSeed_pos _ rfl a
    have h1 (a : ℝ) : phaseSeed (Multiplicative.ofAdd (1 : Fin 2)) a = -a :=
      phaseSeed_neg _ hne a
    rcases hcases g.toAdd with hg|hg <;> rcases hcases h.toAdd with hh|hh
    · simp only [hg,hh,t00,h0]
    · simp only [hg,hh,t01,h0,h1]
    · simp only [hg,hh,t10,h0,h1]
    · simp only [hg,hh,t11,h0,h1,neg_neg]

local notation "R" => (splitLinearRepresentation phase phase)

private def flip : G := Multiplicative.ofAdd 1

private theorem act_pos (g : G) (h : g.toAdd = 0) (p : X) : R g p = p := by
  rw [splitLinearRepresentation_apply]
  change (phaseSeed g p.1,phaseSeed g p.2) = p
  exact Prod.ext (phaseSeed_pos g h p.1) (phaseSeed_pos g h p.2)

private theorem act_neg (g : G) (h : g.toAdd ≠ 0) (p : X) : R g p = -p := by
  rw [splitLinearRepresentation_apply]
  change (phaseSeed g p.1,phaseSeed g p.2) = -p
  exact Prod.ext (phaseSeed_neg g h p.1) (phaseSeed_neg g h p.2)

private theorem act_flip (p : X) : R flip p = -p := act_neg flip (by decide) p

private theorem phase_continuous : Continuous (fun q : G × ℝ => phase q.1 q.2) := by
  have hL : Continuous (fun g : G => (phase g : ℝ →L[ℝ] ℝ)) := continuous_of_discreteTopology
  exact (hL.comp continuous_fst).clm_apply continuous_snd

private def seed : X →L[ℝ] (X →L[ℝ] ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def area : Ω := markedExteriorOne (fun p : X => seed p) 0

private theorem area_slots (u v : X) : area ![u,v] = u.1*v.2-v.1*u.2 := by
  rw [area,markedExteriorOne_on_slots seed.hasFDerivAt,markedOneDerivativePair_apply]
  rfl

private def B (_ : X) : Ω := area
private def C (p : X) : Ω := (1+p.2^2) • area
private def A (_ : ℝ) : X ≃L[ℝ] X := ContinuousLinearEquiv.refl ℝ X
private def e : OpenPartialHomeomorph X X := OpenPartialHomeomorph.refl X
private def δ : X → Ω := markedTwoDifference e B C
private def α : X → X →L[ℝ] ℝ := markedRadialPrimitive δ
local notation "F" => (markedRelativeMoserVector B δ α)
local notation "Fb" => (markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α))
local notation "S" => (markedActualSignedOrbitCore phase phase e.source B δ α)

private theorem eJet : (e : X → X) = markedAffineJet A := by
  funext p
  change p = (p.1,0)+(0,p.2)
  simp

private theorem equiv_B (g : G) (p u v : X) : B (R g p) ![R g u,R g v] = B p ![u,v] := by
  by_cases h : g.toAdd = 0
  · simp only [act_pos g h]
  · simp only [act_neg g h,B,area_slots,Prod.fst_neg,Prod.snd_neg,neg_mul_neg]

private theorem equiv_C (g : G) (p u v : X) : C (R g p) ![R g u,R g v] = C p ![u,v] := by
  by_cases h : g.toAdd = 0
  · simp only [act_pos g h]
  · simp only [act_neg g h,C,ContinuousAlternatingMap.smul_apply,Prod.snd_neg,area_slots,
      Prod.fst_neg,neg_mul_neg,neg_sq]

private theorem dimX : Module.finrank ℝ X = 2 := by
  norm_num [Module.finrank_prod,Module.finrank_self]

private theorem three_zero (J : X [⋀^Fin 3]→L[ℝ] ℝ) : J = 0 := by
  ext w
  have hw : ¬ LinearIndependent ℝ w := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [dimX] at hh
    norm_num at hh
  exact J.toAlternatingMap.map_linearDependent w hw

private theorem sourceND (p : X) : markedTwoLeftNondegenerate (B p) := by
  intro u hu
  have h₁ := hu ((0:ℝ),1)
  have h₂ := hu ((1:ℝ),0)
  rw [B,area_slots] at h₁ h₂
  apply Prod.ext
  · simpa using h₁
  · simpa using h₂

private theorem original_data : MarkedActualMoserPencilData phase phase e.source B δ α := by
  have hC : ContDiff ℝ ∞ C := by
    have hs : ContDiff ℝ ∞ (Prod.snd : X → ℝ) := contDiff_snd
    exact (contDiff_const.add (hs.pow 2)).smul contDiff_const
  have hmark (y : ℝ) (_ : (y,(0:ℝ)) ∈ e.source) :
      ContDiffAt ℝ ∞ (fun z => (A z : X →L[ℝ] X)) y ∧
      (∀ u : ℝ, A y (u,0) = (u,0)) ∧
      (C (y,0)).compContinuousLinearMap (A y : X →L[ℝ] X) = B (y,0) := by
    refine ⟨?_,fun _ => rfl,?_⟩
    · change ContDiffAt ℝ ∞ (fun _ : ℝ => ((ContinuousLinearEquiv.refl ℝ X) : X →L[ℝ] X)) y
      exact contDiffAt_const
    · ext w
      change (1+(0:ℝ)^2) * area w = area w
      norm_num
  have hE : ContDiffOn ℝ ∞ e e.source := contDiff_id.contDiffOn
  exact actual_affine_window_smooth_relative_moser_pencil phase phase phase A e eJet hE
    (fun _ _ _ => mem_univ _) (fun _ _ _ => rfl) B C
    contDiffOn_const hC.contDiffOn (fun p _ => three_zero (markedExteriorTwo B p))
    (fun p _ => three_zero (markedExteriorTwo C p)) (fun g p _ => equiv_B g p)
    (fun g p _ => equiv_C g p) hmark (fun y _ => sourceND (y,0))

private theorem H : MarkedActualSignedOrbitClockAssembly phase phase e.source B δ α :=
  actual_marked_signed_orbit_clock_assembly phase phase phase_continuous phase_continuous original_data

-- The true core contains a genuinely moved orbit, not just fixed points.
example :
    R flip ((1:ℝ),0) = ((-1:ℝ),0) ∧ R flip ((1:ℝ),0) ≠ ((1:ℝ),0) ∧
    IsOpen S ∧ range (fun g : G => R g ((1:ℝ),0)) ⊆ S ∧
    (∀ t ∈ I, markedPicardLimit F ((1:ℝ),0) t = (1,0) ∧
      markedPicardLimit Fb ((-1:ℝ),0) t = (-1,0)) := by
  have hneg : R flip ((1:ℝ),0) = ((-1:ℝ),0) := by rw [act_flip]; simp
  have hne : R flip ((1:ℝ),0) ≠ ((1:ℝ),0) := by
    rw [hneg]
    intro h
    have hh := congrArg (Prod.fst : X → ℝ) h
    norm_num at hh
  exact ⟨hneg,hne,H.coreOpen,H.marked_orbit_in_open_core phase phase (y := 1) (mem_univ _),
    fun t ht => ⟨(H.markedStationary 1 (mem_univ _) t ht).1,
      (H.markedStationary (-1) (mem_univ _) t ht).2⟩⟩

-- Two actual distinct centered windows overlap. Any correctly solved
-- independently supplied forward and backward curves at that point agree.
example :
    ∃ (y₁ y₂ : ℝ) (r₁ r₂ : ℝ) (p : X),
      y₁ ≠ y₂ ∧ p ∈ Metric.ball (y₁,(0:ℝ)) (r₁/2) ∧ p ∈ Metric.ball (y₂,(0:ℝ)) (r₂/2) ∧
      MarkedActualCenteredSignedWindow e.source B δ α y₁ r₁ ∧
      MarkedActualCenteredSignedWindow e.source B δ α y₂ r₂ ∧
      (∀ γ₁ γ₂ ζ₁ ζ₂ : ℝ → X,
        markedUnitCurveSolves F γ₁ → markedUnitCurveSolves F γ₂ →
        markedUnitCurveSolves Fb ζ₁ → markedUnitCurveSolves Fb ζ₂ →
        γ₁ 0 = p → γ₂ 0 = p → ζ₁ 0 = p → ζ₂ 0 = p → EqOn γ₁ γ₂ I ∧ EqOn ζ₁ ζ₂ I) := by
  obtain ⟨r₁,W₁⟩ := MarkedActualMoserPencilData.centered_signed_window phase phase original_data
    (y := 1) (mem_univ _)
  let y₂ : ℝ := 1+r₁/4
  obtain ⟨r₂,W₂⟩ := MarkedActualMoserPencilData.centered_signed_window phase phase original_data
    (y := y₂) (mem_univ _)
  let p : X := (y₂,0)
  have hr := W₁.forward.picard.radiusPos
  have hne : (1:ℝ) ≠ y₂ := by
    dsimp [y₂]
    linarith
  have hp₁ : p ∈ Metric.ball ((1:ℝ),0) (r₁/2) := by
    rw [Metric.mem_ball]
    change dist (y₂,(0:ℝ)) ((1:ℝ),0) < r₁/2
    rw [dist_prod_same_right,Real.dist_eq,show y₂-1=r₁/4 by dsimp [y₂]; ring,
      abs_of_pos (by positivity)]
    linarith
  have hp₂ : p ∈ Metric.ball (y₂,(0:ℝ)) (r₂/2) :=
    Metric.mem_ball_self (half_pos W₂.forward.picard.radiusPos)
  exact ⟨1,y₂,r₁,r₂,p,hne,hp₁,hp₂,W₁,W₂,fun _ _ _ _ =>
    marked_actual_signed_centered_window_overlap W₁ W₂ hp₁ hp₂⟩

-- The same open core contains actual off-mark points. The selected
-- forward and reflected curves and their true phase equality apply.
example :
    ∃ p ∈ S, p.2 ≠ 0 ∧ R flip p ≠ p ∧
      markedUnitCurveSolves F (markedPicardLimit F p) ∧ markedUnitCurveSolves Fb (markedPicardLimit Fb p) ∧
      EqOn (markedPicardLimit F (R flip p)) (fun t => R flip (markedPicardLimit F p t)) I ∧
      EqOn (markedPicardLimit Fb (R flip p)) (fun t => R flip (markedPicardLimit Fb p t)) I ∧
      ContDiffOn ℝ ∞ (fun q => markedPicardLimit F q 1) S ∧
      ContDiffOn ℝ ∞ (fun q => markedPicardLimit Fb q 1) S := by
  have hc := (H.markIff 1).2 (mem_univ _)
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp H.coreOpen ((1:ℝ),0) hc
  let p : X := (1,ε/2)
  have hp : p ∈ S := hball (by
    rw [Metric.mem_ball]
    change dist ((1:ℝ),ε/2) ((1:ℝ),0) < ε
    rw [dist_prod_same_left,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hne : R flip p ≠ p := by
    rw [act_flip]
    intro hh
    have hj := congrArg (Prod.fst : X → ℝ) hh
    change -(1:ℝ) = 1 at hj
    norm_num at hj
  exact ⟨p,hp,(half_pos hε).ne',hne,(H.actual p hp).1.solves,(H.actual p hp).2.solves,
    (H.equivariant p hp flip).1,(H.equivariant p hp flip).2,H.fixed_clock_smooth phase phase (by norm_num)⟩

#print axioms markedActualSignedWindowUnion_isOpen
#print axioms markedActualSignedWindowUnion_subset_buffer
#print axioms markedActualSignedOrbitCore_isOpen
#print axioms markedActualSignedOrbitCore_mapsTo
#print axioms MarkedActualMoserPencilData.centered_signed_window
#print axioms MarkedActualMoserPencilData.signed_orbit_core_mark_iff
#print axioms marked_actual_local_window_curve_overlap
#print axioms marked_actual_signed_centered_window_overlap
#print axioms marked_signed_orbit_core_selected_curves
#print axioms MarkedActualMoserPencilData.signed_orbit_core_curves_equivariant
#print axioms marked_selected_clock_smooth_of_actual_local_windows
#print axioms actual_marked_signed_orbit_clock_assembly
#print axioms MarkedActualSignedOrbitClockAssembly.marked_orbit_in_open_core
#print axioms MarkedActualSignedOrbitClockAssembly.fixed_clock_smooth
end Cannas.ActualCoisotropicAffine
