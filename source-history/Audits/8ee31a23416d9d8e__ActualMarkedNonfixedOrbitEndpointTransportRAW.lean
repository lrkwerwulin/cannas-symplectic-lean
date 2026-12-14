import CannasHarness.Chapter30MarkedNonfixedTransportClosedAffineInput

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped ContDiff Manifold Topology

private abbrev X := ℝ × ℝ
private abbrev Ω := X [⋀^Fin 2]→L[ℝ] ℝ

private def seed : X →L[ℝ] (X →L[ℝ] ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def area : Ω := markedExteriorOne (fun p : X => seed p) 0

private theorem area_slots (u v : X) : area ![u,v] = u.1*v.2-v.1*u.2 := by
  rw [area,markedExteriorOne_on_slots seed.hasFDerivAt,markedOneDerivativePair_apply]
  rfl

private theorem area_basis : area ![((1:ℝ),0),(0,1)] = 1 := by
  norm_num [area_slots]

private def B (_ : X) : Ω := area
private def C (p : X) : Ω := (1+p.1*p.2) • area
private def A (_ : ℝ) : X ≃L[ℝ] X := ContinuousLinearEquiv.refl ℝ X
private def a : OpenPartialHomeomorph X X := OpenPartialHomeomorph.refl X
private def δ : X → Ω := markedTwoDifference a B C
private def α : X → X →L[ℝ] ℝ := markedRadialPrimitive δ
private def phaseOne : Unit →* ℝ ≃L[ℝ] ℝ := 1
local notation "R" => (splitLinearRepresentation phaseOne phaseOne)

private theorem phaseOne_apply (g : Unit) (p : X) : R g p = p := by
  rw [splitLinearRepresentation_apply]
  rfl

private theorem aJet : (a : X → X) = markedAffineJet A := by
  funext p
  change p = (p.1,0)+(0,p.2)
  simp

private theorem dimX : Module.finrank ℝ X = 2 := by
  norm_num [Module.finrank_prod,Module.finrank_self]

private theorem three_zero (t : X [⋀^Fin 3]→L[ℝ] ℝ) : t = 0 := by
  ext w
  have hW : ¬ LinearIndependent ℝ w := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [dimX] at hh
    norm_num at hh
  exact t.toAlternatingMap.map_linearDependent w hW

private theorem sourceND (p : X) : markedTwoLeftNondegenerate (B p) := by
  intro u hu
  have h₁ := hu ((0:ℝ),1)
  have h₂ := hu ((1:ℝ),0)
  rw [B,area_slots] at h₁ h₂
  apply Prod.ext
  · simpa using h₁
  · simpa using h₂

private theorem form_pullback_seed : markedTwoPullback a C = C := by
  funext p
  have hd : fderiv ℝ (a : X → X) p = ContinuousLinearMap.id ℝ X := (hasFDerivAt_id p).fderiv
  ext w
  change C p ((fderiv ℝ (a : X → X) p : X → X) ∘ w) = C p w
  have hw : (ContinuousLinearMap.id ℝ X : X → X) ∘ w = w := rfl
  rw [hd,hw]

private theorem final_form_exact : markedSignedOrbitEndpointForm B δ = C :=
  (marked_signed_orbit_endpoint_form_of_actual_difference a B C).trans form_pullback_seed

private theorem original_model_transport :
    ∃ Φ : OpenPartialHomeomorph X X, MarkedNonfixedOrbitEndpointSignedTransport phaseOne phaseOne a.source B δ α Φ ∧
      EqOn (markedTwoPullback Φ C) B Φ.source ∧ EqOn (markedTwoPullback Φ.symm B) C Φ.target := by
  have hC : ContDiff ℝ ∞ C := by
    have hf : ContDiff ℝ ∞ (Prod.fst : X → ℝ) := contDiff_fst
    have hg : ContDiff ℝ ∞ (Prod.snd : X → ℝ) := contDiff_snd
    exact (contDiff_const.add (hf.mul hg)).smul contDiff_const
  have hphase : Continuous (fun q : Unit × ℝ => phaseOne q.1 q.2) := continuous_snd
  have hA (y : ℝ) (_ : (y,(0:ℝ)) ∈ a.source) :
      ContDiffAt ℝ ∞ (fun z => (A z : X →L[ℝ] X)) y ∧
      (∀ u : ℝ, A y (u,0) = (u,0)) ∧
      (C (y,0)).compContinuousLinearMap (A y : X →L[ℝ] X) = B (y,0) := by
    refine ⟨?_,fun _ => rfl,?_⟩
    · change ContDiffAt ℝ ∞ (fun _ : ℝ => ((ContinuousLinearEquiv.refl ℝ X) : X →L[ℝ] X)) y
      exact contDiffAt_const
    · ext w
      change (1+y*(0:ℝ)) * area w = area w
      simp
  have hB' (g : Unit) (p : X) (_ : p ∈ a.source) (u v : X) :
      B (R g p) ![R g u,R g v] = B p ![u,v] := by simp only [phaseOne_apply]
  have hC' (g : Unit) (p : X) (_ : p ∈ a.target) (u v : X) :
      C (R g p) ![R g u,R g v] = C p ![u,v] := by simp only [phaseOne_apply]
  obtain ⟨T,hF,hBack⟩ := actual_marked_nonfixed_signed_endpoint_from_closed_affine phaseOne phaseOne phaseOne A a
    aJet contDiff_id.contDiffOn (fun _ _ _ => mem_univ _) (fun _ _ _ => rfl)
    hphase hphase B C contDiffOn_const hC.contDiffOn (fun p _ => three_zero (markedExteriorTwo B p))
    (fun p _ => three_zero (markedExteriorTwo C p)) hB' hC' hA (fun y _ => sourceND (y,0))
  rw [form_pullback_seed] at hF hBack
  exact ⟨_,T,hF,hBack⟩

-- Literal nonconstant closed target from original affine input: both
-- pullback directions, both original nondegeneracies, and actual closed
-- target, not a supplied primitive or a formal alternating identity.
example :
    ∃ Φ : OpenPartialHomeomorph X X,
      ((1:ℝ),0) ∈ Φ.source ∧ ((1:ℝ),0) ∈ Φ.target ∧
      EqOn (markedTwoPullback Φ C) B Φ.source ∧ EqOn (markedTwoPullback Φ.symm B) C Φ.target ∧
      (∀ p ∈ Φ.source, markedTwoLeftNondegenerate (B p)) ∧
      (∀ q ∈ Φ.target, markedTwoLeftNondegenerate (C q)) ∧
      (∀ q ∈ Φ.target, markedExteriorTwo C q = 0) := by
  obtain ⟨Φ,T,hF,hBack⟩ := original_model_transport
  have hm := T.endpoint.marked 1
  have hY := T.targetFormNondegenerate
  have hCl := T.targetFormClosed
  rw [final_form_exact] at hY hCl
  exact ⟨Φ,hm.1.2 (mem_univ _),hm.2.1.2 (mem_univ _),hF,hBack,T.sourceFormNondegenerate,hY,hCl⟩

-- The position-dependent perturbation forces a genuinely changed
-- off-mark point of the actual signed terminal map near (1,0).
example :
    ∃ Φ : OpenPartialHomeomorph X X, EqOn (markedTwoPullback Φ C) B Φ.source ∧
      ∃ p ∈ Φ.source, p.2 ≠ 0 ∧ Φ p ≠ p := by
  obtain ⟨Φ,T,hF,_⟩ := original_model_transport
  refine ⟨Φ,hF,?_⟩
  by_contra! hsame
  have hc : ((1:ℝ),0) ∈ Φ.source := (T.endpoint.marked 1).1.2 (mem_univ _)
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.1 Φ.open_source ((1:ℝ),0) hc
  let p : X := (1,ε/2)
  have hp : p ∈ Φ.source := hBall (by
    rw [Metric.mem_ball]
    change dist ((1:ℝ),ε/2) ((1:ℝ),0) < ε
    rw [dist_prod_same_left,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hpN : p.2 ≠ 0 := (half_pos hε).ne'
  have hOpen : IsOpen {q : X | q.2 ≠ 0} := isOpen_compl_singleton.preimage continuous_snd
  have hNear : ∀ᶠ q : X in 𝓝 p, q ∈ Φ.source ∧ q.2 ≠ 0 :=
    (Φ.open_source.inter hOpen).mem_nhds ⟨hp,hpN⟩
  have hEq : (Φ : X → X) =ᶠ[𝓝 p] id :=
    hNear.mono fun q hq => hsame q hq.1 hq.2
  have hz : Φ p = p := hEq.eq_of_nhds
  have hd : fderiv ℝ (Φ : X → X) p = ContinuousLinearMap.id ℝ X :=
    hEq.fderiv_eq.trans (hasFDerivAt_id p).fderiv
  have h := congrArg (fun form : Ω => form ![((1:ℝ),0),(0,1)]) (hF hp)
  have hval : (1+p.1*p.2)*1 = 1 := by
    simpa only [markedTwoPullback_slots,hz,hd,ContinuousLinearMap.id_apply,B,C,
      ContinuousAlternatingMap.smul_apply,smul_eq_mul,area_basis] using h
  change (1+1*(ε/2))*1 = 1 at hval
  linarith

-- Literal moved-mark invocation in the original general signed pencil
-- scope, preserving both transported forms at different representatives.
example {G E N : Type} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
    {O : Set (E × N)} {B δ : (E × N) → (E × N) [⋀^Fin 2]→L[ℝ] ℝ}
    {α : (E × N) → (E × N) →L[ℝ] ℝ}
    (H : MarkedActualSignedOrbitClockAssembly ρ η O B δ α)
    (M : MarkedActualMoserPencilData ρ η O B δ α)
    (hα : ∀ p ∈ markedRadialCore O, DifferentiableAt ℝ α p)
    (hExt : ∀ p ∈ markedRadialCore O, markedExteriorOne α p = δ p)
    {y : E} (hy : (y,(0:N)) ∈ O) (g : G) (hg : ρ g y ≠ y) :
    let Φ := markedActualSignedOrbitTimeOne ρ η H
    let p : E × N := (y,0)
    let q := splitLinearRepresentation ρ η g p
    p ≠ q ∧ p ∈ Φ.source ∧ q ∈ Φ.target ∧
      markedTwoPullback Φ (markedSignedOrbitEndpointForm B δ) p = B p ∧
      markedTwoPullback Φ.symm B q = markedSignedOrbitEndpointForm B δ q := by
  let Φ := markedActualSignedOrbitTimeOne ρ η H
  let p : E × N := (y,0)
  let RR := splitLinearRepresentation ρ η
  have T := actual_marked_nonfixed_orbit_signed_endpoint_transport ρ η H M hα hExt
  have hP : p ∈ Φ.source := (T.endpoint.marked y).1.2 hy
  have hQ : RR g p ∈ Φ.target := (T.endpoint.phase g).2.1 ((T.endpoint.marked y).2.1.2 hy)
  exact ⟨fun he => hg (congrArg Prod.fst he).symm,hP,hQ,T.forwardPullback hP,T.reversePullback hQ⟩

#print axioms marked_signed_orbit_endpoint_form_add
#print axioms actual_marked_nonfixed_orbit_signed_endpoint_transport
#print axioms marked_signed_orbit_endpoint_form_of_actual_difference
#print axioms actual_marked_nonfixed_signed_endpoint_from_closed_affine
end Cannas.ActualCoisotropicAffine
