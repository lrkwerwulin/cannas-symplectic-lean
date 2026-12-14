import CannasHarness.Chapter30MarkedNonfixedComparisonClosedInput

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 670000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Manifold Topology

private abbrev L := Fin 1 → ℝ
private abbrev X := ℝ × ℝ
private abbrev Y := ℝ × L
private abbrev ΩX := X [⋀^Fin 2]→L[ℝ] ℝ
private abbrev ΩY := Y [⋀^Fin 2]→L[ℝ] ℝ

private def line : L ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ)

private def normal : ℝ ≃L[ℝ] L := (ContinuousLinearEquiv.neg ℝ).trans line.symm
private def aLin : X ≃L[ℝ] Y := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr normal
private def a : OpenPartialHomeomorph X Y := aLin.toHomeomorph.toOpenPartialHomeomorph
private def A (_ : ℝ) : X ≃L[ℝ] Y := aLin

private theorem aLin_mark (y : ℝ) : aLin (y,0) = (y,0) := by
  change (y,normal 0) = (y,0)
  rw [map_zero]

private theorem aJet : (a : X → Y) = markedAffineJet A := by
  funext p
  change aLin p = (p.1,(0:L))+aLin (0,p.2)
  rw [← aLin_mark,← map_add]
  exact (congrArg aLin (Prod.ext (add_zero p.1) (zero_add p.2))).symm

private def seed : X →L[ℝ] (X →L[ℝ] ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def area : ΩX := markedExteriorOne (fun p : X => seed p) 0

private theorem area_slots (u v : X) : area ![u,v] = u.1*v.2-v.1*u.2 := by
  rw [area,markedExteriorOne_on_slots seed.hasFDerivAt,markedOneDerivativePair_apply]
  rfl

private def B (_ : X) : ΩX := area
private def C (q : Y) : ΩY :=
  (1+line q.2) • (area.compContinuousLinearMap (aLin.symm : Y →L[ℝ] X))

private theorem C_smooth : ContDiff ℝ ∞ C := by
  have h1 : ContDiff ℝ ∞ (fun q : Y => line q.2) :=
    (line : L →L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact (contDiff_const.add h1).smul contDiff_const

private theorem dimX : Module.finrank ℝ X = 2 := by
  norm_num [Module.finrank_prod,Module.finrank_self]

private theorem three_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V = 2) (t : V [⋀^Fin 3]→L[ℝ] ℝ) : t = 0 := by
  ext w
  have hW : ¬ LinearIndependent ℝ w := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [hd] at hh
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

private def unitR (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Unit →* V ≃L[ℝ] V := 1
local notation "RX" => (splitLinearRepresentation (unitR ℝ) (unitR ℝ))
local notation "RY" => (splitLinearRepresentation (unitR ℝ) (unitR L))

private theorem phase_X (g : Unit) (p : X) : RX g p = p := by
  rw [splitLinearRepresentation_apply]
  rfl

private theorem phase_Y (g : Unit) (q : Y) : RY g q = q := by
  rw [splitLinearRepresentation_apply]
  rfl

private theorem mark_calibration (y : ℝ) :
    (C (y,(0:L))).compContinuousLinearMap (A y : X →L[ℝ] Y) = B (y,0) := by
  ext w
  change C (y,(0:L)) ((aLin : X → Y) ∘ w) = area w
  have hw : (aLin.symm : Y → X) ∘ ((aLin : X → Y) ∘ w) = w := by
    funext i
    exact aLin.symm_apply_apply (w i)
  rw [C,ContinuousAlternatingMap.smul_apply]
  change (1+line 0)*area ((aLin.symm : Y → X) ∘ ((aLin : X → Y) ∘ w)) = area w
  rw [hw,map_zero,add_zero,one_mul]

private theorem comparison_data :
    ∃ (Φ : OpenPartialHomeomorph X X) (d : OpenPartialHomeomorph X Y),
      MarkedNonfixedOrbitAffineSymplecticComparison (unitR ℝ) (unitR ℝ) (unitR L) A B C a Φ d := by
  have hρ : Continuous (fun q : Unit × ℝ => unitR ℝ q.1 q.2) := continuous_snd
  have hA (y : ℝ) (_ : (y,(0:ℝ)) ∈ a.source) :
      ContDiffAt ℝ ∞ (fun z => (A z : X →L[ℝ] Y)) y ∧
      (∀ u : ℝ, A y (u,0) = (u,0)) ∧
      (C (y,0)).compContinuousLinearMap (A y : X →L[ℝ] Y) = B (y,0) := by
    refine ⟨?_,aLin_mark,mark_calibration y⟩
    change ContDiffAt ℝ ∞ (fun _ : ℝ => (aLin : X →L[ℝ] Y)) y
    exact contDiffAt_const
  have hCov (g : Unit) (p : X) (_ : p ∈ a.source) : a (RX g p) = RY g (a p) := by
    simp only [phase_X,phase_Y]
  have hi₀ (g : Unit) (p : X) (_ : p ∈ a.source) (u v : X) :
      B (RX g p) ![RX g u,RX g v] = B p ![u,v] := by simp only [phase_X]
  have hi₁ (g : Unit) (q : Y) (_ : q ∈ a.target) (u v : Y) :
      C (RY g q) ![RY g u,RY g v] = C q ![u,v] := by simp only [phase_Y]
  have hdY : Module.finrank ℝ Y = 2 := aLin.symm.toLinearEquiv.finrank_eq.trans dimX
  have ha : ContDiffOn ℝ ∞ a a.source := (aLin : X →L[ℝ] Y).contDiff.contDiffOn
  have hai : ContDiffOn ℝ ∞ a.symm a.target := (aLin.symm : Y →L[ℝ] X).contDiff.contDiffOn
  exact ⟨_,_,actual_marked_nonfixed_affine_comparison_from_closed_input (unitR ℝ) (unitR ℝ) (unitR L) A a
    aJet ha hai (fun _ _ _ => mem_univ _) hCov hρ hρ B C contDiffOn_const C_smooth.contDiffOn
    (fun p _ => three_zero dimX (markedExteriorTwo B p)) (fun q _ => three_zero hdY (markedExteriorTwo C q))
    hi₀ hi₁ hA (fun y _ => sourceND (y,0))⟩

-- Literal cross-model forms and exact original open domains. Neither
-- an abstract inverse nor a replacement smooth atlas is used.
example :
    ∃ (Φ : OpenPartialHomeomorph X X) (d : OpenPartialHomeomorph X Y),
      d = markedAffineEndpointComposition a Φ ∧ d.source = Φ.source ∧ d.target = a '' Φ.target ∧
      EqOn (markedTwoPullback d C) B d.source ∧ EqOn (markedTwoPullback d.symm B) C d.target ∧
      (∀ q ∈ d.target, markedTwoLeftNondegenerate (C q)) ∧
      ∃ ψ : Diffeomorph 𝓘(ℝ,X) 𝓘(ℝ,Y) (markedComparisonSourceOpens d) (markedComparisonTargetOpens d) ∞,
        ψ.toEquiv = d.toHomeomorphSourceTarget.toEquiv ∧
        (∀ p : markedComparisonSourceOpens d, ((ψ p : markedComparisonTargetOpens d) : Y) = a (Φ p)) ∧
        (∀ q : markedComparisonTargetOpens d, ((ψ.symm q : markedComparisonSourceOpens d) : X) =
          Φ.symm (a.symm q)) := by
  obtain ⟨Φ,d,T⟩ := comparison_data
  obtain ⟨ψ,hΨ,hF,hI⟩ := T.nativeOpenDiffeomorph
  exact ⟨Φ,d,T.sameComparison,T.source_eq,T.target_eq,T.forwardPullback,T.reversePullback,
    T.targetNondegenerate,ψ,hΨ,fun p => (hF p).trans (congrFun T.forward_eq p),
    fun q => (hI q).trans (congrFun T.inverse_eq q)⟩

-- The comparison has the exact genuine negative normal first jet,
-- including the reciprocal derivative of its actual inverse.
example :
    ∃ d : OpenPartialHomeomorph X Y,
      ((1:ℝ),0) ∈ d.source ∧ ((1:ℝ),0) ∈ d.target ∧
      d ((1:ℝ),0) = (1,0) ∧ d.symm ((1:ℝ),0) = (1,0) ∧
      fderiv ℝ d ((1:ℝ),0) ((0:ℝ),1) = (0,line.symm (-1)) ∧
      fderiv ℝ d.symm ((1:ℝ),0) ((0:ℝ),line.symm (-1)) = (0,1) := by
  obtain ⟨_,d,T⟩ := comparison_data
  have hS := (T.sourceMark 1).2 (mem_univ _)
  have hT := (T.targetMark 1).2 (mem_univ _)
  have hF := T.markedForward 1 hS
  have hI := T.markedReverse 1 hT
  have hN : aLin ((0:ℝ),1) = (0,line.symm (-1)) := rfl
  refine ⟨d,hS,hT,hF.1,hI.1,?_,?_⟩
  · rw [hF.2.fderiv]
    exact hN
  · rw [hI.2.fderiv]
    change aLin.symm ((0:ℝ),line.symm (-1)) = (0,1)
    rw [← hN,aLin.symm_apply_apply]

-- Window-derived native identity jets at a distinctly moved marked
-- representative in the actual nonfixed signed pencil setting.
example {G E N : Type} [Group G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
    {O : Set (E × N)} {B δ : (E × N) → (E × N) [⋀^Fin 2]→L[ℝ] ℝ}
    {α : (E × N) → (E × N) →L[ℝ] ℝ} {Φ : OpenPartialHomeomorph (E × N) (E × N)}
    (T : MarkedNonfixedOrbitEndpointSignedTransport ρ η O B δ α Φ)
    (hM : MarkedActualMoserPencilData ρ η O B δ α)
    {y : E} (hy : (y,(0:N)) ∈ O) (g : G) (hg : ρ g y ≠ y) :
    let q : E × N := (ρ g y,0)
    (y,(0:N)) ≠ q ∧ q ∈ Φ.source ∧ q ∈ Φ.target ∧
      HasFDerivAt Φ (ContinuousLinearMap.id ℝ (E × N)) q ∧
      HasFDerivAt Φ.symm (ContinuousLinearMap.id ℝ (E × N)) q := by
  have hS := (T.endpoint.marked y).1.2 hy
  have hRg := (T.endpoint.phase g).1 hS
  rw [splitLinearRepresentation_apply,map_zero] at hRg
  have hQ := (T.endpoint.marked (ρ g y)).1.1 hRg
  exact ⟨fun he => hg (congrArg Prod.fst he).symm,hRg,(T.endpoint.marked (ρ g y)).2.1.2 hQ,
    MarkedNonfixedOrbitEndpointSignedTransport.marked_endpoint_identity_jets ρ η T hM hQ⟩

#print axioms MarkedNonfixedOrbitEndpointSignedTransport.normal_zero_iff
#print axioms MarkedNonfixedOrbitEndpointSignedTransport.marked_endpoint_identity_jets
#print axioms actual_marked_nonfixed_orbit_affine_comparison
#print axioms actual_marked_nonfixed_affine_comparison_from_closed_input
end Cannas.ActualCoisotropicAffine
