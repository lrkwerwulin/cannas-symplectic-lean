import CannasHarness.Chapter30MarkedConstructedLocalC1Comparison

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 630000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Manifold Topology

private abbrev P := ℝ × ℝ
private abbrev Cov := P →L[ℝ] ℝ
private abbrev Two := P [⋀^Fin 2]→L[ℝ] ℝ
private abbrev Three := P [⋀^Fin 3]→L[ℝ] ℝ

private def seed : P →L[ℝ] Cov :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def omegaTwo : Two := markedExteriorOne (fun p : P => seed p) 0

private theorem volume_slots (u v : P) : omegaTwo ![u,v] = u.1*v.2-v.1*u.2 := by
  rw [omegaTwo,markedExteriorOne_on_slots seed.hasFDerivAt,markedOneDerivativePair_apply]
  rfl

private theorem everyThreeZero (B : Three) : B = 0 := by
  ext w
  have hw : ¬ LinearIndependent ℝ w := by
    intro h
    have hh := h.fintype_card_le_finrank
    norm_num [Module.finrank_prod,Module.finrank_self] at hh
  exact B.toAlternatingMap.map_linearDependent w hw

private def form0 (_ : P) : Two := omegaTwo
private def form1 (p : P) : Two := (-(1+p.2^2):ℝ) • omegaTwo
private def normalFlip : P ≃L[ℝ] P :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
private def affA (_ : ℝ) : P ≃L[ℝ] P := normalFlip

private theorem affine_flip (y : ℝ) (p : P) : affA y p = (p.1,-p.2) := rfl

private def unitR : Unit →* ℝ ≃L[ℝ] ℝ := 1
local notation "RR" => (splitLinearRepresentation unitR unitR)

private theorem phase_id (g : Unit) (p : P) : RR g p = p := by
  rw [splitLinearRepresentation_apply]
  rfl

private theorem form0_nonDegenerate (p : P) : markedTwoLeftNondegenerate (form0 p) := by
  intro u hu
  have h₁ := hu ((0:ℝ),1)
  have h₂ := hu ((1:ℝ),0)
  rw [form0,volume_slots] at h₁ h₂
  apply Prod.ext
  · simpa using h₁
  · simpa using h₂

private theorem form1_smooth : ContDiff ℝ ∞ form1 := by
  have hp : ContDiff ℝ ∞ (fun p : P => (-(1+p.2^2):ℝ)) := by fun_prop
  exact hp.smul contDiff_const

private theorem reflected_pairing (y : ℝ) :
    (form1 (y,(0:ℝ))).compContinuousLinearMap (affA y : P →L[ℝ] P) = form0 (y,0) := by
  ext w
  let u := w 0
  let v := w 1
  have hw : (![u,v] : Fin 2 → P) = w := by
    funext i
    fin_cases i <;> rfl
  rw [← hw]
  have hMap : (affA y : P → P) ∘ ![u,v] = ![affA y u,affA y v] := by
    funext i
    fin_cases i <;> rfl
  change form1 (y,0) ((affA y : P → P) ∘ ![u,v]) = form0 (y,0) ![u,v]
  rw [hMap,form1,form0,ContinuousAlternatingMap.smul_apply,volume_slots,volume_slots,
    affine_flip,affine_flip]
  change -(1+(0:ℝ)^2)*(u.1*(-v.2)-v.1*(-u.2)) = u.1*v.2-v.1*u.2
  ring

private theorem actual_reflected_comparison :
    ∃ (e : OpenPartialHomeomorph P P) (Φ : OpenPartialHomeomorph P P)
      (d : OpenPartialHomeomorph P P),
      MarkedC1AffineSymplecticComparison RR RR affA form0 form1 e Φ 0 d := by
  have hρ : Continuous (fun p : Unit × ℝ => unitR p.1 p.2) := continuous_snd
  have hA : ContDiff ℝ ∞ (fun _ : ℝ => normalFlip.toContinuousLinearMap) := contDiff_const
  have ht (y : ℝ) (_ : y ∈ (univ : Set ℝ)) (u : ℝ) : affA y (u,0) = (u,0) := by
    rw [affine_flip,neg_zero]
  have hCov (g : Unit) (y : ℝ) (_ : y ∈ (univ : Set ℝ))
      (_ : unitR g y ∈ (univ : Set ℝ)) (w : P) :
      affA (unitR g y) (RR g w) = RR g (affA y w) := by
    simp only [phase_id,affA]
  have hInv (B : P → Two) (g : Unit) (p : P) (_ : p ∈ (univ : Set P)) (u v : P) :
      B (RR g p) ![RR g u,RR g v] = B p ![u,v] := by
    simp only [phase_id]
  obtain ⟨e,_,_,Φ,d,_,_,_,_,H⟩ :=
    exists_constructed_marked_local_C1_symplectic_comparison unitR unitR unitR
      affA (U := univ) isOpen_univ hA.contDiffOn ht hρ hρ hCov
      (x := 0) (mem_univ _) (fun _ => rfl)
      (O₀ := univ) (O₁ := univ) isOpen_univ isOpen_univ (mem_univ _) (mem_univ _)
      form0 form1 contDiffOn_const form1_smooth.contDiffOn
      (fun p _ => everyThreeZero (markedExteriorTwo form0 p))
      (fun p _ => everyThreeZero (markedExteriorTwo form1 p))
      (hInv form0) (hInv form1) (fun y _ _ _ => reflected_pairing y)
      (fun y _ => form0_nonDegenerate (y,0))
  exact ⟨e,Φ,d,H⟩

-- A native open C¹ comparison whose actual derivative reverses
-- the normal at the mark, and which preserves the genuine forms.
example :
    ∃ d : OpenPartialHomeomorph P P,
      ∃ ψ : Diffeomorph 𝓘(ℝ,P) 𝓘(ℝ,P) (markedComparisonSourceOpens d) (markedComparisonTargetOpens d) 1,
      (0:P) ∈ d.source ∧ (0:P) ∈ d.target ∧
      (∀ p : markedComparisonSourceOpens d, ((ψ p : markedComparisonTargetOpens d) : P) = d p) ∧
      fderiv ℝ d (0:P) (0,1) = (0,-1) ∧
      EqOn (markedTwoPullback d form1) form0 d.source := by
  obtain ⟨_,_,d,H⟩ := actual_reflected_comparison
  obtain ⟨ψ,hψ,_⟩ := H.nativeOpenDiffeomorph
  have hD := (H.markedForward 0 H.centerSource).2.fderiv
  refine ⟨d,ψ,H.centerSource,H.centerTarget,hψ,?_,H.actualPullback⟩
  change fderiv ℝ d ((0:ℝ),0) ((0:ℝ),1) = _
  rw [hD]
  exact affine_flip 0 ((0:ℝ),1)

-- Two nonconstant restrictions: reports a genuine off-mark point
-- and preservation of the distinct nearby marked target by the inverse.
example :
    ∃ d : OpenPartialHomeomorph P P,
      (∃ p ∈ d.source, p.2 ≠ 0 ∧ (d p).2 ≠ 0 ∧ markedTwoPullback d form1 p = form0 p) ∧
      ∃ y : ℝ, y ≠ 0 ∧ (y,(0:ℝ)) ∈ d.target ∧ d.symm (y,0) = (y,0) := by
  obtain ⟨_,_,d,H⟩ := actual_reflected_comparison
  obtain ⟨ε,hε,hB⟩ := Metric.isOpen_iff.1 d.open_source (0:P) H.centerSource
  obtain ⟨a,ha,hA⟩ := Metric.isOpen_iff.1 d.open_target (0:P) H.centerTarget
  let p : P := (0,ε/2)
  let y : ℝ := a/2
  have hp : p ∈ d.source := hB (by
    rw [Metric.mem_ball]
    change dist ((0:ℝ),ε/2) ((0:ℝ),0) < ε
    rw [dist_prod_same_left,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hy : (y,(0:ℝ)) ∈ d.target := hA (by
    rw [Metric.mem_ball]
    change dist (a/2,(0:ℝ)) ((0:ℝ),0) < a
    rw [dist_prod_same_right,Real.dist_eq,sub_zero,abs_of_pos (half_pos ha)]
    exact half_lt_self ha)
  have hp₀ : p.2 ≠ 0 := (half_pos hε).ne'
  exact ⟨d,⟨p,hp,hp₀,fun h => hp₀ ((H.markIff p hp).1 h),H.actualPullback hp⟩,
    y,(half_pos ha).ne',hy,H.markedReverse y hy⟩

#print axioms marked_affine_endpoint_domains
#print axioms marked_affine_endpoint_C1
#print axioms markedComparisonNativeC1
#print axioms marked_affine_endpoint_phase
#print axioms marked_affine_jet_normal_zero_iff
#print axioms MarkedSpatialSmallWindow.initial_in_literal_radial_core
#print axioms actual_marked_signed_same_window_C1_comparison
#print axioms exists_constructed_marked_local_C1_symplectic_comparison
end Cannas.ActualCoisotropicAffine
