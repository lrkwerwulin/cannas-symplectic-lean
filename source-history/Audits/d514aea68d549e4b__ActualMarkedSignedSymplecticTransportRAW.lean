import CannasHarness.Chapter30MarkedActualAffineSignedTransport

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 670000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

private abbrev P := ℝ × ℝ
private abbrev Cov := P →L[ℝ] ℝ
private abbrev Two := P [⋀^Fin 2]→L[ℝ] ℝ
private abbrev Three := P [⋀^Fin 3]→L[ℝ] ℝ
local notation "I" => (Icc (0 : ℝ) 1)

private def seed : P →L[ℝ] Cov :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private def omegaTwo : Two := markedExteriorOne (fun p : P => seed p) 0

private theorem omega_slots (u v : P) : omegaTwo ![u,v] = u.1*v.2-v.1*u.2 := by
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
private def form1 (p : P) : Two := (1+p.2^2) • omegaTwo
private def comparison : OpenPartialHomeomorph P P := OpenPartialHomeomorph.refl P
private def affA (_ : ℝ) : P ≃L[ℝ] P := ContinuousLinearEquiv.refl ℝ P
private def unitR : Unit →* ℝ ≃L[ℝ] ℝ := 1
local notation "RR" => (splitLinearRepresentation unitR unitR)
private def δ₁ : P → Two := markedTwoDifference comparison form0 form1

private theorem comparison_id : (comparison : P → P) = id := rfl
private theorem phase_id (g : Unit) (p : P) : RR g p = p := by
  rw [splitLinearRepresentation_apply]
  rfl

private theorem idAffine : (comparison : P → P) = markedAffineJet affA := by
  funext p
  change p = (p.1,0)+(0,p.2)
  apply Prod.ext <;> simp

private theorem form0_nonDegenerate (p : P) : markedTwoLeftNondegenerate (form0 p) := by
  intro u hu
  have h₁ := hu ((0:ℝ),1)
  have h₂ := hu ((1:ℝ),0)
  rw [form0,omega_slots] at h₁ h₂
  apply Prod.ext
  · simpa using h₁
  · simpa using h₂

private theorem form1_smooth : ContDiff ℝ ∞ form1 := by
  have hp : ContDiff ℝ ∞ (fun p : P => (1+p.2^2:ℝ)) := by fun_prop
  exact hp.smul contDiff_const

private theorem exact_delta_slots (p : P) :
    δ₁ p ![((1:ℝ),0),((0:ℝ),1)] = p.2^2 := by
  let u : P := (1,0)
  let v : P := (0,1)
  have hF : HasFDerivAt comparison (ContinuousLinearMap.id ℝ P) p := hasFDerivAt_id p
  have hD : markedTwoPullback comparison form1 p ![u,v] = form1 p ![u,v] := by
    rw [markedTwoPullback_slots,hF.fderiv]
    rfl
  change (markedTwoPullback comparison form1 p-form0 p) ![u,v] = p.2^2
  rw [ContinuousAlternatingMap.sub_apply,hD,form1,form0,ContinuousAlternatingMap.smul_apply,omega_slots]
  change (1+p.2^2)*(1*1-0*0)-(1*1-0*0) = p.2^2
  ring

-- At this off-mark base, the literal pencil variation is nonzero
-- and has the positive δ sign.
example :
    HasDerivAt (fun t => markedAffinePencil form0 δ₁ (((0:ℝ),1),t) ![((1:ℝ),0),((0:ℝ),1)])
      1 0 := by
  let p : P := (0,1)
  let u : P := (1,0)
  let v : P := (0,1)
  have hD : δ₁ p ![u,v] = 1 := by
    change δ₁ p ![((1:ℝ),0),((0:ℝ),1)] = 1
    rw [exact_delta_slots]
    norm_num [p]
  have hEq : (fun t : ℝ => markedAffinePencil form0 δ₁ (p,t) ![u,v]) =
      fun t => form0 p ![u,v]+t*(δ₁ p ![u,v]) := by
    funext t
    exact markedAffinePencil_slots form0 δ₁ p t u v
  change HasDerivAt (fun t : ℝ => markedAffinePencil form0 δ₁ (p,t) ![u,v]) 1 0
  rw [hEq]
  have h := ((hasDerivAt_id (0:ℝ)).mul_const (δ₁ p ![u,v])).const_add (form0 p ![u,v])
  simpa only [id_eq,one_mul,hD] using h

-- Actual different two-forms on the real marked affine source;
-- choose a true off-mark start where δ≠0. There is no supplied
-- derivative, comparison of forms, flow, or exact primitive.
example :
    let F := markedRelativeMoserVector form0 δ₁ (markedRadialPrimitive δ₁)
    ∃ p : P, p.2 ≠ 0 ∧ δ₁ p ![((1:ℝ),0),((0:ℝ),1)] ≠ 0 ∧
      (∀ t ∈ I, markedTwoPullback (fun q => markedPicardLimit F q t)
        (fun q => markedAffinePencil form0 δ₁ (q,t)) p = form0 p) ∧
      markedTwoPullback ((comparison : P → P) ∘ fun q => markedPicardLimit F q 1) form1 p = form0 p := by
  have hρ : Continuous (fun q : Unit × ℝ => unitR q.1 q.2) := continuous_snd
  have hC : ContDiffOn ℝ ∞ comparison comparison.source := by
    rw [comparison_id]
    exact contDiff_id.contDiffOn
  have hi (g : Unit) : MapsTo (RR g) comparison.source comparison.source := by
    intro p hp
    rwa [phase_id]
  have heq (g : Unit) (p : P) (_ : p ∈ comparison.source) :
      comparison (RR g p) = RR g (comparison p) := by simp only [phase_id]
  have hi0 (g : Unit) (p : P) (_ : p ∈ comparison.source) (u v : P) :
      form0 (RR g p) ![RR g u,RR g v] = form0 p ![u,v] := by
    simp only [phase_id]
  have hi1 (g : Unit) (p : P) (_ : p ∈ comparison.target) (u v : P) :
      form1 (RR g p) ![RR g u,RR g v] = form1 p ![u,v] := by
    simp only [phase_id]
  have hMark (x : ℝ) (_ : (x,(0:ℝ)) ∈ comparison.source) :
      ContDiffAt ℝ ∞ (fun y => (affA y : P →L[ℝ] P)) x ∧
        (∀ t : ℝ, affA x (t,0) = (t,0)) ∧
        (form1 (x,0)).compContinuousLinearMap (affA x : P →L[ℝ] P) = form0 (x,0) := by
    have hConst : ContDiffAt ℝ ∞
        (fun _ : ℝ => (ContinuousLinearEquiv.refl ℝ P).toContinuousLinearMap) x :=
      contDiffAt_const
    refine ⟨hConst,fun _ => rfl,?_⟩
    have hB : form1 (x,0) = omegaTwo := by simp [form1]
    rw [hB,form0]
    ext w
    rfl
  have hx : (((0:ℝ), (0:ℝ)):P) ∈ comparison.source := mem_univ _
  obtain ⟨r,hOpen,hZero,hAll,_,hEnd⟩ :=
    exists_actual_marked_affine_signed_pencil_transport unitR unitR unitR hρ hρ
      affA comparison idAffine hC hi heq form0 form1 contDiffOn_const form1_smooth.contDiffOn
      (fun p _ => everyThreeZero (markedExteriorTwo form0 p))
      (fun p _ => everyThreeZero (markedExteriorTwo form1 p)) hi0 hi1 hMark
      (fun x _ => form0_nonDegenerate (x,0)) hx (fun _ => rfl)
  obtain ⟨ε,hε,hSmall⟩ := Metric.isOpen_iff.1 hOpen ((0:ℝ),(0:ℝ)) hZero
  let p : P := (0,ε/2)
  have hp : p ∈ Metric.ball ((0:ℝ),(0:ℝ)) ε := by
    rw [Metric.mem_ball]
    change dist ((0:ℝ),ε/2) ((0:ℝ),0) < ε
    rw [dist_prod_same_left,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  refine ⟨p,(half_pos hε).ne',?_,fun t ht => (hAll t ht).2 (hSmall hp),hEnd (hSmall hp)⟩
  rw [exact_delta_slots]
  exact pow_ne_zero _ (half_pos hε).ne'

#print axioms marked_pencil_slice_hasFDerivAt
#print axioms marked_actual_pencil_unit_clock_direction
#print axioms marked_actual_pencil_along_clock_derivative
#print axioms marked_actual_signed_contraction_spatial_derivative
#print axioms marked_actual_signed_pencil_variational_cancel
#print axioms marked_pencil_two_slots_hasDerivWithinAt
#print axioms marked_selected_pencil_slot_has_zero_clock_derivative
#print axioms marked_selected_pencil_slot_constant
#print axioms marked_selected_pencil_actual_pullback
#print axioms marked_two_pullback_comp_at
#print axioms exists_actual_marked_affine_signed_pencil_transport
end Cannas.ActualCoisotropicAffine
