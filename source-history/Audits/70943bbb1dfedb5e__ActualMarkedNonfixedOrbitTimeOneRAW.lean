import CannasHarness.Chapter30MarkedNonfixedOrbitTimeOne

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 560000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Manifold Topology

local notation "I" => (Icc (0 : ℝ) 1)

private def pushField (_ : ℝ × ℝ) : ℝ := 1/4
private def pullField := markedReverseClockField pushField
private def U : Set ℝ := Ioo 0 1
private def D : Set (ℝ × ℝ) := univ
private def Db := markedReverseClockDomain D

private theorem push_window (c : ℝ) : MarkedSpatialSmallWindow pushField D c 1 := by
  have hF : ContDiff ℝ ∞ pushField := by
    change ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (1/4:ℝ))
    exact contDiff_const
  refine ⟨isOpen_univ,hF.contDiffOn,⟨by norm_num,subset_univ _,hF.continuous.continuousOn,?_,?_⟩,?_⟩
  · intro q _ t _
    norm_num [pushField,Real.norm_eq_abs]
  · intro t _ q _ w _
    simp only [pushField,sub_self,norm_zero]
    positivity
  · intro q _
    change ‖(fderiv ℝ (fun _ : ℝ × ℝ => (1/4:ℝ)) q).comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ)‖ ≤ (1/8:ℝ)
    norm_num [fderiv_const,ContinuousLinearMap.zero_comp]

private theorem literal_curves (p : ℝ) :
    MarkedOrbitSelectedCurve pushField D p ∧ MarkedOrbitSelectedCurve pullField Db p :=
  ⟨(push_window p).orbit_selected_curve (Metric.mem_ball_self (by norm_num)),
   (push_window p).reflected_clock.orbit_selected_curve (Metric.mem_ball_self (by norm_num))⟩

private theorem push_exact (p : ℝ) : EqOn (markedPicardLimit pushField p) (fun t => p+t*(1/4)) I := by
  apply (literal_curves p).1.unique
  · intro t _
    have hh := ((hasDerivAt_id t).mul_const (1/4:ℝ)).const_add p
    simpa [pushField,id] using hh.hasDerivWithinAt (s := I)
  · norm_num

private theorem pull_exact (p : ℝ) :
    EqOn (markedPicardLimit pullField p) (fun t => p+t*(-(1/4))) I := by
  apply (literal_curves p).2.unique
  · intro t _
    have hh := ((hasDerivAt_id t).mul_const (-(1/4):ℝ)).const_add p
    simpa [pullField,markedReverseClockField,pushField,id] using hh.hasDerivWithinAt (s := I)
  · norm_num

private theorem f_exact : markedPicardTimeOne pushField = fun p => p+1/4 := by
  funext p
  have he := push_exact p (show (1:ℝ) ∈ I by norm_num)
  change markedPicardTimeOne pushField p = p+1*(1/4) at he
  simpa only [one_mul] using he

private theorem b_exact : markedPicardTimeOne pullField = fun p => p-1/4 := by
  funext p
  have he := pull_exact p (show (1:ℝ) ∈ I by norm_num)
  change markedPicardTimeOne pullField p = p+1*(-(1/4)) at he
  simpa only [one_mul,sub_eq_add_neg] using he

private theorem f_smooth : ContDiff ℝ ∞ (markedPicardTimeOne pushField) := by
  rw [f_exact]
  exact contDiff_id.add contDiff_const

private theorem b_smooth : ContDiff ℝ ∞ (markedPicardTimeOne pullField) := by
  rw [b_exact]
  exact contDiff_id.sub contDiff_const

private def transModel : OpenPartialHomeomorph ℝ ℝ :=
  markedAssembledSignedTimeOneHomeomorph (show pullField = markedReverseClockField pushField from rfl)
    (show IsOpen U from isOpen_Ioo) f_smooth.continuous.continuousOn b_smooth.continuous.continuousOn
    (fun p _ => literal_curves p)

private theorem source_literal : transModel.source = Ioo 0 (3/4) := by
  change U ∩ markedPicardTimeOne pushField ⁻¹' U = _
  rw [f_exact]
  ext p
  simp only [U,mem_inter_iff,mem_Ioo,mem_preimage]
  constructor
  · rintro ⟨⟨hp,_⟩,⟨_,hf⟩⟩
    exact ⟨hp,by linarith⟩
  · rintro ⟨hp,hf⟩
    exact ⟨⟨hp,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem target_literal : transModel.target = Ioo (1/4) 1 := by
  change U ∩ markedPicardTimeOne pullField ⁻¹' U = _
  rw [b_exact]
  ext p
  simp only [U,mem_inter_iff,mem_Ioo,mem_preimage]
  constructor
  · rintro ⟨⟨_,hp⟩,⟨hb,_⟩⟩
    exact ⟨by linarith,hp⟩
  · rintro ⟨hb,hp⟩
    exact ⟨⟨by linarith,hp⟩,⟨by linarith,by linarith⟩⟩

-- In this actual two-sign clock model, BOTH restrictions of the
-- starting open are strict; the safe domains are computed literally.
example :
    transModel.source = Ioo 0 (3/4) ∧ transModel.target = Ioo (1/4) 1 ∧
    (7/8:ℝ) ∈ U ∧ (7/8:ℝ) ∉ transModel.source ∧
    (1/8:ℝ) ∈ U ∧ (1/8:ℝ) ∉ transModel.target := by
  constructor
  · exact source_literal
  · rw [source_literal,target_literal]
    norm_num [U,mem_Ioo]

-- The real reverse of the selected forward clock is the selected
-- negative clock at its endpoint, at every closed time, not just a
-- formal equality of terminal values.
example :
    transModel (1/2) = 3/4 ∧ transModel.symm (3/4) = 1/2 ∧
    EqOn (markedPicardLimit pullField (3/4)) (markedReverseCurve (markedPicardLimit pushField (1/2))) I ∧
    EqOn (markedPicardLimit pushField (1/2)) (markedReverseCurve (markedPicardLimit pullField (3/4))) I := by
  have hf : markedPicardTimeOne pushField (1/2) = 3/4 := by rw [f_exact]; norm_num
  have hb : markedPicardTimeOne pullField (3/4) = 1/2 := by rw [b_exact]; norm_num
  refine ⟨hf,hb,?_,?_⟩
  · have H : MarkedOrbitSelectedCurve pullField Db (markedPicardTimeOne pushField (1/2)) :=
      hf.symm ▸ (literal_curves (3/4)).2
    have h := marked_orbit_assembled_forward_reversal (show pullField = markedReverseClockField pushField from rfl)
      (literal_curves (1/2)).1 H
    rwa [hf] at h
  · have H : MarkedOrbitSelectedCurve pushField D (markedPicardTimeOne pullField (3/4)) :=
      hb.symm ▸ (literal_curves (1/2)).1
    have h := marked_orbit_assembled_backwards_reversal (show pullField = markedReverseClockField pushField from rfl)
      (literal_curves (3/4)).2 H
    rwa [hb] at h

-- A literal invocation of the actual affine pencil result at a moved
-- marked orbit: both honest opens contain the two distinct orbit points,
-- and the native smooth inverse retains the original open equivalence.
example {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {E N : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
    (hρ : Continuous (fun q : G × E => ρ q.1 q.2))
    (hη : Continuous (fun q : G × N => η q.1 q.2))
    {O : Set (E × N)} {B δ : (E × N) → (E × N) [⋀^Fin 2]→L[ℝ] ℝ}
    {α : (E × N) → (E × N) →L[ℝ] ℝ}
    (hM : MarkedActualMoserPencilData ρ η O B δ α)
    {y : E} (hy : (y,(0:N)) ∈ O) (g : G) (hg : ρ g y ≠ y) :
    let H := actual_marked_signed_orbit_clock_assembly ρ η hρ hη hM
    let e := markedActualSignedOrbitTimeOne ρ η H
    let p : E × N := (y,0)
    let q := splitLinearRepresentation ρ η g p
    p ≠ q ∧ p ∈ e.source ∧ p ∈ e.target ∧ q ∈ e.source ∧ q ∈ e.target ∧
      e p = p ∧ e.symm q = q ∧
      ∃ φ : Diffeomorph 𝓘(ℝ,E × N) 𝓘(ℝ,E × N) (markedEndpointSourceOpens e) (markedEndpointTargetOpens e) ∞,
        φ.toEquiv = e.toHomeomorphSourceTarget.toEquiv := by
  let H := actual_marked_signed_orbit_clock_assembly ρ η hρ hη hM
  let e := markedActualSignedOrbitTimeOne ρ η H
  have Hd := actual_marked_nonfixed_orbit_native_time_one ρ η hρ hη hM
  let p : E × N := (y,0)
  let R := splitLinearRepresentation ρ η
  have hPS : p ∈ e.source := (Hd.marked y).1.2 hy
  have hPT : p ∈ e.target := (Hd.marked y).2.1.2 hy
  have hP := (Hd.marked y).2.2 hy
  have hne : p ≠ R g p := fun he => hg (congrArg Prod.fst he).symm
  have hQ : e.symm (R g p) = R g p :=
    ((Hd.phase g).2.2.2 p hPT).trans (congrArg (R g) hP.2)
  obtain ⟨φ,hφ,_,_⟩ := Hd.nativeOpenDiffeomorph
  exact ⟨hne,hPS,hPT,(Hd.phase g).1 hPS,(Hd.phase g).2.1 hPT,hP.1,hQ,φ,hφ⟩

#print axioms marked_orbit_assembled_forward_reversal
#print axioms marked_orbit_assembled_backwards_reversal
#print axioms marked_orbit_assembled_left_inverse
#print axioms marked_orbit_assembled_right_inverse
#print axioms markedAssembledSignedTimeOneHomeomorph
#print axioms marked_assembled_signed_time_one_literal_data
#print axioms markedActualSignedOrbitTimeOne
#print axioms marked_actual_signed_orbit_time_one_data
#print axioms actual_marked_nonfixed_orbit_native_time_one
end Cannas.ActualCoisotropicAffine
