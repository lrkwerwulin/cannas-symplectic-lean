import CannasHarness.Chapter22ActualSO3CotangentExterior

/-!
Cannas da Silva §22.4 p145 (printed p137) b006–b008.
These are the printed translations and linear momentum on the same
native cotangent manifold, preferred charts and exact −dα as the
accepted rotation example. The Euclidean Phase type appears only in
the coordinate comparison by the accepted actual Riesz map.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Chapter22ActualNativeCotangentTranslation
open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
local notation "IB" => 𝓘(ℝ,Position)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IW" => 𝓘(ℝ,W)
local notation "IT" => ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))

def nativeCotTranslate (a : Position) (q : NativeCotangent) : NativeCotangent :=
  cotPack (q.proj+a,q.snd)

theorem nativeCotTranslate_coordinates (a : Position) (q : NativeCotangent) :
    cotCoords (nativeCotTranslate a q) = cotCoords q + (a,0) := by
  exact Prod.ext rfl (by simp [nativeCotTranslate,cotCoords,cotPack])

theorem nativeCotTranslate_Riesz (a : Position) (p : Phase) :
    nativeCotTranslate a (phaseRieszPack p) = phaseRieszPack (p.1+a,p.2) := rfl

theorem nativeCotTranslate_zero (q : NativeCotangent) : nativeCotTranslate 0 q = q := by
  change cotPack (q.proj+0,q.snd) = _
  rw [add_zero]
  exact cotPack_coords q

theorem nativeCotTranslate_add (a b : Position) (q : NativeCotangent) :
    nativeCotTranslate (a+b) q = nativeCotTranslate a (nativeCotTranslate b q) := by
  change cotPack (q.proj+(a+b),q.snd) = cotPack ((q.proj+b)+a,q.snd)
  rw [← add_assoc,add_right_comm q.proj a b]

theorem nativeCotTranslate_joint_smooth :
    ContMDiff ((IB).prod IT) IT ∞
      (fun p : Position × NativeCotangent => nativeCotTranslate p.1 p.2) := by
  have h : ContMDiff ((IB).prod IT) IW ∞
      (fun p : Position × NativeCotangent => cotCoords p.2 + (p.1, (0 : Cov))) :=
    (cotCoords_smooth.comp contMDiff_snd).add (contMDiff_fst.prodMk_space contMDiff_const)
  have he : (fun p : Position × NativeCotangent => nativeCotTranslate p.1 p.2) =
      cotPack ∘ (fun p : Position × NativeCotangent => cotCoords p.2 + (p.1,(0 : Cov))) := by
    funext p
    change nativeCotTranslate p.1 p.2 = cotPack (cotCoords p.2 + (p.1,0))
    rw [← nativeCotTranslate_coordinates]
    exact (cotPack_coords _).symm
  rw [he]
  exact cotPack_smooth.comp h

theorem nativeCotTranslate_smooth (a : Position) :
    ContMDiff IT IT ∞ (nativeCotTranslate a) :=
  nativeCotTranslate_joint_smooth.comp (contMDiff_const.prodMk contMDiff_id)

def nativeCotTranslateDiffeomorph (a : Position) : NativeCotangent ≃ₘ⟮IT,IT⟯ NativeCotangent where
  toFun := nativeCotTranslate a
  invFun := nativeCotTranslate (-a)
  left_inv q := by rw [← nativeCotTranslate_add,neg_add_cancel,nativeCotTranslate_zero]
  right_inv q := by rw [← nativeCotTranslate_add,add_neg_cancel,nativeCotTranslate_zero]
  contMDiff_toFun := nativeCotTranslate_smooth a
  contMDiff_invFun := nativeCotTranslate_smooth (-a)

theorem nativeCotTranslate_is_literal_cotangent_lift (a : Position) (q : NativeCotangent) :
    nativeCotTranslate a q = cotPack (q.proj+a,q.snd.comp
      (mfderiv IB IB (fun x : Position => x + (-a)) (q.proj+a))) := by
  have h : HasMFDerivAt IB IB (fun x : Position => x + (-a)) (q.proj+a)
      (ContinuousLinearMap.id ℝ Position) :=
    ((hasFDerivAt_id _).add_const (-a)).hasMFDerivAt
  rw [h.mfderiv,ContinuousLinearMap.comp_id]
  rfl

private theorem nativeChartForward (q : NativeCotangent) :
    ((extChartAt IT q) : NativeCotangent → W) = cotCoords :=
  funext (cotangent_extChart_coordinates q)

/-- The actual native differential. The chart calculation is the
true coordinate expression on the existing bundled carrier. -/
theorem nativeCotTranslate_hasMFDerivAt (a : Position) (q : NativeCotangent) :
    HasMFDerivAt IT IT (nativeCotTranslate a) q (ContinuousLinearMap.id ℝ W) := by
  refine ⟨(nativeCotTranslate_smooth a).continuous.continuousAt,?_⟩
  rw [ModelWithCorners.range_eq_univ IT,hasFDerivWithinAt_univ,writtenInExtChartAt,
    preferredNativeCotangentChart_inverse,nativeChartForward]
  have he : cotCoords ∘ nativeCotTranslate a ∘ cotPack = fun z : W => z+(a,0) := by
    funext z
    exact (nativeCotTranslate_coordinates a (cotPack z)).trans
      (congrArg (fun y : W => y+(a,0)) (cotCoords_pack z))
  rw [he,cotangent_extChart_coordinates]
  exact (hasFDerivAt_id _).add_const (a,0)

theorem nativeCotTranslate_preserves_alpha (a : Position) (q : NativeCotangent) :
    (nativeTautological (nativeCotTranslate a q)).comp
      (mfderiv IT IT (nativeCotTranslate a) q) = nativeTautological q := by
  rw [(nativeCotTranslate_hasMFDerivAt a q).mfderiv,nativeTautological,nativeTautological,
    cotProj_mfderiv,cotProj_mfderiv]
  change ((q.snd.comp (ContinuousLinearMap.fst ℝ Position Cov)).comp
    (ContinuousLinearMap.id ℝ W)) = _
  exact ContinuousLinearMap.comp_id _

theorem nativeCotTranslate_preserves_canonical_two (a : Position) (q : NativeCotangent) (u v : W) :
    nativeCanonicalTwo (nativeCotTranslate a q)
      ![mfderiv IT IT (nativeCotTranslate a) q u,mfderiv IT IT (nativeCotTranslate a) q v] =
        nativeCanonicalTwo q ![u,v] := by
  rw [(nativeCotTranslate_hasMFDerivAt a q).mfderiv]
  change nativeCanonicalTwo (nativeCotTranslate a q) ![u,v] = nativeCanonicalTwo q ![u,v]
  rw [nativeCanonicalTwo_eval,nativeCanonicalTwo_eval]

/-- The literal one-parameter subgroup t ↦ t a differentiates in
the source clock and original cotangent atlas, at every real time. -/
theorem nativeCotTranslate_clock_hasMFDerivAt
    (a : Position) (q : NativeCotangent) (t : ℝ) :
    HasMFDerivAt IR IT (fun s : ℝ => nativeCotTranslate (s • a) q) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight ((a,0) : W)) := by
  let J : ℝ →L[ℝ] W := (ContinuousLinearMap.id ℝ ℝ).smulRight ((a,0) : W)
  have hp : Continuous (fun s : ℝ => (s • a,q)) :=
    (continuous_id.smul continuous_const).prodMk continuous_const
  refine ⟨(nativeCotTranslate_joint_smooth.continuous.comp hp).continuousAt,?_⟩
  rw [ModelWithCorners.range_eq_univ IR,hasFDerivWithinAt_univ,writtenInExtChartAt,
    nativeChartForward,extChartAt_model_space_eq_id,PartialEquiv.refl_symm,
    PartialEquiv.refl_coe,Function.comp_id]
  change HasFDerivAt (fun s : ℝ => cotCoords (nativeCotTranslate (s • a) q)) J t
  have h : (fun s : ℝ => cotCoords (nativeCotTranslate (s • a) q)) =
      fun s : ℝ => cotCoords q + J s := by
    funext s
    rw [nativeCotTranslate_coordinates]
    change cotCoords q + (s • a,(0 : Cov)) = cotCoords q + (s • a,s • (0 : Cov))
    rw [smul_zero]
  rw [h]
  exact J.hasFDerivAt.const_add (cotCoords q)

theorem nativeCotTranslate_actual_generator (a : Position) (q : NativeCotangent) :
    (mfderiv IR IT (fun t : ℝ => nativeCotTranslate (t • a) q) 0 (1 : ℝ) : W) = (a,0) := by
  rw [(nativeCotTranslate_clock_hasMFDerivAt a q 0).mfderiv]
  change (1 : ℝ) • ((a, (0 : Cov)) : W) = _
  rw [one_smul]

/-- The momentum is the literal covector in each native fiber. -/
def nativeLinearMomentum (q : NativeCotangent) : Cov := q.snd

def nativeLinearHamiltonian (a : Position) (q : NativeCotangent) : ℝ :=
  nativeLinearMomentum q a

theorem nativeLinearMomentum_smooth :
    ContMDiff IT 𝓘(ℝ,Cov) ∞ nativeLinearMomentum := by
  change ContMDiff IT 𝓘(ℝ,Cov) ∞ ((Prod.snd : W → Cov) ∘ cotCoords)
  exact contDiff_snd.contMDiff.comp cotCoords_smooth

theorem nativeLinearHamiltonian_is_alpha (a : Position) (q : NativeCotangent) :
    nativeLinearHamiltonian a q = nativeTautological q ((a,0) : W) := by
  rw [nativeTautological,cotProj_mfderiv]
  rfl

theorem nativeLinearMomentum_Riesz (p : Phase) :
    nativeLinearMomentum (phaseRieszPack p) = rieszCovector p.2 := rfl

theorem nativeLinearMomentum_invariant (a : Position) (q : NativeCotangent) :
    nativeLinearMomentum (nativeCotTranslate a q) = nativeLinearMomentum q := rfl

theorem nativeLinearHamiltonian_hasMFDerivAt (a : Position) (q : NativeCotangent) :
    HasMFDerivAt IT IR (nativeLinearHamiltonian a) q
      ((ContinuousLinearMap.apply ℝ ℝ a).comp (ContinuousLinearMap.snd ℝ Position Cov)) := by
  let L : W →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ a).comp (ContinuousLinearMap.snd ℝ Position Cov)
  have h : nativeLinearHamiltonian a = (L : W → ℝ) ∘ cotCoords := rfl
  refine ⟨?_,?_⟩
  · rw [h]
    exact (L.continuous.comp cotCoords_smooth.continuous).continuousAt
  · rw [ModelWithCorners.range_eq_univ IT,hasFDerivWithinAt_univ,writtenInExtChartAt,
      preferredNativeCotangentChart_inverse,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
      Function.id_comp]
    change HasFDerivAt (nativeLinearHamiltonian a ∘ cotPack) L _
    have hL : nativeLinearHamiltonian a ∘ cotPack = (L : W → ℝ) := rfl
    rw [hL]
    exact L.hasFDerivAt

theorem nativeLinearHamiltonian_contraction (a : Position) (q : NativeCotangent) (u : W) :
    nativeCanonicalTwo q ![(a,0),u] = mfderiv IT IR (nativeLinearHamiltonian a) q u := by
  rw [nativeCanonicalTwo_eval,(nativeLinearHamiltonian_hasMFDerivAt a q).mfderiv]
  change u.2 a - (0 : Cov) u.1 = u.2 a
  simp

#print axioms nativeCotTranslate_Riesz
#print axioms nativeCotTranslate_add
#print axioms nativeCotTranslate_joint_smooth
#print axioms nativeCotTranslateDiffeomorph
#print axioms nativeCotTranslate_is_literal_cotangent_lift
#print axioms nativeCotTranslate_hasMFDerivAt
#print axioms nativeCotTranslate_preserves_alpha
#print axioms nativeCotTranslate_preserves_canonical_two
#print axioms nativeCotTranslate_actual_generator
#print axioms nativeLinearMomentum_smooth
#print axioms nativeLinearHamiltonian_is_alpha
#print axioms nativeLinearMomentum_invariant
#print axioms nativeLinearHamiltonian_hasMFDerivAt
#print axioms nativeLinearHamiltonian_contraction
end CannasHarness.Chapter22ActualNativeCotangentTranslation
