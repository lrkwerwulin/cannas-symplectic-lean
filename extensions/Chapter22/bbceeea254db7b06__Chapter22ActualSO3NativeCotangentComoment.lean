import CannasHarness.Chapter22ActualSO3GramInfinitesimalAdjoint

/-! Original §22.1 printed comoment condition in the actual §22.4
angular example. The canonical contraction is inverted on the
native cotangent tangent space for the very same verified −dα.
The bracket uses native manifold derivatives; the angular identity
comes from differentiating actual equivariance, not old phase algebra. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
noncomputable section

open Matrix Set Function Bundle
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3NativeCotangentComoment
open Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3CotangentGlobal Chapter22ActualSO3CotangentJoint
  Chapter22ActualSO3NativeAngular Chapter22ActualSO3CoadjointAngular
  Chapter22ActualSO3GramAtlas Chapter22ActualSO3GramAdjoint Chapter22ActualSO3GramInfinitesimalAdjoint
open Chapter22ActualSO3GramIdentityChart (Skew)
attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold
local notation "G" => Chapter22ActualSO3GramIdentityChart.SO3
local notation "IG" => 𝓘(ℝ,Skew)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov))
local notation "W" => Position × Cov
local notation "DW" => W →L[ℝ] ℝ

/-- First-slot contraction of the same native canonical form. -/
private def contractionLinear : W →ₗ[ℝ] DW where
  toFun u := ((ContinuousLinearMap.apply ℝ ℝ u.1).comp
    (ContinuousLinearMap.snd ℝ Position Cov)) -
      u.2.comp (ContinuousLinearMap.fst ℝ Position Cov)
  map_add' u v := by
    apply ContinuousLinearMap.ext
    intro w
    change w.2 (u.1+v.1) - (u.2+v.2) w.1 =
      (w.2 u.1-u.2 w.1)+(w.2 v.1-v.2 w.1)
    simp only [map_add,_root_.add_apply]
    ring
  map_smul' t u := by
    apply ContinuousLinearMap.ext
    intro w
    change w.2 (t • u.1) - (t • u.2) w.1 = t * (w.2 u.1-u.2 w.1)
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring

private theorem contractionLinear_apply (u v : W) :
    contractionLinear u v = v.2 u.1 - u.2 v.1 := rfl

private theorem contractionLinear_zero (u : W) (h : contractionLinear u = 0) : u = 0 := by
  have h₁ := DFunLike.congr_fun h (0,rieszCovector u.1)
  rw [contractionLinear_apply] at h₁
  have hu : u.1 = 0 := by
    change rieszCovector u.1 u.1 - u.2 0 = 0 at h₁
    rw [map_zero,sub_zero] at h₁
    exact inner_self_eq_zero.mp h₁
  have hv : u.2 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    have hx := DFunLike.congr_fun h (x,(0 : Cov))
    rw [contractionLinear_apply] at hx
    change (0 : Cov) u.1 - u.2 x = 0 at hx
    rw [_root_.zero_apply,zero_sub,neg_eq_zero] at hx
    exact hx
  exact Prod.ext hu hv

private theorem contractionLinear_injective : Injective contractionLinear := by
  intro u v h
  apply sub_eq_zero.mp
  exact contractionLinear_zero _ (by rw [map_sub,h,sub_self])

private theorem cotangent_doubleDual_eval (K : Cov →L[ℝ] ℝ) (ξ : Cov) :
    ξ (rieszVector (K.comp (innerSL ℝ : Position →L[ℝ] Cov))) = K ξ := by
  let a := rieszVector (K.comp (innerSL ℝ : Position →L[ℝ] Cov))
  let b := rieszVector ξ
  have hξ : rieszCovector b = ξ := rieszCovector_vector ξ
  have ha : rieszCovector a = K.comp (innerSL ℝ : Position →L[ℝ] Cov) :=
    rieszCovector_vector _
  change ξ a = K ξ
  calc
    ξ a = rieszCovector b a := (DFunLike.congr_fun hξ a).symm
    _ = rieszCovector a b := real_inner_comm a b
    _ = K (rieszCovector b) := DFunLike.congr_fun ha b
    _ = K ξ := congrArg K hξ

private theorem contractionLinear_surjective : Surjective contractionLinear := by
  intro L
  let L₁ := L.comp (ContinuousLinearMap.inl ℝ Position Cov)
  let L₂ := L.comp (ContinuousLinearMap.inr ℝ Position Cov)
  refine ⟨(rieszVector (L₂.comp (innerSL ℝ : Position →L[ℝ] Cov)),-L₁),?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [contractionLinear_apply]
  change v.2 (rieszVector (L₂.comp (innerSL ℝ : Position →L[ℝ] Cov))) - (-L₁) v.1 = L v
  rw [cotangent_doubleDual_eval,_root_.neg_apply,sub_neg_eq_add]
  change L (0,v.2) + L (v.1,0) = L v
  rw [← map_add]
  congr 1
  exact Prod.ext (zero_add _) (add_zero _)

/-- Continuous inverse for the literal model of every native
cotangent tangent, proved without assuming nondegeneracy. -/
def actualNativeCanonicalContraction : W ≃L[ℝ] DW := by
  let L : W ≃ₗ[ℝ] DW := LinearEquiv.ofBijective contractionLinear
    ⟨contractionLinear_injective,contractionLinear_surjective⟩
  exact LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := W) (F := DW) L

theorem actualNativeCanonicalContraction_eval (q : NativeCotangent) (u v : W) :
    actualNativeCanonicalContraction u v = nativeCanonicalTwo q ![u,v] := by
  rw [nativeCanonicalTwo_eval]
  rfl

theorem actualNativeCanonicalContraction_inverse_eval (q : NativeCotangent) (L : DW) (v : W) :
    nativeCanonicalTwo q ![actualNativeCanonicalContraction.symm L,v] = L v := by
  rw [← actualNativeCanonicalContraction_eval,actualNativeCanonicalContraction.apply_symm_apply]

/-- Hamiltonian inversion uses the native tangent differential. The
formula for the bracket is stated here, not all Poisson axioms. -/
def actualNativeCotangentHamiltonian (H : NativeCotangent → ℝ) (q : NativeCotangent) : W :=
  actualNativeCanonicalContraction.symm (mfderiv IT IR H q)

def actualNativeCotangentPoisson (H K : NativeCotangent → ℝ) (q : NativeCotangent) : ℝ :=
  nativeCanonicalTwo q ![actualNativeCotangentHamiltonian H q,actualNativeCotangentHamiltonian K q]

def actualNativeSO3Comoment (A : Skew) (q : NativeCotangent) : ℝ :=
  actualSO3AngularDual q A

private theorem comoment_coordinates (A : Skew) (q : NativeCotangent) :
    actualNativeSO3Comoment A q = q.snd (ambientMatrixOperator A.val q.proj) := by
  unfold actualNativeSO3Comoment actualSO3AngularDual
  change nativeTautological q (mfderiv IG IT (actualSO3Orbit q) 1 A) = _
  rw [(actualSO3Orbit_hasMFDerivAt_one q).mfderiv]
  let v : W := gramCotangentVelocity q A
  change nativeTautological q v = _
  rw [nativeTautological,cotProj_mfderiv]
  rfl

theorem actualNativeSO3Comoment_contMDiff (A : Skew) :
    ContMDiff IT IR ∞ (actualNativeSO3Comoment A) := by
  let M : Position →L[ℝ] Position := ambientMatrixOperator A.val
  have hM : ContDiff ℝ ∞ (fun p : W => M p.1) := M.contDiff.comp contDiff_fst
  have hF : ContDiff ℝ ∞ (fun p : W => p.2 (M p.1)) := contDiff_snd.clm_apply hM
  have he : actualNativeSO3Comoment A = (fun p : W => p.2 (M p.1)) ∘ cotCoords :=
    funext (comoment_coordinates A)
  rw [he]
  exact hF.contMDiff.comp cotCoords_smooth

theorem actualNativeSO3Comoment_hamiltonian (A : Skew) (q : NativeCotangent) :
    actualNativeCotangentHamiltonian (actualNativeSO3Comoment A) q =
      mfderiv IG IT (actualSO3Orbit q) 1 A := by
  apply actualNativeCanonicalContraction.injective
  rw [actualNativeCotangentHamiltonian,actualNativeCanonicalContraction.apply_symm_apply]
  apply ContinuousLinearMap.ext
  intro v
  exact (actualSO3AngularDual_Hamilton A q v).symm.trans
    (actualNativeCanonicalContraction_eval q _ v).symm

private theorem comoment_group_orbit_derivative (A B : Skew) (q : NativeCotangent) :
    (mfderiv IT IR (actualNativeSO3Comoment A) q
      (mfderiv IG IT (actualSO3Orbit q) 1 B) : ℝ) =
      actualNativeSO3Comoment (actualGramCommutator A B) q := by
  let F := actualNativeSO3Comoment A
  let O := actualSO3Orbit q
  let μ := actualSO3AngularDual q
  let E : NativeSkewDual →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ A
  let P : G → NativeSkewDual := fun g => actualSO3Coadjoint g μ
  have hO₁ : O 1 = q := nativeCotangentRotation_one q
  have hO : MDifferentiableAt IG IT O (1 : G) :=
    (actualSO3Orbit_hasMFDerivAt_one q).mdifferentiableAt
  have hF : MDifferentiableAt IT IR F (O 1) :=
    (actualNativeSO3Comoment_contMDiff A).mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp_apply (f := O) (g := F) (1 : G) hF hO B
  let U : W := mfderiv IG IT O 1 B
  have h₁' : mfderiv IG IR (F ∘ O) (1 : G) B = mfderiv IT IR F q U :=
    h₁.trans (congrArg (fun s : NativeCotangent => (mfderiv IT IR F s U : ℝ)) hO₁)
  have he : F ∘ O = E ∘ P := by
    funext g
    exact DFunLike.congr_fun (actualSO3AngularDual_equivariant g q) A
  have hEL : HasMFDerivAt 𝓘(ℝ,NativeSkewDual) IR E (P 1) E :=
    ContinuousLinearMap.hasMFDerivAt (𝕜 := ℝ) (E := NativeSkewDual) (E' := ℝ) (x := P 1) E
  have hE : MDifferentiableAt 𝓘(ℝ,NativeSkewDual) IR E (P 1) := hEL.mdifferentiableAt
  have hP : MDifferentiableAt IG 𝓘(ℝ,NativeSkewDual) P (1 : G) :=
    (actualSO3CoadjointParameter_hasMFDerivAt μ).mdifferentiableAt
  have h₂ := mfderiv_comp_apply (f := P) (g := E) (1 : G) hE hP B
  rw [hEL.mfderiv] at h₂
  have h₂' : mfderiv IG IR (E ∘ P) (1 : G) B = -μ (actualGramCommutator B A) :=
    h₂.trans (actualSO3CoadjointParameter_mfderiv_signed μ B A)
  have ha : actualGramCommutator B A = -actualGramCommutator A B := by
    apply Subtype.ext
    change B.val*A.val-A.val*B.val = -(A.val*B.val-B.val*A.val)
    exact (neg_sub _ _).symm
  change mfderiv IT IR F q U = μ (actualGramCommutator A B)
  rw [← h₁',he,h₂',ha,map_neg,neg_neg]

/-- Literal positive comoment identity on the same native
cotangent form, using the actual newly differentiated Ad*. -/
theorem actualNativeSO3Comoment_poisson (A B : Skew) (q : NativeCotangent) :
    actualNativeCotangentPoisson (actualNativeSO3Comoment A)
      (actualNativeSO3Comoment B) q = actualNativeSO3Comoment (actualGramCommutator A B) q := by
  unfold actualNativeCotangentPoisson
  rw [actualNativeSO3Comoment_hamiltonian A q,actualNativeSO3Comoment_hamiltonian B q]
  exact (actualSO3AngularDual_Hamilton A q _).trans (comoment_group_orbit_derivative A B q)

#print axioms actualNativeCanonicalContraction_eval
#print axioms actualNativeCanonicalContraction_inverse_eval
#print axioms actualNativeSO3Comoment_contMDiff
#print axioms actualNativeSO3Comoment_hamiltonian
#print axioms actualNativeSO3Comoment_poisson
end CannasHarness.Chapter22ActualSO3NativeCotangentComoment
