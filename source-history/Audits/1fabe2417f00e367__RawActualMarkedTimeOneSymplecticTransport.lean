import CannasHarness.Chapter28ActualMarkedRelativeSymplecticEquivalence
import Mathlib.Geometry.Manifold.Algebra.Structures
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1150000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff
namespace RawActualMarkedTimeOneSymplecticTransport
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Smooth.Ch30ActualCircleCoupling
open CannasHarness.Chapter28ActualMaskedSignedMoserPullback
open CannasHarness.Chapter28ActualNativeSymplecticPartialDiffeomorph

abbrev Plane := ℝ×ℝ
local notation "IE" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => ((IE).prod (IR))

def ωTensor : Plane[⋀^Fin 2]→L[ℝ]ℝ where
  toFun v := (v 0).1*(v 1).2-(v 0).2*(v 1).1
  map_update_add' v i x y := by
    fin_cases i <;> simp <;> ring
  map_update_smul' v i a x := by
    fin_cases i <;> simp [smul_eq_mul] <;> ring
  map_eq_zero_of_eq' v i j h hne := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · change v 0=v 1 at h
      rw [h]; ring
    · change v 1=v 0 at h
      rw [h]; ring
    · exact (hne rfl).elim
  cont := ((continuous_fst.comp (continuous_apply 0)).mul (continuous_snd.comp (continuous_apply 1))).sub
    ((continuous_snd.comp (continuous_apply 0)).mul (continuous_fst.comp (continuous_apply 1)))

def ωForm : Form Plane Plane 2 := fun _↦ωTensor
def αForm : Form Plane Plane 1 := fun _↦
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=Plane) (F:=ℝ) (0:Fin 1))
    (-ContinuousLinearMap.snd ℝ ℝ ℝ)

def Ω : SymplecticForm Plane Plane where
  form := ωForm
  isSymplectic := ⟨by
    intro p
    rw [inChart_model]
    exact contDiffOn_const,
    by
      intro p y _hy
      rw [inChart_model]
      unfold ωForm extDerivWithin
      rw [fderivWithin_const_apply,←ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
      exact map_zero _,
    by
      intro p x hx
      change Plane at x
      have h1 := hx (0,1)
      have h2 := hx (1,0)
      change x.1*1-x.2*0=0 at h1
      change x.1*0-x.2*1=0 at h2
      apply Prod.ext
      · simpa using h1
      · simpa using h2⟩

theorem α_smooth : αForm.IsSmooth := by
  intro p
  rw [inChart_model]
  exact contDiffOn_const

theorem α_exact : Form.exteriorDerivative αForm=Ω.form-Ω.form := by
  rw [sub_self]
  funext p
  let c := chartAt Plane p
  let L : Plane→L[ℝ]Plane := mfderiv IE IE c p
  change (extDerivWithin (Form.inChart αForm p) c.target (c p)).compContinuousLinearMap L=0
  rw [inChart_model]
  have hZ : extDerivWithin αForm c.target (c p)=0 := by
    unfold αForm extDerivWithin
    rw [fderivWithin_const_apply,← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
    exact map_zero _
  rw [hZ]
  rfl

theorem equalFormPencil (s : ℝ) : actualNativeCouplingAffine Ω.form Ω.form s=Ω.form := by
  unfold actualNativeCouplingAffine
  rw [←add_smul,sub_add_cancel,one_smul]

theorem actual_field_is_nonzero_translation (s : ℝ) (p : Plane) :
    (show Plane from actualNativeSignedPencilField Ω.form Ω.form αForm s p)=(1,0) := by
  symm
  have h : actualNativeLeftNondegenerate
      (show Plane[⋀^Fin 2]→L[ℝ]ℝ from actualNativeCouplingAffine Ω.form Ω.form s p) := by
    rw [equalFormPencil]
    exact Ω.isSymplectic.2.2 p
  apply actual_native_signed_pencil_solution_unique Ω.form Ω.form αForm s p h (1,0)
  intro v
  rw [equalFormPencil]
  change (1:ℝ)*v.2-0*v.1= -(-v.2)
  ring

def translationFlow (q : Plane×ℝ) : Plane := (q.1.1+q.2,q.1.2)
theorem translationFlow_smooth : ContMDiff IP IE ∞ translationFlow := by
  have ha : ContMDiff IP IR ∞ (fun q : Plane×ℝ↦q.1.1) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.comp contMDiff_fst
  have hb : ContMDiff IP IR ∞ (fun q : Plane×ℝ↦q.1.2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff.comp contMDiff_fst
  exact (ha.add contMDiff_snd).prodMk_space hb

theorem translationFlow_deriv (p : Plane) (t : ℝ) :
    HasMFDerivAt IR IE (fun s : ℝ↦translationFlow (p,s)) t
      ((1:ℝ→L[ℝ]ℝ).smulRight (actualNativeSignedPencilField Ω.form Ω.form αForm t (translationFlow (p,t)))) := by
  have h1 : HasFDerivAt (fun s : ℝ↦p.1+s) (1:ℝ→L[ℝ]ℝ) t :=
    (hasFDerivAt_id (𝕜:=ℝ) t).const_add p.1
  have h2 : HasFDerivAt (fun _ : ℝ↦p.2) (0:ℝ→L[ℝ]ℝ) t := hasFDerivAt_const p.2 t
  let D : ℝ→L[ℝ]Plane := (1:ℝ→L[ℝ]ℝ).prod 0
  have hD : HasMFDerivAt IR IE (fun s : ℝ↦translationFlow (p,s)) t D := (h1.prodMk h2).hasMFDerivAt
  have h : D=(1:ℝ→L[ℝ]ℝ).smulRight
      (show Plane from actualNativeSignedPencilField Ω.form Ω.form αForm t (translationFlow (p,t))) := by
    rw [actual_field_is_nonzero_translation]
    apply ContinuousLinearMap.ext
    intro s
    change (s,0)=s • ((1:ℝ),(0:ℝ))
    simp
  exact h ▸ hD

/-- Nonzero actual signed vector field, honest time-one map, exact
native closed-form pullback in the required direction. -/
theorem raw_translation_preserves_actual_form :
    ∀ p∈(univ : Set Plane),Form.pullback (E:=Plane) (F:=Plane) (fun q : Plane↦translationFlow (q,1)) Ω.form p=Ω.form p := by
  refine actualNativeMaskedSignedMoser_time_one_pullback Ω Ω αForm α_smooth α_exact translationFlow
    translationFlow_smooth (fun p↦by simp [translationFlow]) univ ?_ (fun _↦1)
    contMDiff_const (fun p hp↦(hp (mem_univ p)).elim) (fun _↦⟨zero_le_one,le_rfl⟩) univ isOpen_univ
    (fun _ _↦rfl)
  intro p _ t _ht
  refine ⟨?_,translationFlow_deriv p t⟩
  rw [equalFormPencil]
  exact Ω.isSymplectic.2.2 _

/-- A genuine partial native symplectic diffeomorphism moves the
literal point, and its actual native inverse brings that point back. -/
theorem raw_actual_symplectic_time_one_inverse :
    ∃ C : PartialDiffeomorph IE IE Plane Plane ∞,
      C.source=univ ∧ C (0,0)=(1,0) ∧ C.symm (1,0)=(0,0) ∧
      ∀ p∈C.source,Form.pullback (E:=Plane) (F:=Plane) (C:Plane→Plane) Ω.form p=Ω.form p := by
  let f : Plane→Plane := fun p↦translationFlow (p,1)
  have hf : ContMDiff IE IE ∞ f := translationFlow_smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hinj : Injective f := by
    intro p q h
    have e1 := congrArg Prod.fst h
    have e2 := congrArg Prod.snd h
    exact Prod.ext (add_right_cancel e1) e2
  obtain ⟨C,hC,_hT,hF,hΩ⟩ := exists_actualNativeSymplecticPartialDiffeomorph Ω Ω f hf
    (⊤ : Opens Plane) (0,0) hinj.injOn raw_translation_preserves_actual_form
  have h0 : C (0,0)=(1,0) := by
    rw [show C (0,0)=f (0,0) from congrFun hF _]
    norm_num [f,translationFlow]
  have hCU : C.source = (univ : Set Plane) := hC
  have hx : ((0,0):Plane)∈C.source := hCU.symm ▸ mem_univ _
  have hi := C.left_inv hx
  rw [h0] at hi
  exact ⟨C,hCU,h0,hi,hΩ⟩

end RawActualMarkedTimeOneSymplecticTransport

#print axioms CannasHarness.Chapter28ActualMarkedTimeTransportMask.exists_actualMarkedTimeTransportMask
#print axioms CannasHarness.Chapter28ActualMaskedNativeFlowTrace.actualNativeMaskedFlowTime
#print axioms CannasHarness.Chapter28ActualMaskedNativeFlowTrace.actualNativeMaskedFlowTrace
#print axioms CannasHarness.Chapter28ActualMaskedNativeFlowTrace.actualNativeMaskedFlowTrace_smooth
#print axioms CannasHarness.Chapter28ActualMaskedNativeFlowTrace.actualNativeMaskedFlowTrace_time_jet
#print axioms CannasHarness.Chapter28ActualMaskedNativeFlowTrace.actualNativeMaskedFlowTrace_preserves_endpoints
#print axioms CannasHarness.Chapter28ActualMaskedSignedMoserPullback.actualNativeSignedMoserField_spacetime_null
#print axioms CannasHarness.Chapter28ActualMaskedSignedMoserPullback.actualNativeMaskedSignedMoser_time_one_pullback
#print axioms CannasHarness.Chapter28ActualNativeSymplecticPartialDiffeomorph.actualNativeSymplecticPullback_invertible_jet
#print axioms CannasHarness.Chapter28ActualNativeSymplecticPartialDiffeomorph.exists_actualNativeSymplecticPartialDiffeomorph
#print axioms CannasHarness.Chapter28ActualMarkedRelativeSymplecticEquivalence.exists_actualMarkedRelativeSymplecticEquivalence
#print axioms RawActualMarkedTimeOneSymplecticTransport.actual_field_is_nonzero_translation
#print axioms RawActualMarkedTimeOneSymplecticTransport.raw_translation_preserves_actual_form
#print axioms RawActualMarkedTimeOneSymplecticTransport.raw_actual_symplectic_time_one_inverse
