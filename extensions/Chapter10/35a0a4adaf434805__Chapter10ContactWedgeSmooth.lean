import CannasHarness.CodexAIGCContactPowerProof
import CannasHarness.Chapter10GrayNativeContactCoordinates

/-! Smoothness and pullback naturality for the unchanged literal
contact wedge operators. These are native continuous alternating
maps, with the original normalization and zero-th power. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace CannasHarness.Smooth.Ch10ContactWedgeSmooth
open Ch10GrayNativeContactCoordinates
variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem wedgeCovector_smoothOn {U : Set P} {k : ℕ} (A : P → E →L[ℝ] ℝ)
    (ψ : P → E [⋀^Fin k]→L[ℝ] ℝ) (hA : ContDiffOn ℝ ∞ A U)
    (hψ : ContDiffOn ℝ ∞ ψ U) :
    ContDiffOn ℝ ∞ (fun p => ch10WedgeCovector (A p) (ψ p)) U := by
  have h := (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E ℝ).contDiff.comp_contDiffOn
    (hA.smulRight hψ)
  exact h.congr fun p _ => (ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply _).symm

theorem wedgeTwo_smoothOn [FiniteDimensional ℝ E] {U : Set P} {k : ℕ} (B : P → E [⋀^Fin 2]→L[ℝ] ℝ)
    (ψ : P → E [⋀^Fin k]→L[ℝ] ℝ) (hB : ContDiffOn ℝ ∞ B U)
    (hψ : ContDiffOn ℝ ∞ ψ U) :
    ContDiffOn ℝ ∞ (fun p => ch10WedgeTwo (B p) (ψ p)) U := by
  let G := E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ
  let gNorm : NormedAddCommGroup G := inferInstance
  letI : AddCommMonoid G := gNorm.toAddCommMonoid
  letI : AddCommGroup G := gNorm.toAddCommGroup
  letI : TopologicalSpace G := gNorm.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI : NormedAddCommGroup G := gNorm
  letI : Module ℝ G := (inferInstance : NormedSpace ℝ G).toModule
  letI : NormedSpace ℝ G := inferInstance
  let e := (unbundleOne (E := E)).toContinuousLinearMap
  let T := (ContinuousLinearMap.smulRightL ℝ E (E [⋀^Fin k]→L[ℝ] ℝ)).flip
  let Alt := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E ℝ
  have hCurry : @IsBoundedLinearMap ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) (E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ)
      (inferInstance : Semiring ℝ)
      (inferInstance : NormedAddCommGroup (E [⋀^Fin 2]→L[ℝ] ℝ)).toSeminormedAddCommGroup
      (inferInstance : NormedSpace ℝ (E [⋀^Fin 2]→L[ℝ] ℝ)).toModule
      (inferInstance : NormedAddCommGroup (E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ)).toSeminormedAddCommGroup
      (inferInstance : NormedSpace ℝ (E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ)).toModule
      (fun C : E [⋀^Fin 2]→L[ℝ] ℝ => C.curryLeft) := {
    map_add := by intro C D; ext u v; rfl
    map_smul := by intro r C; ext u v; rfl
    bound := ⟨1,zero_lt_one,fun C => by rw [ContinuousAlternatingMap.norm_curryLeft]; simp⟩ }
  have hc : ContDiffOn ℝ ∞ (fun p => (B p).curryLeft) U := hCurry.contDiff.comp_contDiffOn hB
  let f : P → E →L[ℝ] E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
    fun p => (T (ψ p)).comp (e.comp (B p).curryLeft)
  have hf : ContDiffOn ℝ ∞ f U := by
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v
    have hu : ContDiffOn ℝ ∞ (fun p => unbundleOne ((B p).curryLeft u)) U :=
      (unbundleOne (E := E)).contDiff.comp_contDiffOn (hc.clm_apply (contDiffOn_const (c := u)))
    have hv := hu.clm_apply (contDiffOn_const (c := v))
    exact hv.smul hψ
  have hAlt : ContDiffOn ℝ ∞ (fun _ : P => Alt) U := contDiffOn_const
  have hInner := hAlt.clm_comp hf
  have h := ((ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k+1) ℝ E ℝ).contDiff.comp_contDiffOn hInner).const_smul (1/2 : ℝ)
  exact h.congr fun _ _ => rfl

theorem power_smoothOn [FiniteDimensional ℝ E] {U : Set P} (B : P → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hB : ContDiffOn ℝ ∞ B U) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p => ch10TwoFormPower (B p) n) U := by
  induction n with
  | zero => exact contDiffOn_const
  | succ n ih => exact wedgeTwo_smoothOn B (fun p => ch10TwoFormPower (B p) n) hB ih

theorem wedgeCovector_pullback {k : ℕ} (L : E →L[ℝ] F) (A : F →L[ℝ] ℝ)
    (ψ : F [⋀^Fin k]→L[ℝ] ℝ) :
    ch10WedgeCovector (A.comp L) (ψ.compContinuousLinearMap L) =
      (ch10WedgeCovector A ψ).compContinuousLinearMap L := by
  ext v
  change ch10WedgeCovector (A.comp L) (ψ.compContinuousLinearMap L) v =
    ch10WedgeCovector A ψ (L ∘ v)
  rw [ch10WedgeCovector,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ch10WedgeCovector,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

theorem wedgeTwo_pullback {k : ℕ} (L : E →L[ℝ] F) (B : F [⋀^Fin 2]→L[ℝ] ℝ)
    (ψ : F [⋀^Fin k]→L[ℝ] ℝ) :
    ch10WedgeTwo (B.compContinuousLinearMap L) (ψ.compContinuousLinearMap L) =
      (ch10WedgeTwo B ψ).compContinuousLinearMap L := by
  ext v
  change ch10WedgeTwo (B.compContinuousLinearMap L) (ψ.compContinuousLinearMap L) v =
    ch10WedgeTwo B ψ (L ∘ v)
  rw [ch10WedgeTwo_eval,ch10WedgeTwo_eval]
  have hTwo (u w : E) : L ∘ (![u,w] : Fin 2 → E) = ![L u,L w] := by
    funext i
    fin_cases i <;> rfl
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,hTwo]
  rfl

theorem power_pullback (L : E →L[ℝ] F) (B : F [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) :
    ch10TwoFormPower (B.compContinuousLinearMap L) n =
      (ch10TwoFormPower B n).compContinuousLinearMap L := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ch10WedgeTwo (B.compContinuousLinearMap L)
      (ch10TwoFormPower (B.compContinuousLinearMap L) n) =
      (ch10WedgeTwo B (ch10TwoFormPower B n)).compContinuousLinearMap L
    rw [ih,wedgeTwo_pullback]

#print axioms power_smoothOn
#print axioms power_pullback
end CannasHarness.Smooth.Ch10ContactWedgeSmooth
