import CannasHarness.Chapter28ActualMaskedSignedMoserPullback
import CannasHarness.Chapter28ActualNativeBoundarylessInverseWindow
import CannasHarness.Chapter28ActualOpenInjectiveLocalDiffeomorph
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeSymplecticPartialDiffeomorph
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualCircleCoupling
open CannasHarness.Chapter28ActualNativeBoundarylessInverseWindow
open CannasHarness.Chapter28ActualOpenInjectiveLocalDiffeomorph

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- Full symplectic pullback gives an actual invertible native jet
at the point, not just nondegeneracy of a restricted tangent form. -/
theorem actualNativeSymplecticPullback_invertible_jet
    (ω₀ ω₁ : SymplecticForm E M) (f : M→M) (p : M)
    (h : Form.pullback (E:=E) (F:=E) f ω₁.form p=ω₀.form p) :
    ∃ J : E≃L[ℝ]E,(show E→L[ℝ]E from mfderiv IE IE f p)=J.toContinuousLinearMap := by
  let D : E→L[ℝ]E := mfderiv IE IE f p
  have hi : Injective D.toLinearMap := by
    rw [←LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro u hu
    have hDu : D u=0 := hu
    apply ω₀.isSymplectic.2.2 p u
    intro v
    have hE := congrArg (fun C : E[⋀^Fin 2]→L[ℝ]ℝ↦C ![u,v]) h
    change Form.eval₂ (Form.pullback (E:=E) (F:=E) f ω₁.form) p u v=Form.eval₂ ω₀.form p u v at hE
    rw [actual_native_form_eval₂_pullback] at hE
    have he : Form.eval₂ ω₀.form p u v=Form.eval₂ ω₁.form (f p) (D u) (D v) := hE.symm
    rw [hDu] at he
    let Q : E[⋀^Fin 2]→L[ℝ]ℝ := ω₁.form (f p)
    have hz : Form.eval₂ ω₁.form (f p) 0 (D v)=0 := by
      change Q.curryLeft 0 ![D v]=0
      rw [map_zero]
      rfl
    exact he.trans hz
  let J := (D.toLinearMap.linearEquivOfInjective hi rfl).toContinuousLinearEquiv
  exact ⟨J,rfl⟩

/-- True open image and actual C∞ inverse follow from the native
domain-wide pullback and actual injectivity; no inverse map or
homeomorphism witness is given. -/
theorem exists_actualNativeSymplecticPartialDiffeomorph
    (ω₀ ω₁ : SymplecticForm E M) (f : M→M) (hf : ContMDiff IE IE ∞ f)
    (U : Opens M) (x₀ : M) (hInj : InjOn f U)
    (hΩ : ∀ p∈U,Form.pullback (E:=E) (F:=E) f ω₁.form p=ω₀.form p) :
    ∃ D : PartialDiffeomorph IE IE M M ∞,
      D.source=U ∧ D.target=f '' (U:Set M) ∧ (D:M→M)=f ∧
      ∀ p∈D.source,Form.pullback (E:=E) (F:=E) (D:M→M) ω₁.form p=ω₀.form p := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hLoc : IsLocalDiffeomorphOn IE IE ∞ f U := by
    intro p
    obtain ⟨A,hA⟩ := actualNativeSymplecticPullback_invertible_jet ω₀ ω₁ f p (hΩ p.val p.property)
    have hD : HasMFDerivAt IE IE f p A.toContinuousLinearMap := hA ▸
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt
    obtain ⟨B,hB,_hBU,hEq⟩ := exists_actualNativePartialDiffeomorph_of_jet f U U.isOpen hf.contMDiffOn
      p.val p.property A hD
    exact ⟨B,hB,hEq⟩
  obtain ⟨D,hD,hT,hfD⟩ := exists_actualPartialDiffeomorph_from_injOn f U U.isOpen x₀ hLoc hInj
  refine ⟨D,hD,hT,hfD,?_⟩
  rw [hD,hfD]
  exact hΩ

end CannasHarness.Chapter28ActualNativeSymplecticPartialDiffeomorph
