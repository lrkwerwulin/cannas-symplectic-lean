import CannasHarness.Chapter30ActualIsotropicMomentNormalCorrection
import CannasHarness.Chapter30ActualOriginalTorusDHAbsoluteContinuity
import CannasHarness.Chapter30NativeCouplingContraction

/-! The true half-skew normal correction applied to the actual original
native period-one torus moment, not an abstract presentation of its
pairing. This is still a POINTWISE right inverse, not a smooth choice
along a band or a constructed flow. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27NativeMomentRegularity
open Ch30ActualCircleCoupling
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] [DecidableEq I]
  {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "TD" => (CircleProductModel I→L[ℝ]ℝ)
local notation "IG" => 𝓘(ℝ,CircleProductModel I)
local notation "IE" => 𝓘(ℝ,E)
local notation "ITD" => 𝓘(ℝ,TD)
local notation "Y" => (I→ℝ)

/-- At any actual regular point, construct an original right inverse
for the actual period-one moment coordinates, isotropic for the
actual form and with the original signed pairing with the actual
period-one infinitesimal orbit directions. -/
theorem actual_original_book_torus_isotropic_moment_normal_at :
    letI := standardCircleProductChartedSpace I
    ∀ (ψ : SmoothAction (CircleProductModel I) (I→Circle) E M)
      (w : SymplecticForm E M) (μ : M→TD), IsMomentMap ψ w μ →
      ∀ p : M, Surjective (mfderiv IE ITD μ p) →
      ∃ N : Y→L[ℝ]E,
        (∀ ξ : Y, actualBookTorusDualCoordinates ((mfderiv IE ITD μ p) (N ξ))=ξ) ∧
        (∀ ξ η : Y, Form.eval₂ w.form p (N ξ) (N η)=0) ∧
        (∀ ξ η : Y, Form.eval₂ w.form p
          (ψ.fundamental (actualNativePeriodizationJet η) p) (N ξ)=∑ i, η i*ξ i) := by
  letI := standardCircleProductChartedSpace I
  intro ψ w μ hμ p hp
  let C := actualBookTorusDualCoordinates (I:=I)
  let D : E→L[ℝ]TD := mfderiv IE ITD μ p
  let P : E→L[ℝ]Y := C.toContinuousLinearMap.comp D
  let J : Y→L[ℝ]CircleProductModel I := actualNativePeriodizationJet
  let O : (I→Circle)→M := fun g => ψ.action g p
  let L : CircleProductModel I→L[ℝ]E := mfderiv IG IE O (1 : I→Circle)
  let X : Y→L[ℝ]E := L.comp J
  let Ω : E [⋀^Fin 2]→L[ℝ]ℝ := w.form p
  let B : E→L[ℝ](E→L[ℝ]ℝ) := (nativePairContraction Ω).toContinuousLinearMap
  have hB (u v : E) : B u v=Form.eval₂ w.form p u v := nativePairContraction_eval Ω u v
  have hSkew (u v : E) : B u v= -B v u := nativePairContraction_swap Ω u v
  have hXeval (η : Y) : X η=ψ.fundamental (J η) p := rfl
  have hAd (g : I→Circle) (Z : CircleProductModel I) : adjointAtOne (D:=CircleProductModel I) g Z=Z := by
    have hg : (fun h : I→Circle => g*h*g⁻¹)=id := by
      funext h
      simp [mul_assoc]
    unfold adjointAtOne
    rw [hg,mfderiv_id]
    rfl
  have hInv (g : I→Circle) : μ (O g)=μ p := by
    apply ContinuousLinearMap.ext
    intro Z
    exact (hμ.equivariant g p Z).trans (congrArg (μ p) (hAd g⁻¹ Z))
  have hO : ContMDiff IG IE ∞ O := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hAt : O (1 : I→Circle)=p := ψ.one p
  have hDL : D.comp L=0 := by
    have hchain := mfderiv_comp (1 : I→Circle)
      (hμ.smooth.mdifferentiableAt (x:=O (1:I→Circle)) (by simp))
      (hO.mdifferentiableAt (by simp))
    have he : μ ∘ O=fun _ => μ p := funext hInv
    rw [he,mfderiv_const,hAt] at hchain
    exact hchain.symm
  have hPX (η : Y) : P (X η)=0 := by
    change C (D (L (J η)))=0
    have h := congrArg (fun Q : CircleProductModel I→L[ℝ]TD => Q (J η)) hDL
    change D (L (J η))=0 at h
    rw [h,map_zero]
  have hSpan (η : Y) : ∑ i, η i • Pi.single i (1:ℝ)=η := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hHam (η : Y) (v : E) : B (X η) v=∑ i, η i*P v i := by
    rw [hB,hXeval,←hμ.hamiltonian,actual_native_moment_component_derivative μ hμ.smooth]
    change (D v) (J η)=_
    calc
      _=(D v) (J (∑ i, η i • Pi.single i (1:ℝ))) :=
        congrArg (fun y => (D v) (J y)) (hSpan η).symm
      _=_ := by
        simp only [map_sum,map_smul,smul_eq_mul]
        rfl
  obtain ⟨R,hR⟩ := P.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (C.surjective.comp hp))
  have hPR (ξ : Y) : P (R ξ)=ξ := congrArg (fun A : Y→L[ℝ]Y => A ξ) hR
  obtain ⟨Γ,hN,hNil,hNorm⟩ := actual_isotropic_moment_normal_right_inverse
    B hSkew P R X hPR hPX hHam
  exact ⟨R+X.comp Γ,hN,fun ξ η => (hB _ _).symm.trans (hNil ξ η),
    fun ξ η => (hB _ _).symm.trans (hNorm ξ η)⟩

#print axioms actual_original_book_torus_isotropic_moment_normal_at
end CannasHarness.Smooth.Ch30BookCircle
