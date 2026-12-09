import CannasHarness.CodexAIGCChapter21SphereSymplectic
import CannasHarness.CodexAIGCUnnumbered18FlowForm

/-! Cannas da Silva §21.4 PDF 137:b009: finite rotations and the true
autonomous flow of the height Hamiltonian on the actual sphere. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch21SphereRotation
open Ch18Pendulum

private theorem rotate_mul (g h : Circle) (x : Sphere) :
    rotate (g*h) x = rotate g (rotate h x) :=
  @mul_smul Circle Sphere _ circleAction.toSemigroupAction g h x

private theorem rotate_one (x : Sphere) : rotate 1 x = x :=
  @one_smul Circle Sphere _ circleAction x

/-- Each member of the actual circle action is a native sphere diffeomorphism. -/
def rotateDiffeomorph (g : Circle) : Sphere ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere where
  toFun := rotate g
  invFun := rotate g⁻¹
  left_inv x := by rw [← rotate_mul, inv_mul_cancel, rotate_one]
  right_inv x := by rw [← rotate_mul, mul_inv_cancel, rotate_one]
  contMDiff_toFun := rotate_contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := rotate_contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

private theorem orbit_shift (x : Sphere) (t s : ℝ) :
    rotationOrbit x s = rotationOrbit (rotationOrbit x t) (s - t) := by
  rw [← rotate_exp, ← rotate_exp, ← rotate_exp, ← rotate_mul, ← Circle.exp_add, sub_add_cancel]

/-- The finite angles are a genuine global smooth isotopy. -/
def rotationIsotopy : Isotopy Model Sphere where
  atTime t := rotateDiffeomorph (Circle.exp t)
  starts x := (rotate_exp x 0).trans (rotationOrbit_zero x)
  smooth := by
    exact rotate_contMDiff.comp
      (((contMDiff_circleExp (m := ∞)).comp contMDiff_snd).prodMk contMDiff_fst)

/-- Every sphere rotation trajectory solves the original native
manifold integral-curve equation with the actual axial generator. -/
theorem rotationIsotopy_isFlowOf : IsFlowOf rotationIsotopy axialSmoothVectorField := by
  intro x
  have horbit : (fun t ↦ rotationIsotopy.atTime t x) = rotationOrbit x :=
    funext fun t ↦ rotate_exp x t
  rw [horbit]
  intro t
  let y := rotationOrbit x t
  let f := rotationOrbit y
  let σ : ℝ → ℝ := fun s ↦ s - t
  have hσ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) σ t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
  have hs : σ t = 0 := sub_self t
  have hf := (orbit_contMDiff y).mdifferentiableAt (x := σ t) (by simp)
  have hcomp := hf.hasMFDerivAt.comp t hσ
  have hEq : f ∘ σ = rotationOrbit x := funext fun s ↦ (orbit_shift x t s).symm
  rw [hEq] at hcomp
  have hL : (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f (σ t) : ℝ →L[ℝ] Model) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (axialGenerator y) := by
    have harg := congrArg (fun s : ℝ ↦
      (show ℝ →L[ℝ] Model from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f s)) hs
    refine harg.trans ?_
    apply ContinuousLinearMap.ext
    intro u
    let L : ℝ →L[ℝ] Model := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0
    change L u = u • L 1
    have h : L (u • (1 : ℝ)) = u • L 1 := L.map_smul u 1
    simpa [smul_eq_mul] using h
  let A : ℝ →L[ℝ] Model := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f (σ t)
  change HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (rotationOrbit x) t (A.comp (ContinuousLinearMap.id ℝ ℝ)) at hcomp
  have hAB : A.comp (ContinuousLinearMap.id ℝ ℝ) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (axialGenerator y : Model) := (A.comp_id).trans hL
  exact (congrArg (fun L : ℝ →L[ℝ] Model ↦
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (rotationOrbit x) t L) hAB).mp hcomp

private def ambientRotate (g : Circle) : Ambient →L[ℝ] Ambient :=
  ({ toFun := fun x ↦ WithLp.toLp 2 ![(g : ℂ).re * x 0 - (g : ℂ).im * x 1,
       (g : ℂ).im * x 0 + (g : ℂ).re * x 1, x 2]
     map_add' := by
       intro x y
       ext i
       fin_cases i <;> simp <;> ring
     map_smul' := by
       intro t x
       ext i
       fin_cases i <;> simp [smul_eq_mul] <;> ring } : Ambient →ₗ[ℝ] Ambient).toContinuousLinearMap

private theorem rotate_derivative (g : Circle) (x : Sphere) (v : TangentSpace (𝓡 2) x) :
    spherePush (rotate g x) (mfderiv (𝓡 2) (𝓡 2) (rotate g) x v) =
      ambientRotate g (spherePush x v) := by
  let i : Sphere → Ambient := (↑)
  have hi : ContMDiff (𝓡 2) 𝓘(ℝ, Ambient) ∞ i := by
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩
    exact contMDiff_coe_sphere
  have hr : ContMDiff (𝓡 2) (𝓡 2) ∞ (rotate g) := (rotateDiffeomorph g).contMDiff
  have h1 := mfderiv_comp x (hi.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp x (ambientRotate g).differentiableAt.mdifferentiableAt
    (hi.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, (ambientRotate g).fderiv] at h2
  have he : i ∘ rotate g = ambientRotate g ∘ i := rfl
  have H : (mfderiv (𝓡 2) 𝓘(ℝ, Ambient) (i ∘ rotate g) x : Model →L[ℝ] Ambient) =
      mfderiv (𝓡 2) 𝓘(ℝ, Ambient) (ambientRotate g ∘ i) x :=
    congrArg (fun f : Sphere → Ambient ↦
      (show Model →L[ℝ] Ambient from mfderiv (𝓡 2) 𝓘(ℝ, Ambient) f x)) he
  exact congrArg (fun L : Model →L[ℝ] Ambient ↦ L v) (h1.symm.trans (H.trans h2))

/-- The ambient determinant-one rotation preserves the actual outward
round symplectic form, for every circle element. -/
theorem rotateDiffeomorph_symplectic (g : Circle) :
    IsSymplectomorphism sphereRoundSymplectic sphereRoundSymplectic (rotateDiffeomorph g) := by
  unfold IsSymplectomorphism
  funext x
  apply ContinuousAlternatingMap.ext
  intro V
  have hV : V = ![V 0, V 1] := by funext i; fin_cases i <;> rfl
  let R : TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) (rotate g x) :=
    mfderiv (𝓡 2) (𝓡 2) (rotate g) x
  have hv : R ∘ V = ![R (V 0), R (V 1)] := by funext i; fin_cases i <;> rfl
  change sphereRoundForm (rotate g x) (R ∘ V) = sphereRoundForm x V
  rw [hv, hV]
  change Form.eval₂ sphereRoundForm (rotate g x) (R (V 0)) (R (V 1)) =
    Form.eval₂ sphereRoundForm x (V 0) (V 1)
  rw [sphereRoundForm_eval, sphereRoundForm_eval]
  unfold roundArea
  rw [show spherePush (rotate g x) (R (V 0)) = ambientRotate g (spherePush x (V 0)) from
      rotate_derivative g x (V 0),
    show spherePush (rotate g x) (R (V 1)) = ambientRotate g (spherePush x (V 1)) from
      rotate_derivative g x (V 1)]
  have hg : (g : ℂ).re ^ 2 + (g : ℂ).im ^ 2 = 1 := by
    have hn : Complex.normSq (g : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    simpa [Complex.normSq_apply, pow_two] using hn
  set a := spherePush x (V 0)
  set b := spherePush x (V 1)
  let val (p q r : Ambient) :=
    p 0 * (q 1 * r 2 - q 2 * r 1) +
    p 1 * (q 2 * r 0 - q 0 * r 2) +
    p 2 * (q 0 * r 1 - q 1 * r 0)
  change val (ambientRotate g x.val) (ambientRotate g a) (ambientRotate g b) = val x.val a b
  calc
    _ = ((g : ℂ).re ^ 2 + (g : ℂ).im ^ 2) * val x.val a b := by
      simp [val, ambientRotate]
      ring
    _ = _ := by rw [hg, one_mul]

theorem rotationIsotopy_preserves : ch18PreservesForm rotationIsotopy sphereRoundSymplectic :=
  fun t ↦ rotateDiffeomorph_symplectic (Circle.exp t)

#print axioms rotateDiffeomorph_symplectic
#print axioms rotationIsotopy_preserves

#print axioms rotateDiffeomorph
#print axioms rotationIsotopy
#print axioms rotationIsotopy_isFlowOf
end CannasHarness.Smooth.Ch21SphereRotation
