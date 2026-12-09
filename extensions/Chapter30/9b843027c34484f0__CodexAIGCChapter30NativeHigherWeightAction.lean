import CannasHarness.CodexAIGCChapter30NativeHigherWeightSigma

/-! Actual higher-dimensional signed linear circle action and its
native radian infinitesimal velocity. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3100000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter Module
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeHigherWeight

variable {n : ℕ}

def complexCoord (i : Fin n) : Model n →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (coord i 0)) +
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (Complex.ofRealCLM.comp (coord i 1)))

theorem complexCoord_apply (i : Fin n) (z : Model n) :
    complexCoord i z = (z (i,0):ℂ) + (z (i,1):ℂ)*Complex.I := by
  change (z (i,0):ℂ) + Complex.I*(z (i,1):ℂ) = _
  rw [mul_comm Complex.I]

theorem complexCoord_re (i : Fin n) (z : Model n) : (complexCoord i z).re = z (i,0) := by
  simp [complexCoord_apply,Complex.mul_re]

theorem complexCoord_im (i : Fin n) (z : Model n) : (complexCoord i z).im = z (i,1) := by
  simp [complexCoord_apply,Complex.mul_im]

theorem eq_of_complexCoord_eq {z y : Model n}
    (h : ∀ i, complexCoord i z = complexCoord i y) : z = y := by
  apply WithLp.ofLp_injective 2
  funext i
  rcases i with ⟨i,k⟩
  fin_cases k
  · exact (complexCoord_re i z).symm.trans ((congrArg Complex.re (h i)).trans (complexCoord_re i y))
  · exact (complexCoord_im i z).symm.trans ((congrArg Complex.im (h i)).trans (complexCoord_im i y))

def blockRotate (w : Fin n → ℤ) (g : Circle) (z : Model n) : Model n :=
  WithLp.toLp 2 (fun j : Fin n × Fin 2 =>
    let u := (nativeWeightAction (w j.1)).act g (complexCoord j.1 z)
    if j.2 = 0 then u.re else u.im)

theorem complexCoord_blockRotate (w : Fin n → ℤ) (g : Circle) (z : Model n) (i : Fin n) :
    complexCoord i (blockRotate w g z) = (nativeWeightAction (w i)).act g (complexCoord i z) := by
  apply Complex.ext
  · rw [complexCoord_re]; simp [blockRotate]
  · rw [complexCoord_im]; simp [blockRotate]

theorem blockRotate_smooth (w : Fin n → ℤ) :
    ContMDiff ((𝓡 1).prod (𝓘(ℝ,Model n))) 𝓘(ℝ,Model n) ∞
      (fun q : Circle × Model n => blockRotate w q.1 q.2) := by
  let P : (Fin n × Fin 2 → ℝ) ≃L[ℝ] Model n := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n × Fin 2)).symm
  have hP : ContMDiff 𝓘(ℝ,Fin n × Fin 2 → ℝ) 𝓘(ℝ,Model n) ∞ P := P.contDiff.contMDiff
  change ContMDiff _ _ _ (P ∘ fun (q : Circle × Model n) (j : Fin n × Fin 2) =>
    let u := (nativeWeightAction (w j.1)).act q.1 (complexCoord j.1 q.2)
    if j.2 = 0 then u.re else u.im)
  apply hP.comp
  apply contMDiff_pi_space.mpr
  intro j
  have hc : ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,ℂ) ∞ (complexCoord j.1) :=
    (complexCoord j.1).contDiff.contMDiff
  let G : Circle × Model n → ℂ := fun q =>
    (nativeWeightAction (w j.1)).act q.1 (complexCoord j.1 q.2)
  have hG : ContMDiff ((𝓡 1).prod (𝓘(ℝ,Model n))) 𝓘(ℝ,ℂ) ∞ G :=
    (nativeWeightAction (w j.1)).smooth.comp (contMDiff_fst.prodMk (hc.comp contMDiff_snd))
  change ContMDiff ((𝓡 1).prod (𝓘(ℝ,Model n))) 𝓘(ℝ,ℝ) ∞
    (fun q => if j.2 = 0 then (G q).re else (G q).im)
  split_ifs
  · exact Complex.reCLM.contDiff.contMDiff.comp hG
  · exact Complex.imCLM.contDiff.contMDiff.comp hG

/-- The genuine smooth product of the verified one-dimensional signed
complex circle representations, on the real ℓ² coordinate model. -/
def blockAction (w : Fin n → ℤ) : NativeCircleAction (Model n) (Model n) where
  act := blockRotate w
  unit z := by
    apply eq_of_complexCoord_eq
    intro i
    rw [complexCoord_blockRotate,(nativeWeightAction (w i)).unit]
  mul g h z := by
    apply eq_of_complexCoord_eq
    intro i
    rw [complexCoord_blockRotate,complexCoord_blockRotate,complexCoord_blockRotate,
      (nativeWeightAction (w i)).mul]
  smooth := blockRotate_smooth w

theorem complexCoord_velocity (w : Fin n → ℤ) (z : Model n) (i : Fin n) :
    complexCoord i (velocity w z) = (nativeWeightAction (w i)).generator (complexCoord i z) := by
  rw [nativeWeightGenerator]
  apply Complex.ext
  · rw [complexCoord_re,velocity_x,Complex.mul_re,Complex.mul_re,Complex.mul_im]
    simp [complexCoord_re,complexCoord_im]
  · rw [complexCoord_im,velocity_y,Complex.mul_im,Complex.mul_re,Complex.mul_im]
    simp [complexCoord_re,complexCoord_im]

theorem blockAction_generator (w : Fin n → ℤ) (z : Model n) :
    (blockAction w).generator z = velocity w z := by
  apply eq_of_complexCoord_eq
  intro i
  let C := complexCoord i
  let a := blockAction w
  let b := nativeWeightAction (w i)
  have hC : ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,ℂ) ∞ C := C.contDiff.contMDiff
  have h0 : C ∘ a.orbitCurve z = b.orbitCurve (C z) :=
    funext fun t => complexCoord_blockRotate w (Circle.exp t) z i
  have h := mfderiv_comp_of_eq ((hC z).mdifferentiableAt (by simp))
    ((a.orbitCurve_smooth z 0).mdifferentiableAt (by simp)) (a.orbitCurve_zero z)
  have hD : (mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,ℂ) C z : Model n →L[ℝ] ℂ) = C := by
    rw [mfderiv_eq_fderiv]
    exact C.fderiv
  rw [h0, a.orbitCurve_zero, hD] at h
  have h' := congrArg (fun D : ℝ →L[ℝ] ℂ => D 1) h
  change b.generator (C z) = C (a.generator z) at h'
  exact h'.symm.trans (complexCoord_velocity w z i).symm

theorem blockAction_fixed_iff_zero (w : Fin n → ℤ) (hw : ∀ i, w i ≠ 0)
    (z : Model n) : z ∈ (blockAction w).fixedLocus ↔ z = 0 := by
  constructor
  · intro h
    apply eq_of_complexCoord_eq
    intro i
    have hF : complexCoord i z ∈ (nativeWeightAction (w i)).fixedLocus := by
      intro g
      rw [← complexCoord_blockRotate]
      exact congrArg (complexCoord i) (h g)
    rw [(nativeWeight_fixed_iff_zero (w i) (hw i) (complexCoord i z)).mp hF,_root_.map_zero]
  · rintro rfl g
    apply eq_of_complexCoord_eq
    intro i
    change complexCoord i (blockRotate w g 0) = complexCoord i 0
    rw [complexCoord_blockRotate,_root_.map_zero]
    exact mul_zero _

end CannasHarness.Smooth.NativeHigherWeight
