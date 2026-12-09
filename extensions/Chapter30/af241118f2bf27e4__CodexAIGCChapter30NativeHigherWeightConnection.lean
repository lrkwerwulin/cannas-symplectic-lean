import CannasHarness.CodexAIGCChapter30NativeHigherWeightAction

/-! The explicit σ/‖z‖² is a genuine smooth invariant normalized circle
connection on the actual punctured higher-dimensional linear model. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators ComplexConjugate
open Set Filter Module
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCutoffStokes
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeHigherWeight

variable {n : ℕ}

theorem complexCoord_translateD (w : Fin n → ℤ) (k : Circle) (z v : Model n) (i : Fin n) :
    complexCoord i ((blockAction w).translateD k z v) =
      ((k ^ w i : Circle) : ℂ) * complexCoord i v := by
  let C := complexCoord i
  let a := blockAction w
  let L := (ContinuousLinearMap.mul ℝ ℂ ((k ^ w i : Circle) : ℂ)).comp C
  have hC : ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,ℂ) ∞ C := C.contDiff.contMDiff
  have he : C ∘ a.act k = L := funext fun q => complexCoord_blockRotate w k q i
  have h := mfderiv_comp z ((hC (a.act k z)).mdifferentiableAt (by simp))
    ((a.translate_smooth k z).mdifferentiableAt (by simp))
  have hDC : (mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,ℂ) C (a.act k z) : Model n →L[ℝ] ℂ) = C := by
    rw [mfderiv_eq_fderiv]
    exact C.fderiv
  have hDL : (mfderiv 𝓘(ℝ,Model n) 𝓘(ℝ,ℂ) L z : Model n →L[ℝ] ℂ) = L := by
    rw [mfderiv_eq_fderiv]
    exact L.fderiv
  rw [he,hDC,hDL] at h
  exact (DFunLike.congr_fun h v).symm

theorem norm_sq_complexCoord (z : Model n) : ‖z‖^2 = ∑ i, Complex.normSq (complexCoord i z) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two,Complex.normSq_apply,complexCoord_re,complexCoord_im]
  ring

theorem blockRotate_norm_sq (w : Fin n → ℤ) (k : Circle) (z : Model n) :
    ‖blockRotate w k z‖^2 = ‖z‖^2 := by
  rw [norm_sq_complexCoord,norm_sq_complexCoord]
  apply Finset.sum_congr rfl
  intro i _
  rw [complexCoord_blockRotate]
  change Complex.normSq (((k ^ w i : Circle) : ℂ) * complexCoord i z) = _
  rw [Complex.normSq_mul,Circle.normSq_coe,one_mul]

theorem sigma_imaginaryPair (w : Fin n → ℤ) (z v : Model n) :
    sigmaCovector w z v =
      ∑ i, (w i : ℝ)⁻¹ * (conj (complexCoord i z) * complexCoord i v).im := by
  rw [sigmaCovector_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,complexCoord_re,complexCoord_im]
  ring

theorem sigmaCovector_block_invariant (w : Fin n → ℤ) (k : Circle) (z v : Model n) :
    sigmaCovector w (blockRotate w k z) ((blockAction w).translateD k z v) =
      sigmaCovector w z v := by
  rw [sigma_imaginaryPair,sigma_imaginaryPair]
  apply Finset.sum_congr rfl
  intro i _
  rw [complexCoord_blockRotate,complexCoord_translateD]
  let g : Circle := k ^ w i
  have hg : conj (g : ℂ) * (g : ℂ) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
  congr 1
  change (conj ((g:ℂ)*complexCoord i z) * ((g:ℂ)*complexCoord i v)).im = _
  rw [map_mul]
  have H : (conj (g:ℂ) * conj (complexCoord i z)) *
      ((g:ℂ)*complexCoord i v) = conj (complexCoord i z) * complexCoord i v := by
    calc
      _ = (conj (g:ℂ) * (g:ℂ)) * (conj (complexCoord i z) * complexCoord i v) := by ring
      _ = _ := by rw [hg,one_mul]
  rw [H]

abbrev Moving (w : Fin n → ℤ) := (blockAction w).movingLocus

def sigmaOnMoving (w : Fin n → ℤ) : Form (Model n) (Moving w) 1 :=
  Form.pullback (E := Model n) (Subtype.val : Moving w → Model n) (sigma w)

theorem sigmaOnMoving_smooth (w : Fin n → ℤ) : (sigmaOnMoving w).IsSmooth :=
  nativePullback_isSmooth (sigma w) (sigma_smooth w) contMDiff_subtype_val

/-- Explicit angular connection on the actual open complement, not a
separately supplied normalization field. -/
def eta (w : Fin n → ℤ) : Form (Model n) (Moving w) 1 :=
  weightForm (fun q : Moving w => (‖q.val‖^2)⁻¹) (sigmaOnMoving w)

theorem eta_isSmooth (w : Fin n → ℤ) (hw : ∀ i, w i ≠ 0) : (eta w).IsSmooth := by
  apply weightForm_isSmooth _ _ _ (sigmaOnMoving_smooth w)
  intro q
  let f : Model n → ℝ := fun z => (‖z‖^2)⁻¹
  have hq : q.val ≠ 0 := fun h => q.property ((blockAction_fixed_iff_zero w hw q.val).mpr h)
  apply (contMDiffAt_subtype_iff (U := Moving w) (f := f)).mpr
  have hn : ContDiffAt ℝ ∞ (fun z : Model n => ‖z‖^2) q.val := (contDiffAt_norm ℝ hq).pow 2
  have hnz : (‖q.val‖^2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  exact (hn.inv hnz).contMDiffAt

theorem eta_eval (w : Fin n → ℤ) (q : Moving w) (v : Model n) :
    Form.eval₁ (eta w) q v = (‖q.val‖^2)⁻¹ * sigmaCovector w q.val v := by
  unfold eta weightForm
  have H : sigmaOnMoving w q = sigma w q.val :=
    nativeOpenPullback_eval (Moving w) (sigma w) q
  change (‖q.val‖^2)⁻¹ * (sigmaOnMoving w q ![v]) = _
  rw [H]
  rfl

theorem eta_invariant (w : Fin n → ℤ) : (blockAction w).movingAction.Invariant (eta w) := by
  intro k
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : (![v 0] : Fin 1 → Model n) = v := by
    funext j
    fin_cases j
    rfl
  rw [← hv]
  let g := (blockAction w).movingAction
  let D := g.translateD k q
  change (show NativeAlt (Model n) 1 from eta w (g.act k q)) (fun j => D (![v 0] j)) =
    (show NativeAlt (Model n) 1 from eta w q) ![v 0]
  have hV : (fun j => D (![v 0] j)) = ![D (v 0)] := by
    funext j
    fin_cases j
    rfl
  rw [hV]
  change Form.eval₁ (eta w) (g.act k q) (D (v 0)) = Form.eval₁ (eta w) q (v 0)
  rw [eta_eval, eta_eval]
  change (‖(g.act k q).val‖^2)⁻¹ * sigmaCovector w (g.act k q).val (g.translateD k q (v 0)) = _
  rw [(blockAction w).movingAction_act_val,(blockAction w).movingAction_translateD]
  rw [show (blockAction w).act k q.val = blockRotate w k q.val from rfl,
    blockRotate_norm_sq,sigmaCovector_block_invariant]

theorem eta_generator (w : Fin n → ℤ) (hw : ∀ i, w i ≠ 0) (q : Moving w) :
    Form.eval₁ (eta w) q ((blockAction w).movingAction.generator q) = 1 := by
  rw [eta_eval, (blockAction w).movingAction_generator, blockAction_generator,
    sigmaCovector_velocity w hw]
  have hq : q.val ≠ 0 := fun h => q.property ((blockAction_fixed_iff_zero w hw q.val).mpr h)
  exact inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hq))

/-- The verified native Cartan normalization associated with the
polynomial local model. -/
def connection (w : Fin n → ℤ) (hw : ∀ i, w i ≠ 0) :
    NativeCircleConnection (blockAction w).movingAction where
  oneForm := eta w
  smooth := eta_isSmooth w hw
  invariant := eta_invariant w
  normalized := eta_generator w hw

theorem eta_on_unitSphere_eval (w : Fin n → ℤ) (q : Moving w) (hq : ‖q.val‖ = 1)
    (v : Model n) : Form.eval₁ (eta w) q v = Form.eval₁ (sigma w) q.val v := by
  rw [eta_eval,hq,one_pow,inv_one,one_mul]
  rfl

end CannasHarness.Smooth.NativeHigherWeight
