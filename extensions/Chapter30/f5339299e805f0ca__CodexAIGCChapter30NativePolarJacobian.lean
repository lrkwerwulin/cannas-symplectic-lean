import CannasHarness.CodexAIGCChapter30NativeCutoffPolarPullback
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Actual oriented polar Jacobian for the local integer-weight model,
transported between the original native polar map and the pinned real
and complex Mathlib polar coordinates. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

noncomputable section
open scoped Manifold ContDiff Topology
open Set TopologicalSpace ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCutoffStokes

/-- The standard ordered real orientation frame of the complex plane. -/
def nativeComplexFrame : Fin 2 → ℂ := ![(1:ℂ),Complex.I]

private def realProdComplex : (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap

theorem nativeWeightBoundary_eq_complexPolar (r t : ℝ) :
    nativeWeightBoundary r t = Complex.polarCoord.symm (r,t) := by
  rw [Complex.polarCoord_symm_apply]
  unfold nativeWeightBoundary
  rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem realProdComplex_polar (q : ℝ × ℝ) :
    realProdComplex (polarCoord.symm q) = Complex.polarCoord.symm q := rfl

private theorem realProdComplex_frame (i : Fin 2) :
    realProdComplex (Module.Basis.finTwoProd ℝ i) = nativeComplexFrame i := by
  fin_cases i
  · change realProdComplex (Module.Basis.finTwoProd ℝ 0) = nativeComplexFrame 0
    rw [Module.Basis.finTwoProd_zero]
    apply Complex.ext <;> rfl
  · change realProdComplex (Module.Basis.finTwoProd ℝ 1) = nativeComplexFrame 1
    rw [Module.Basis.finTwoProd_one]
    apply Complex.ext <;> rfl

/-- The actual derivative of the lifted polar map, after forgetting the
two genuine open-submanifold structures. -/
private theorem nativeWeightPolar_mfderiv (w : ℤ) (hw : w ≠ 0) (p : nativePositivePolarParams) :
    (mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℂ) (nativeWeightPolar w hw) p : ℝ × ℝ →L[ℝ] ℂ) =
      realProdComplex.comp (fderivPolarCoordSymm p.val) := by
  let F := nativeWeightPolar w hw
  let G : ℝ × ℝ → ℂ := realProdComplex ∘ polarCoord.symm
  let J : nativePositivePolarParams → ℝ × ℝ := Subtype.val
  let I : NativeLinearWeightMoving w → ℂ := Subtype.val
  have he : I ∘ F = G ∘ J := by
    funext p'
    change nativeWeightBoundary p'.val.1 p'.val.2 = realProdComplex (polarCoord.symm p'.val)
    rw [realProdComplex_polar, nativeWeightBoundary_eq_complexPolar]
  have hI : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ I := contMDiff_subtype_val
  have hJ : ContMDiff 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℝ × ℝ) ∞ J := contMDiff_subtype_val
  have hG : HasFDerivAt G (realProdComplex.comp (fderivPolarCoordSymm p.val)) p.val :=
    realProdComplex.hasFDerivAt.comp _ (hasFDerivAt_polarCoord_symm p.val)
  have H₁ := mfderiv_comp p ((hI (F p)).mdifferentiableAt (by simp))
    ((nativeWeightPolar_smooth w hw p).mdifferentiableAt (by simp))
  have H₂ := mfderiv_comp p hG.differentiableAt.mdifferentiableAt
    ((hJ p).mdifferentiableAt (by simp))
  let dF : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℂ) F p
  let dI : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) I (F p)
  let dJ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℝ × ℝ) J p
  let dG : (ℝ × ℝ) →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℂ) G p.val
  change (mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℂ) (I ∘ F) p : ℝ × ℝ →L[ℝ] ℂ) =
    dI.comp dF at H₁
  rw [he] at H₁
  change (mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℂ) (G ∘ J) p : ℝ × ℝ →L[ℝ] ℂ) =
    dG.comp dJ at H₂
  have h := H₁.symm.trans H₂
  have hdi : dI = ContinuousLinearMap.id ℝ ℂ := nativeOpenInclusion_mfderiv _ _
  have hdj : dJ = ContinuousLinearMap.id ℝ (ℝ × ℝ) := nativeOpenInclusion_mfderiv _ _
  have hdg : dG = realProdComplex.comp (fderivPolarCoordSymm p.val) := by
    unfold dG
    rw [mfderiv_eq_fderiv]
    exact hG.fderiv
  rw [hdi,hdj,id_comp,comp_id,hdg] at h
  exact h

/-- The actual Cartesian scalar coefficient of the zero-extended form. -/
def nativePlaneCartesianCoefficient {w : ℤ} (A : Form ℂ (NativeLinearWeightMoving w) 2)
    (z : ℂ) : ℝ :=
  (show NativeAlt ℂ 2 from nativeOpenFormExtend (nativeWeightAction w).movingLocus A z)
    nativeComplexFrame

/-- Signed Jacobian transport of an arbitrary actual moving-plane 2-form.
The factor is r, not |r| (its sign is fixed by the ordered orientation). -/
theorem nativeWeightPolar_eval₂_cartesian {w : ℤ} (hw : w ≠ 0)
    (A : Form ℂ (NativeLinearWeightMoving w) 2) (p : nativePositivePolarParams) :
    Form.eval₂ (Form.pullback (E := ℝ × ℝ) (nativeWeightPolar w hw) A) p (1,0) (0,1) =
      p.val.1 * nativePlaneCartesianCoefficient A (Complex.polarCoord.symm p.val) := by
  let F := nativeWeightPolar w hw
  let L := fderivPolarCoordSymm p.val
  let b := Module.Basis.finTwoProd ℝ
  let T : NativeAlt ℂ 2 := A (F p)
  have hFrame : (![((1,0):ℝ × ℝ),(0,1)] : Fin 2 → ℝ × ℝ) = b := by
    funext i
    fin_cases i
    · exact (Module.Basis.finTwoProd_zero ℝ).symm
    · exact (Module.Basis.finTwoProd_one ℝ).symm
  have hPoint : (F p).val = Complex.polarCoord.symm p.val := nativeWeightBoundary_eq_complexPolar _ _
  change T (fun i =>
    (mfderiv 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,ℂ) F p : ℝ × ℝ →L[ℝ] ℂ)
      ((![((1,0):ℝ × ℝ),(0,1)] : Fin 2 → ℝ × ℝ) i)) = _
  rw [nativeWeightPolar_mfderiv w hw p, hFrame, ← hPoint]
  change ((T.compContinuousLinearMap realProdComplex).compContinuousLinearMap L) b =
    p.val.1 * nativePlaneCartesianCoefficient A (F p).val
  rw [topCAM_pullback_basis, det_fderivPolarCoordSymm]
  unfold nativePlaneCartesianCoefficient
  rw [nativeOpenFormExtend_apply]
  change p.val.1 * T (fun i => realProdComplex (b i)) = p.val.1 * T nativeComplexFrame
  congr 1
  exact congrArg T (funext realProdComplex_frame)

end CannasHarness.Smooth.NativeCutoffStokes
