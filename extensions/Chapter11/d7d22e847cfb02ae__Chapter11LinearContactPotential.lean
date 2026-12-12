import CannasHarness.Chapter11PullbackNaturalityScoped
import CannasHarness.CodexAIGCContact
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The exact half-scaled skew-linear potential and its native pullback
The potential is 1/2 <Jp,dp>. Its actual exterior derivative is <Ju,v>.
Smoothness and naturality on the original smooth manifold are derived. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11LinearContactPotential
open Ch11PullbackNaturalityScoped
section Tensor
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

abbrev OneTensor := H [⋀^Fin 1]→L[ℝ] ℝ

def oneTensor : (H →L[ℝ] ℝ) ≃L[ℝ] OneTensor (H := H) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := H) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv

end Tensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def potentialCovector (J : H →L[ℝ] H) : H →L[ℝ] H →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ((innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ).comp J)

def potentialLinear (J : H →L[ℝ] H) : H →L[ℝ] OneTensor (H := H) :=
  (oneTensor (H := H)).toContinuousLinearMap.comp (potentialCovector J)

def potential (J : H →L[ℝ] H) : Form H H 1 := fun p => potentialLinear J p

theorem potential_eval (J : H →L[ℝ] H) (p v : H) :
    potential J p ![v] = (1 / 2 : ℝ) * inner ℝ (J p) v := rfl

theorem potential_inChart (J : H →L[ℝ] H) (p : H) :
    Form.inChart (potential J) p = potentialLinear J := by
  funext y
  simp only [Form.inChart,Form.pullback,chartAt_self_eq]
  change (potentialLinear J y).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,H) (id : H → H) y) = potentialLinear J y
  rw [mfderiv_id]
  ext z
  rfl

theorem potential_smooth (J : H →L[ℝ] H) : Form.IsSmooth (potential J) := by
  intro p
  rw [potential_inChart]
  exact (potentialLinear J).contDiff.contDiffOn

/-- The printed scale 1/2 cancels the two skew terms in the derivative. -/
theorem potential_exterior (J : H →L[ℝ] H)
    (hSk : ∀ u v : H, inner ℝ (J u) v = -inner ℝ u (J v)) (p u v : H) :
    Form.eval₂ (Form.exteriorDerivative (potential J)) p u v = inner ℝ (J u) v := by
  unfold Form.eval₂ Form.exteriorDerivative
  rw [potential_inChart,chartAt_self_eq]
  change (extDerivWithin (potentialLinear J) Set.univ p).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,H) (id : H → H) p) ![u,v] = _
  rw [mfderiv_id]
  change extDerivWithin (potentialLinear J) Set.univ p ![u,v] = _
  rw [extDerivWithin_univ]
  unfold extDeriv
  rw [(potentialLinear J).fderiv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul]
  change (1 / 2 : ℝ) * inner ℝ (J u) v - (1 / 2 : ℝ) * inner ℝ (J v) u = _
  have hs := hSk u v
  have hc : inner ℝ u (J v) = inner ℝ (J v) u := real_inner_comm _ _
  rw [hc] at hs
  linarith

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IH" => 𝓘(ℝ,H)

/-- Smoothness of the native pullback potential, using the actual chart
composition and its actual derivative, not an assumed smooth form. -/
theorem pullback_potential_smooth (J : H →L[ℝ] H) (f : M → H)
    (hf : ContMDiff IE IH ∞ f) : Form.IsSmooth (Form.pullback (E := E) (F := H) f (potential J)) := by
  intro p
  let c := chartAt E p
  let g : E → H := f ∘ c.symm
  have hg : ContDiffOn ℝ ∞ g c.target :=
    (hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := IE))).contDiffOn
  have hc : ContDiffOn ℝ ∞ (fun y => (potentialCovector J (g y)).comp (fderiv ℝ g y)) c.target :=
    ((potentialCovector J).contDiff.comp_contDiffOn hg).clm_comp
      (hg.fderiv_of_isOpen c.open_target (by simp))
  have hs : ContDiffOn ℝ ∞ (fun y => oneTensor (H := E) ((potentialCovector J (g y)).comp (fderiv ℝ g y))) c.target :=
    (oneTensor (H := E)).contDiff.comp_contDiffOn hc
  apply hs.congr
  intro y hy
  have hInv : ContMDiffAt IE IE ∞ c.symm y :=
    ((contMDiffOn_chart_symm (I := IE) (n := ∞)) y hy).contMDiffAt (c.open_target.mem_nhds hy)
  have hdf : MDifferentiableAt IE IH f (c.symm y) := hf.mdifferentiableAt (by simp)
  have hd := mfderiv_comp y hdf (hInv.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  apply ContinuousAlternatingMap.ext
  intro z
  change potentialCovector J (g y)
      ((mfderiv IE IH f (c.symm y)) ((mfderiv IE IE c.symm y) (z 0))) =
    potentialCovector J (g y) ((fderiv ℝ g y) (z 0))
  exact congrArg (potentialCovector J (g y)) (DFunLike.congr_fun hd (z 0)).symm

/-- The exterior pairing of the actual pullback is exactly the ambient
skew form evaluated on the two actual derivative images. -/
theorem pullback_potential_exterior (J : H →L[ℝ] H)
    (hSk : ∀ u v : H, inner ℝ (J u) v = -inner ℝ u (J v))
    (f : M → H) (hf : ContMDiff IE IH ∞ f) (p : M) (u v : E) :
    Form.eval₂ (Form.exteriorDerivative (Form.pullback (E := E) (F := H) f (potential J))) p u v =
      inner ℝ (J (mfderiv IE IH f p u)) (mfderiv IE IH f p v) := by
  rw [Form.eval₂,exteriorDerivative_pullback_real f hf _ (potential_smooth J) p]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply Eq.trans ?_ (potential_exterior J hSk (f p)
    (mfderiv IE IH f p u) (mfderiv IE IH f p v))
  apply congrArg ((potential J).exteriorDerivative (f p))
  funext i
  fin_cases i <;> rfl
end CannasHarness.Smooth.Ch11LinearContactPotential
