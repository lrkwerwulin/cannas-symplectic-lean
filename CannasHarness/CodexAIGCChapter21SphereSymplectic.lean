import CannasHarness.CodexAIGCChapter21SphereBundledArea
import CannasHarness.CodexAIGCUnnumbered25SmoothCurvature

/-! Cannas da Silva §21.4 PDF 137:b009, with the normalization in PDF 58:b002:
the genuine smooth round symplectic form on the native sphere.
No area integral or rotation invariance theorem is asserted. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff Topology
open Filter

namespace CannasHarness.Smooth.Ch21SphereRotation
open Ch18Pendulum Ch25Curvature

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨by simp⟩

private theorem alt_comp_at
    {a : Model → Ambient [⋀^Fin 2]→L[ℝ] ℝ} {l : Model → Model →L[ℝ] Ambient} {x : Model}
    (ha : ContDiffAt ℝ ∞ a x) (hl : ContDiffAt ℝ ∞ l x) :
    ContDiffAt ℝ ∞ (fun z ↦ (a z).compContinuousLinearMap (l z)) x := by
  let C := ContinuousAlternatingMap.toContinuousMultilinearMapCLM
    (𝕜 := ℝ) (E := Ambient) (F := ℝ) (ι := Fin 2) ℝ
  let T := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin 2 ↦ Model) (fun _ ↦ Ambient) ℝ
  let S : (Model [×2]→L[ℝ] ℝ) →L[ℝ] Model [⋀^Fin 2]→L[ℝ] ℝ :=
    (2 : ℝ)⁻¹ • alternatizationTwoCLM
  have hT : ContDiff ℝ ∞ T := ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (ι := Fin 2)
    (E := fun _ ↦ Model →L[ℝ] Ambient)
    (F := ((Ambient [×2]→L[ℝ] ℝ) →L[ℝ] (Model [×2]→L[ℝ] ℝ))) T
  have h := S.contDiff.contDiffAt.comp x <|
    (hT.contDiffAt.comp x (contDiffAt_pi.mpr (fun _ : Fin 2 ↦ hl))).clm_apply
      (C.contDiff.contDiffAt.comp x ha)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)
  intro z
  let b := (a z).compContinuousLinearMap (l z)
  change b = (2 : ℝ)⁻¹ • alternatizationTwoCLM b.toContinuousMultilinearMap
  rw [alternatizationTwoCLM_of_alternating, smul_smul]
  norm_num

private theorem ambientRound_contDiff :
    ContDiff ℝ ∞ (fun x : Ambient ↦ (show Ambient [⋀^Fin 2]→L[ℝ] ℝ from ambientRoundArea x)) := by
  unfold ambientRoundArea
  fun_prop

theorem sphereRoundForm_smooth : sphereRoundForm.IsSmooth := by
  intro p z hz
  let e := chartAt Model p
  let i : Sphere → Ambient := (↑)
  let g := i ∘ e.symm
  have hi : ContMDiff (𝓡 2) 𝓘(ℝ, Ambient) ∞ i := contMDiff_coe_sphere
  have he (u : Model) (hu : u ∈ e.target) :
      ContMDiffAt 𝓘(ℝ, Model) (𝓡 2) ∞ e.symm u :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) p) hu
  have hg : ContDiffAt ℝ ∞ g z := (hi.contMDiffAt.comp z (he z hz)).contDiffAt
  have h := alt_comp_at (ambientRound_contDiff.contDiffAt.comp z hg) (hg.fderiv_right (by simp))
  apply (h.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [e.open_target.mem_nhds hz] with u hu
  let A : Ambient [⋀^Fin 2]→L[ℝ] ℝ := ambientRoundArea (g u)
  let L : Model →L[ℝ] Model := mfderiv 𝓘(ℝ, Model) (𝓡 2) e.symm u
  let K : Model →L[ℝ] Ambient := mfderiv (𝓡 2) 𝓘(ℝ, Ambient) i (e.symm u)
  have hD : fderiv ℝ g u = K.comp L := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp u (hi.mdifferentiableAt (by simp)) ((he u hu).mdifferentiableAt (by simp))
  change (A.compContinuousLinearMap K).compContinuousLinearMap L =
    A.compContinuousLinearMap (fderiv ℝ g u)
  rw [hD]
  ext v
  rfl

/-- Outward unit round area, now as a full native symplectic form. -/
def sphereRoundSymplectic : SymplecticForm Model Sphere :=
  ⟨sphereRoundForm, sphereRoundForm_smooth, sphereRoundForm_closed, sphereRoundForm_nondegenerate⟩

theorem height_contMDiff : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ height :=
  ((EuclideanSpace.proj 2 : Ambient →L[ℝ] ℝ).contDiff.contMDiff).comp contMDiff_coe_sphere

theorem sphereRoundSymplectic_height (x : Sphere) (v : TangentSpace (𝓡 2) x) :
    sphereRoundSymplectic.form.eval₂ x (axialGenerator x) v =
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) height x v :=
  sphereRoundForm_axialGenerator x v

private def realRotation (p : ℝ × Sphere) : Sphere := rotationOrbit p.2 p.1

private theorem realRotation_smooth :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ realRotation := by
  have h := rotate_contMDiff.comp
    ((contMDiff_circleExp (m := ∞)).prodMap (contMDiff_id (I := 𝓡 2)))
  unfold realRotation
  simpa only [Function.comp_def, Prod.map, id_eq, rotate_exp] using h

theorem axialGenerator_smooth : ContMDiff (𝓡 2) ((𝓡 2).tangent) ∞
    (fun x ↦ (⟨x, axialGenerator x⟩ : TangentBundle (𝓡 2) Sphere)) := by
  let I := 𝓘(ℝ, ℝ)
  let J := 𝓡 2
  let K := (equivTangentBundleProd I ℝ J Sphere).symm
  let B : Sphere → TangentBundle I ℝ × TangentBundle J Sphere := fun x ↦
    (⟨0, (1 : ℝ)⟩, ⟨x, 0⟩)
  have hb : ContMDiff J (I.tangent.prod J.tangent) ∞ B :=
    contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℝ (TangentSpace J : Sphere → Type))
  have hk : ContMDiff (I.tangent.prod J.tangent) ((I.prod J).tangent) ∞ K :=
    contMDiff_equivTangentBundleProd_symm
  have hd := (realRotation_smooth.contMDiff_tangentMap (m := ∞) (by simp)).comp (hk.comp hb)
  refine hd.congr ?_
  intro x
  let j : ℝ → ℝ × Sphere := fun t ↦ (t,x)
  have hj : ContMDiff I (I.prod J) ∞ j :=
    contMDiff_id.prodMk contMDiff_const
  have he := mfderiv_comp (0 : ℝ) (realRotation_smooth.mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp))
  rw [mfderiv_prod_left] at he
  have hv := congrArg (fun L : ℝ →L[ℝ] Model ↦ L (1 : ℝ)) he
  symm
  change (tangentMap (I.prod J) J realRotation (⟨(0,x), ((1 : ℝ),0)⟩)) = _
  change (⟨rotationOrbit x 0,
    mfderiv (I.prod J) J realRotation (0,x) ((1 : ℝ),0)⟩ : TangentBundle J Sphere) = _
  have hp := rotationOrbit_zero x
  have hf : axialGenerator x = mfderiv (I.prod J) J realRotation (0,x) ((1 : ℝ),0) := hv
  calc
    _ = (⟨rotationOrbit x 0, axialGenerator x⟩ : TangentBundle J Sphere) :=
      congrArg (fun v : Model ↦ (⟨rotationOrbit x 0, v⟩ : TangentBundle J Sphere)) hf.symm
    _ = _ := congrArg (fun q : Sphere ↦ (⟨q, axialGenerator x⟩ : TangentBundle J Sphere)) hp

def axialSmoothVectorField : SmoothVectorField Model Sphere :=
  ⟨axialGenerator, axialGenerator_smooth⟩

theorem axialGenerator_isHamiltonian :
    IsHamiltonianVectorField sphereRoundSymplectic height axialSmoothVectorField :=
  ⟨height_contMDiff, sphereRoundSymplectic_height⟩

#print axioms axialGenerator_smooth
#print axioms axialGenerator_isHamiltonian

#print axioms sphereRoundForm_smooth
#print axioms sphereRoundSymplectic
#print axioms height_contMDiff
#print axioms sphereRoundSymplectic_height
end CannasHarness.Smooth.Ch21SphereRotation
