import CannasHarness.Chapter27ActualTangentGeneratorKernel
import CannasHarness.Chapter27ActualLocalPullbackSmooth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Topology Matrix
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27ActualMomentCoordinates
open Ch27MorseGenerator Ch27ActualPullback
variable {D G E M : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- A genuine smooth partial coordinate homeomorphism in both directions
is a native partial diffeomorphism; no inverse derivative is supplied. --/
theorem nativePartialChart_mDifferentiable (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target) :
    e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) :=
  ⟨he.mdifferentiableOn (by simp),hi.mdifferentiableOn (by simp)⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- DIFFERENTIATING the actual all-group equivariance of an original
native action constructs the exact coordinate fundamental field. --/
theorem actual_forward_fundamental (ψ : SmoothAction D G E M)
    (R : G →* (E ≃L[ℝ] E))
    (hR : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E →L[ℝ] E) ∞ (fun g => (R g).toContinuousLinearMap))
    (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source)
    (hEq : ∀ (g : G) (q : M), q ∈ e.source → e (ψ.action g q) = R g (e q))
    (X : D) (y : E) (hy : y ∈ e.target) :
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e (e.symm y))
      (ψ.fundamental X (e.symm y)) = nativeLinearGenerator R X y := by
  let q := e.symm y
  let O : G → M := fun g => ψ.action g q
  let B : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q
  let T : D →L[ℝ] E := mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) O 1
  have hq : q ∈ e.source := e.map_target hy
  have hO : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ O :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hpt : O 1 = q := ψ.one q
  have hE : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e q :=
    ((he q hq).contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hEO : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e (O 1) := by
    simpa only [hpt] using hE
  have hraw := mfderiv_comp (1 : G) hEO (hO.mdifferentiableAt (by simp))
  have hpoint : (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e (O 1)) = B :=
    congrArg (fun z : M => (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e z)) hpt
  have hchain : (show D →L[ℝ] E from
      mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (e ∘ O) 1) = B.comp T :=
    hraw.trans (congrArg (fun L : E →L[ℝ] E => L.comp T) hpoint)
  have hfun : e ∘ O = (fun g : G => R g y) := by
    funext g
    exact (hEq g q hq).trans (congrArg (R g) (e.right_inv hy))
  have hdiff := congrArg (fun F : G → E =>
    (show D →L[ℝ] E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) F 1)) hfun
  change B (T X) = nativeLinearGenerator R X y
  exact (congrArg (fun L : D →L[ℝ] E => L X) hchain).symm.trans
    ((congrArg (fun L : D →L[ℝ] E => L X) hdiff).trans
      (nativeLinearAction_fundamental R hR X y))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual inverse-chart derivative sends the CONSTRUCTED native
linear generator field back to the ORIGINAL fundamental field. --/
theorem actual_inverse_fundamental (ψ : SmoothAction D G E M)
    (R : G →* (E ≃L[ℝ] E))
    (hR : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E →L[ℝ] E) ∞ (fun g => (R g).toContinuousLinearMap))
    (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target)
    (hEq : ∀ (g : G) (q : M), q ∈ e.source → e (ψ.action g q) = R g (e q))
    (X : D) (y : E) (hy : y ∈ e.target) :
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y)
      (nativeLinearGenerator R X y) = ψ.fundamental X (e.symm y) := by
  have hMD := nativePartialChart_mDifferentiable e he hi
  have hq : e.symm y ∈ e.source := e.map_target hy
  apply hMD.mfderiv_injective hq
  have hInv := hMD.comp_symm_deriv hy
  have hpoint := congrArg (fun L : E →L[ℝ] E => L (nativeLinearGenerator R X y)) hInv
  exact hpoint.trans (actual_forward_fundamental ψ R hR e he hEq X y hy).symm

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Exact finite-vector evaluation of the original inverse pullback. --/
theorem actual_inverse_pullback_eval (A : Form E M 2)
    (e : OpenPartialHomeomorph M E) (y u v : E) :
    (Form.pullback (E := E) (M := E) (F := E) (N := M) e.symm A y) ![u,v] =
      (show E [⋀^Fin 2]→L[ℝ] ℝ from A (e.symm y))
        ![(show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y) u,
          (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y) v] := by
  change (show E [⋀^Fin 2]→L[ℝ] ℝ from A (e.symm y))
    (fun i => (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y) (![u,v] i)) = _
  apply congrArg (show E [⋀^Fin 2]→L[ℝ] ℝ from A (e.symm y))
  funext i
  fin_cases i <;> rfl

/-- The ACTUAL inverse-chart pullback of the original symplectic form is
nondegenerate. Both surjectivity and injectivity come from the true
partial-diffeomorphism derivatives; neither is an assumption. -/
theorem actual_inverse_pullback_nondegenerate [FiniteDimensional ℝ E]
    (w : SymplecticForm E M) (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target)
    (y : E) (hy : y ∈ e.target) (u : E)
    (hu : ∀ v : E, (Form.pullback (E := E) e.symm w.form y) ![u,v] = 0) : u = 0 := by
  have hMD := nativePartialChart_mDifferentiable e he hi
  let C : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  have hz : C u = 0 := by
    apply w.isSymplectic.2.2 (e.symm y) (C u)
    intro v
    obtain ⟨z,hz⟩ := hMD.symm.mfderiv_surjective hy v
    have hv := hu z
    have hv' : w.form (e.symm y) ![C u,C z] = 0 :=
      (actual_inverse_pullback_eval w.form e y u z).symm.trans hv
    exact (congrArg (fun v : E => (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (e.symm y)) ![C u,v]) hz).symm.trans hv'
  exact (hMD.symm.mfderiv_injective hy) (hz.trans C.map_zero.symm)

/-- The local model moment equation is DERIVED from the ORIGINAL native
IsMomentMap, true chart equivariance, and actual inverse-chart chain rule.
No local differential/Hessian/field identity is assumed. -/
theorem actual_model_moment_differential [FiniteDimensional ℝ E]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ w μ)
    (R : G →* (E ≃L[ℝ] E))
    (hR : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E →L[ℝ] E) ∞ (fun g => (R g).toContinuousLinearMap))
    (e : OpenPartialHomeomorph M E)
    (he : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target)
    (hEq : ∀ (g : G) (q : M), q ∈ e.source → e (ψ.action g q) = R g (e q))
    (X : D) (y : E) (hy : y ∈ e.target) (v : E) :
    fderiv ℝ (fun z => μ (e.symm z) X) y v =
      (Form.pullback (E := E) e.symm w.form y) ![nativeLinearGenerator R X y,v] := by
  let C : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  have hHi := ((hi y hy).contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun q : M => μ q X) :=
    hμ.smooth.clm_apply contMDiff_const
  let dH : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M => μ q X) (e.symm y)
  have hnative := (hH.mdifferentiableAt (x := e.symm y) (by simp)).hasMFDerivAt.comp y hHi.hasMFDerivAt
  have hreal : HasFDerivAt (fun z => μ (e.symm z) X) (dH.comp C) y := by
    convert! hnative.hasFDerivAt using 0
  have hd := hreal.fderiv
  have hv : fderiv ℝ (fun z => μ (e.symm z) X) y v = dH (C v) :=
    congrArg (fun L : E →L[ℝ] ℝ => L v) hd
  have hham : dH (C v) = Form.eval₂ w.form (e.symm y) (ψ.fundamental X (e.symm y)) (C v) :=
    hμ.hamiltonian X (e.symm y) (C v)
  have hfield : (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (e.symm y)) ![ψ.fundamental X (e.symm y),C v] =
      (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (e.symm y)) ![C (nativeLinearGenerator R X y),C v] :=
    congrArg (fun a : E => (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (e.symm y)) ![a,C v])
      (actual_inverse_fundamental ψ R hR e he hi hEq X y hy).symm
  exact hv.trans (hham.trans (hfield.trans
    (actual_inverse_pullback_eval w.form e y (nativeLinearGenerator R X y) v).symm))

#print axioms nativePartialChart_mDifferentiable
#print axioms actual_forward_fundamental
#print axioms actual_inverse_fundamental
#print axioms actual_inverse_pullback_eval
#print axioms actual_inverse_pullback_nondegenerate
#print axioms actual_model_moment_differential
end CannasHarness.Smooth.Ch27ActualMomentCoordinates
