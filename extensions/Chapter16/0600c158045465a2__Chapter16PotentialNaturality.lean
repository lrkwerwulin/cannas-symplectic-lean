import CannasHarness.Chapter16NativeExteriorNaturality
import CannasHarness.CodexAIGCKahler

/-!
# Actual potential-form pullback for a complex-linear smooth map

Native tangent/chart derivatives, dᶜρ=-dρ∘J, and (1/4) d dᶜρ are the
unchanged historical operators. Smoothness of dᶜρ is proved here from
actual chart coefficients, rather than supplied as a premise.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch16PotentialNaturality
variable {E M F N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- Genuine chart coefficient of dᶜρ, with its actual coordinate derivative. -/
theorem dComplex_inChart (J : AlmostComplexStructure E M) (ρ : M → ℝ)
    (hρ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ρ) (p : M) (y : E)
    (hy : y ∈ (chartAt E p).target) :
    Form.inChart (dComplex J ρ) p y =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (-(fderiv ℝ (ρ ∘ (chartAt E p).symm) y).comp
          (TangentEndomorphism.inChart J.endomorphism p y)) := by
  let e := chartAt E p
  let q := e.symm y
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q
  let S : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm y
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) y hy).contMDiffAt (e.open_target.mem_nhds hy)
  have hDρ : fderiv ℝ (ρ ∘ e.symm) y =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ρ q).comp S := by
    exact (mfderiv_eq_fderiv (𝕜 := ℝ) (f := ρ ∘ e.symm) (x := y)).symm.trans
      (mfderiv_comp y (hρ.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)))
  have h0 := (mdifferentiable_chart (I := 𝓘(ℝ,E)) p).symm_comp_deriv (e.map_target hy)
  let Sf : E → E →L[ℝ] E := fun z => mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm z
  have h1 : Sf (e q) = S := congrArg Sf (e.right_inv hy)
  have hInv : S.comp D = ContinuousLinearMap.id ℝ E :=
    (congrArg (fun L : E →L[ℝ] E => L.comp D) h1).symm.trans h0
  have hSD (v : E) : S (D v) = v := DFunLike.congr_fun hInv v
  rw [hDρ]
  ext v
  change -(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ρ q) (J.endomorphism q (S (v 0))) =
    -(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ρ q) (S (D (J.endomorphism q (S (v 0)))))
  rw [hSD]

/-- dᶜ of an actual smooth real function is an actual smooth one-form. -/
theorem dComplex_isSmooth (J : AlmostComplexStructure E M) (ρ : M → ℝ)
    (hρ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ρ) : (dComplex J ρ).IsSmooth := by
  intro p y hy
  let e := chartAt E p
  let A : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) y hy).contMDiffAt (e.open_target.mem_nhds hy)
  have hC : ContDiffAt ℝ ∞ (ρ ∘ e.symm) y := (hρ.contMDiffAt.comp y he).contDiffAt
  have hD := hC.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have hJ := (J.smooth p y hy).contDiffAt (e.open_target.mem_nhds hy)
  have hA := A.contDiff.contDiffAt.comp y ((hD.clm_comp hJ).neg)
  have heq : Form.inChart (dComplex J ρ) p =ᶠ[𝓝 y]
      (fun z => A (-(fderiv ℝ (ρ ∘ e.symm) z).comp
        (TangentEndomorphism.inChart J.endomorphism p z))) :=
    eventuallyEq_of_mem (e.open_target.mem_nhds hy) (fun z hz => dComplex_inChart J ρ hρ p z hz)
  exact (hA.congr_of_eventuallyEq heq).contDiffWithinAt

/-- A genuine complex-linear smooth map commutes with the actual dᶜ. -/
theorem dComplex_pullback (J : AlmostComplexStructure E M) (K : AlmostComplexStructure F N)
    (i : N → M) (hi : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)
    (hJ : ∀ (p : N) (v : TangentSpace 𝓘(ℝ,F) p),
      mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p (K.endomorphism p v) =
        J.endomorphism (i p) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p v))
    (ρ : M → ℝ) (hρ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ρ) :
    dComplex K (ρ ∘ i) = Form.pullback i (dComplex J ρ) := by
  funext p
  have hd := mfderiv_comp p (hρ.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  ext v
  change -(mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) (ρ ∘ i) p) (K.endomorphism p (v 0)) =
    -(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ρ (i p))
      (J.endomorphism (i p) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p (v 0)))
  rw [hd]
  exact congrArg (fun u => -(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ρ (i p)) u) (hJ p (v 0))

/-- The actual potential form, not a supplied Levi/pullback identity. -/
theorem potentialForm_pullback (J : AlmostComplexStructure E M) (K : AlmostComplexStructure F N)
    (i : N → M) (hi : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)
    (hJ : ∀ (p : N) (v : TangentSpace 𝓘(ℝ,F) p),
      mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p (K.endomorphism p v) =
        J.endomorphism (i p) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i p v))
    (ρ : M → ℝ) (hρ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ρ) :
    potentialForm K (ρ ∘ i) = Form.pullback i (potentialForm J ρ) := by
  unfold potentialForm
  rw [dComplex_pullback J K i hi hJ ρ hρ]
  funext p
  have hnat := Ch16NativeExteriorNaturality.exteriorDerivative_pullback_real i hi
    (dComplex J ρ) (dComplex_isSmooth J ρ hρ) p
  change (1/4 : ℝ) • Form.exteriorDerivative (Form.pullback i (dComplex J ρ)) p = _
  rw [hnat]
  ext v
  rfl

#print axioms dComplex_inChart
#print axioms dComplex_isSmooth
#print axioms dComplex_pullback
#print axioms potentialForm_pullback
end CannasHarness.Smooth.Ch16PotentialNaturality
