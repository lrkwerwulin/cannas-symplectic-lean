import CannasHarness.Chapter18SmoothHamiltonianSection
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue

/-! Exact original Cannas Theorem18.9: Poisson commutation iff constancy
along actual native integral curves on all closed time intervals.
The converse constructs a real local curve, not a supplied flow. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18FirstIntegralComplete
open Ch18SmoothHamiltonianSection
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Original inverse-contraction identity evaluated on the ACTUAL
Hamiltonian vector of H, with exactly the printed Poisson sign. -/
theorem mfderiv_eq_poisson (w : SymplecticForm E M) (f H : M → ℝ) (p : M) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p (hamiltonianVector w H p) = poissonBracket w f H p := by
  let d := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p
  let a := ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) d
  have h := congrArg (fun A : E [⋀^Fin 1]→L[ℝ] ℝ => A ![hamiltonianVector w H p])
    ((contractionEquiv w p).apply_symm_apply a)
  exact h.symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Actual scalar derivative within the original closed interval,
including endpoint semantics from the native integral-curve predicate. -/
theorem scalar_integralCurve_derivativeWithin (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (v : (p : M) → TangentSpace 𝓘(ℝ,E) p) (gamma : ℝ → M) {S : Set ℝ}
    (hgamma : IsMIntegralCurveOn (I := 𝓘(ℝ,E)) gamma v S) (t : ℝ) (ht : t ∈ S) :
    HasDerivWithinAt (f ∘ gamma)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (gamma t) (v (gamma t))) S t := by
  have hraw := (hf.mdifferentiableAt (x := gamma t) (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t
    (hgamma t ht)
  let d : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (gamma t)
  let w : E := v (gamma t)
  let L : ℝ →L[ℝ] ℝ := d.comp ((1 : ℝ →L[ℝ] ℝ).smulRight w)
  have hF : HasFDerivWithinAt (f ∘ gamma) L S t := hraw.hasFDerivWithinAt
  have hL : L 1 = d w := by
    change d ((1 : ℝ) • w) = d w
    rw [one_smul]
  exact hL ▸ hF.hasDerivWithinAt

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Actual scalar derivative along a true local integral curve. -/
theorem scalar_integralCurve_derivativeAt (f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f)
    (v : (p : M) → TangentSpace 𝓘(ℝ,E) p) (gamma : ℝ → M) (t : ℝ)
    (hgamma : IsMIntegralCurveAt (I := 𝓘(ℝ,E)) gamma v t) :
    HasDerivAt (f ∘ gamma)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (gamma t) (v (gamma t))) t := by
  have hraw := (hf.mdifferentiableAt (x := gamma t) (by simp)).hasMFDerivAt.comp t hgamma.hasMFDerivAt
  let d : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f (gamma t)
  let w : E := v (gamma t)
  let L : ℝ →L[ℝ] ℝ := d.comp ((1 : ℝ →L[ℝ] ℝ).smulRight w)
  have hF : HasFDerivAt (f ∘ gamma) L t := hraw.hasFDerivAt
  have hL : L 1 = d w := by
    change d ((1 : ℝ) • w) = d w
    rw [one_smul]
  exact hL ▸ hF.hasDerivAt

/-- Mean value theorem on the TRUE closed time interval proves the
entire forward implication, without a completeness/global-flow premise. -/
theorem poisson_zero_const_on_integral_curve (w : SymplecticForm E M) (H f : M → ℝ)
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (hB : poissonBracket w f H = 0)
    (gamma : ℝ → M) (a b : ℝ)
    (hgamma : IsMIntegralCurveOn (I := 𝓘(ℝ,E)) gamma (hamiltonianVector w H) (Icc a b))
    (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) : f (gamma s) = f (gamma t) := by
  have hd (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt (f ∘ gamma) 0 (Icc a b) u := by
    have h := scalar_integralCurve_derivativeWithin f hf (hamiltonianVector w H) gamma hgamma u hu
    rw [mfderiv_eq_poisson,congrFun hB (gamma u)] at h
    exact h
  have hAnchor (u : ℝ) (hu : u ∈ Icc a b) : f (gamma u) = f (gamma a) := by
    have hn := norm_image_sub_le_of_norm_deriv_le_segment' hd (fun _ _ => norm_zero.le) u hu
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul,Function.comp_apply] using hn))
  exact (hAnchor s hs).trans (hAnchor t ht).symm

/-- Every original smooth Hamiltonian has an ACTUAL local native integral
curve through each point, by the proved smooth tangent section and native
Picard--Lindelof. This is a conclusion, not an input to Theorem18.9. -/
theorem exists_actual_local_hamiltonian_curve (w : SymplecticForm E M) (H : M → ℝ)
    (hH : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ H) (p : M) :
    ∃ gamma : ℝ → M, gamma 0 = p ∧
      IsMIntegralCurveAt (I := 𝓘(ℝ,E)) gamma (hamiltonianVector w H) 0 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : IsManifold 𝓘(ℝ,E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  exact exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (I := 𝓘(ℝ,E)) (v := hamiltonianVector w H)
    (0 : ℝ) ((hamiltonianVector_section_smooth w H hH).contMDiffAt.of_le (by simp))

/-- Full literal original Theorem18.9, both directions, including actual
local existence for the converse. No smooth-field, curve, completeness,
flow, sign or derivative identity is supplied as an extra premise. -/
theorem theorem18_9 (w : SymplecticForm E M) (H f : M → ℝ) :
    integralOfMotionStatement w H f := by
  intro hH hf
  constructor
  · intro hB gamma a b hgamma s hs t ht
    exact poisson_zero_const_on_integral_curve w H f hf hB gamma a b hgamma s hs t ht
  · intro hConst
    funext p
    obtain ⟨gamma,hp,hgamma⟩ := exists_actual_local_hamiltonian_curve w H hH p
    obtain ⟨S,hS,hOn⟩ := isMIntegralCurveAt_iff.mp hgamma
    obtain ⟨a,b,h0,hIcc,hSub⟩ := exists_Icc_mem_subset_of_mem_nhds hS
    have hCurve := hOn.mono hSub
    have hNear : (f ∘ gamma) =ᶠ[𝓝 0] (fun _ : ℝ => f (gamma 0)) := by
      filter_upwards [hIcc] with t ht
      exact hConst gamma a b hCurve t ht 0 h0
    have hZero : deriv (f ∘ gamma) 0 = 0 := by
      simpa only [deriv_const] using hNear.deriv_eq
    have hDer := scalar_integralCurve_derivativeAt f hf (hamiltonianVector w H) gamma 0 hgamma
    have hVal := hDer.deriv.symm.trans hZero
    have hP : poissonBracket w f H (gamma 0) = 0 := (mfderiv_eq_poisson w f H (gamma 0)).symm.trans hVal
    exact (congrArg (poissonBracket w f H) hp).symm.trans hP

#print axioms mfderiv_eq_poisson
#print axioms poisson_zero_const_on_integral_curve
#print axioms exists_actual_local_hamiltonian_curve
#print axioms theorem18_9
end CannasHarness.Smooth.Ch18FirstIntegralComplete
