import CannasHarness.CodexAIGCChapter23ClosedRegularFiber
import CannasHarness.CodexAIGCUnnumbered02CotangentNaturality
import CannasHarness.CodexAIGCUnnumbered18FlowForm

/-! Cannas da Silva §23.2 PDF150:b005–007 and 151:b001:
the radical of the literal regular-zero-level pullback is exactly the
infinitesimal orbit, under the actual tangent inclusion; its native
exterior derivative vanishes. No smooth quotient is asserted. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
open Set

namespace CannasHarness.Smooth.Ch23MomentImage
open Ch27RegularMomentKernel

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (ω₀ : SymplecticForm E M)
variable (μ : M → D →L[ℝ] ℝ)
local notation "Z" => {x : M // μ x = 0}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))

/-- The actual ambient form pulled back along the literal zero-level inclusion. -/
def zeroLevelPullback (h : IsMomentMap ψ ω₀ μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val)) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    Form Q Z 2 :=
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  Form.pullback (Subtype.val : Z → M) ω₀.form

/-- The pointwise radical condition, in the installed tangent fiber,
holds exactly for vectors whose actual ambient image is infinitesimally orbital. -/
theorem zeroLevelPullback_radical_iff_orbit (h : IsMomentMap ψ ω₀ μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    ∀ u : TangentSpace 𝓘(ℝ,Q) p,
      (∀ v : TangentSpace 𝓘(ℝ,Q) p, (zeroLevelPullback ψ ω₀ μ h hr).eval₂ p u v = 0) ↔
      mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) (Subtype.val : Z → M) p u ∈ (orbitLinear ψ p.val).range := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  intro u
  let L : Q →L[ℝ] E := mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) (Subtype.val : Z → M) p
  have ho : (orbitLinear ψ p.val).range = Linear.orthogonal (nativeBilin ω₀ p.val) L.range :=
    (moment_zero_tangent_orthocomplements ψ ω₀ μ h hr p).2
  have he (v : Q) : (zeroLevelPullback ψ ω₀ μ h hr).eval₂ p u v =
      nativeBilin ω₀ p.val (L u) (L v) := by
    rw [nativeBilin_apply]
    let W : E [⋀^Fin 2]→L[ℝ] ℝ := ω₀.form p.val
    have hh : L ∘ (![u,v] : Fin 2 → Q) = ![L u,L v] := by
      funext j
      fin_cases j <;> rfl
    exact congrArg W hh
  change (∀ v : Q, (zeroLevelPullback ψ ω₀ μ h hr).eval₂ p u v = 0) ↔
    L u ∈ (orbitLinear ψ p.val).range
  rw [ho, Linear.mem_orthogonal]
  constructor
  · rintro hu _ ⟨v,rfl⟩
    exact (he v).symm.trans (hu v)
  · intro hu v
    exact (he v).trans (hu (L v) ⟨v,rfl⟩)

/-- Native exterior derivative of the actual zero-level pullback vanishes. -/
theorem exteriorDerivative_zeroLevelPullback (h : IsMomentMap ψ ω₀ μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val)) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    (zeroLevelPullback ψ ω₀ μ h hr).exteriorDerivative = 0 := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
  funext p
  have hi := regularFiberInclusion_contMDiff (E := E) μ 0 h.smooth hr
  have hn := Ch02Cotangent.exteriorDerivative_pullback_real (Subtype.val : Z → M)
    hi ω₀.form ω₀.isSymplectic.1 p
  change (Form.pullback (E := Q) (Subtype.val : Z → M) ω₀.form).exteriorDerivative p = 0
  rw [hn, ch18_exteriorDerivative_eq_zero_of_closed ω₀.isSymplectic.2.1]
  ext V
  rfl

/-- Under actual tangent inclusion, the entire radical maps onto the
entire infinitesimal orbit, not merely into it. -/
theorem zeroLevelPullback_radical_image (h : IsMomentMap ψ ω₀ μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    (mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) (Subtype.val : Z → M) p) ''
      {u : TangentSpace 𝓘(ℝ,Q) p |
        ∀ v : TangentSpace 𝓘(ℝ,Q) p, (zeroLevelPullback ψ ω₀ μ h hr).eval₂ p u v = 0} =
      ((orbitLinear ψ p.val).range : Set E) := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (zeroLevelPullback_radical_iff_orbit ψ ω₀ μ h hr p u).mp hu
  · intro hx
    have hker := orbit_le_moment_kernel_at_zero ψ ω₀ μ h p.val p.property hx
    have hL := regularFiberInclusion_mfderiv_range μ 0 h.smooth hr p
    have hx' : x ∈ (mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) (Subtype.val : Z → M) p).range :=
      hL.symm ▸ hker
    obtain ⟨u,hu⟩ := hx'
    refine ⟨u,(zeroLevelPullback_radical_iff_orbit ψ ω₀ μ h hr p u).mpr ?_,hu⟩
    exact hu.symm ▸ hx

#print axioms zeroLevelPullback_radical_image
#print axioms zeroLevelPullback
#print axioms zeroLevelPullback_radical_iff_orbit
#print axioms exteriorDerivative_zeroLevelPullback
end CannasHarness.Smooth.Ch23MomentImage
