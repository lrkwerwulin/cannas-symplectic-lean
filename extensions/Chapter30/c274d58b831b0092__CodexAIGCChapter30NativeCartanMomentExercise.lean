import CannasHarness.CodexAIGCChapter30NativeCartanMomentTensor

/-! The genuine independent statement of Homework 23(3), with the
textbook's positive moment-map sign and actual symplectic forms. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 5
set_option maxHeartbeats 1800000

noncomputable section
open scoped Manifold ContDiff TensorProduct Polynomial
open ContinuousAlternatingMap CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeExteriorDerivative_zero_of_closed {k : ℕ} (α : Form E M k) (h : α.IsClosed) :
    α.exteriorDerivative = 0 := by
  funext p
  let c := chartAt E p
  change (extDerivWithin (Form.inChart α p) c.target (c p)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c p) = 0
  rw [h p (c p) (c.map_source (mem_chart_source E p))]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

variable {a : NativeCircleAction E M}

/-- The actual invariant zero-form specified by a smooth invariant function. -/
def nativeMomentInvariantZero (μ : M → ℝ) (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (hI : ∀ g p, μ (a.act g p) = μ p) : nativeInvariantSmoothForms a 0 :=
  ⟨nativeFunctionForm (E := E) μ, nativeFunctionForm_isSmooth μ hs,
    (nativeFunctionForm_invariant_iff a μ).mpr hI⟩

/-- Membership and closedness of ω⊗1+μ⊗X are expressed on the actual
Cartan tensor, without positing the invariance of μ. -/
def NativeEquivariantlyClosedHamiltonian (ω₂ : nativeInvariantSmoothForms a 2)
    (μ : M → ℝ) (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) : Prop :=
  ∃ hI : ∀ g p, μ (a.act g p) = μ p,
    nativeBookCartanD (a := a) (nativeEquivariantSymplecticTensor ω₂
      (nativeMomentInvariantZero (a := a) μ hs hI)) = 0

/-- The precise assertion, already for any closed invariant smooth
two-form. No free action, quotient, or principal connection is used. -/
theorem nativeEquivariantlyClosedHamiltonian_iff_moment (ω₂ : nativeInvariantSmoothForms a 2)
    (hω : ω₂.val.IsClosed) (μ : M → ℝ) (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) :
    NativeEquivariantlyClosedHamiltonian ω₂ μ hs ↔ NativeCircleMomentMap a ω₂.val μ := by
  have hD := nativeExteriorDerivative_zero_of_closed ω₂.val hω
  constructor
  · rintro ⟨hI,hc⟩
    exact ⟨(nativeEquivariantSymplecticTensor_closed_iff ω₂
      (nativeMomentInvariantZero (a := a) μ hs hI) hD).mp hc,hI⟩
  · rintro ⟨hd,hI⟩
    exact ⟨hI,(nativeEquivariantSymplecticTensor_closed_iff ω₂
      (nativeMomentInvariantZero (a := a) μ hs hI) hD).mpr hd⟩

/-- Equivalent version with no invariance hypothesis on the function,
using invariance deduced from its Hamiltonian equation. -/
theorem nativeEquivariantlyClosedHamiltonian_iff_positiveEquation
    (ω₂ : nativeInvariantSmoothForms a 2) (hω : ω₂.val.IsClosed)
    (μ : M → ℝ) (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) :
    NativeEquivariantlyClosedHamiltonian ω₂ μ hs ↔ NativeCircleHamiltonianEquation a ω₂.val μ :=
  (nativeEquivariantlyClosedHamiltonian_iff_moment ω₂ hω μ hs).trans
    (nativeCircleMomentMap_iff_equation a ω₂.val μ hs)

variable [FiniteDimensional ℝ E]

/-- Cannas Homework 23(3), for the actual invariant symplectic form of
the given native smooth symplectic circle action (Definition 22.1). -/
theorem nativeSymplecticCircle_CartanClosed_iff_moment (ω₀ : SymplecticForm E M)
    (hω : a.Invariant ω₀.form) (μ : M → ℝ) (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) :
    NativeEquivariantlyClosedHamiltonian (a := a) ⟨ω₀.form,ω₀.isSymplectic.1,hω⟩ μ hs ↔
      NativeCircleMomentMap a ω₀.form μ :=
  nativeEquivariantlyClosedHamiltonian_iff_moment _ ω₀.isSymplectic.2.1 μ hs

end CannasHarness.Smooth.Ch30CartanPrincipal
