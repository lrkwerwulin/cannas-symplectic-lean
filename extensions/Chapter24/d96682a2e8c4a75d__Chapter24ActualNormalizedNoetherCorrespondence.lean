import CannasHarness.Chapter24ActualNoetherPotentialFiber

/-! The corrected genuine bijection for the §24.1 language, on a
connected phase space after fixing the potential's value at one point.
Both sides carry the same actual moment-preserving complete flows. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch24ActualNoetherFiber
open Ch21RealAction

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]

def PreservesMoment (A : RealActions E M) (μ : M → D →L[ℝ] ℝ) : Prop :=
  ∀ t x, μ (atTime A t x) = μ x

abbrev ActualNoetherSymmetries (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) :=
  {A : RealActions E M // PreservesMoment A μ ∧ ∃ f, InvariantPotential ψ w A f}

abbrev NormalizedCompletePotentials (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (p₀ : M) :=
  {f : M → ℝ // f p₀ = 0 ∧ ∃ A : RealActions E M, PreservesMoment A μ ∧ InvariantPotential ψ w A f}

variable (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
  (μ : M → D →L[ℝ] ℝ) (p₀ : M)

def potentialToActualSymmetry (f : NormalizedCompletePotentials ψ w μ p₀) :
    ActualNoetherSymmetries ψ w μ :=
  ⟨f.property.2.choose,f.property.2.choose_spec.1,f.val,f.property.2.choose_spec.2⟩

theorem actualSymmetry_spec_of_potential (f : NormalizedCompletePotentials ψ w μ p₀) :
    InvariantPotential ψ w (potentialToActualSymmetry ψ w μ p₀ f).val f.val :=
  f.property.2.choose_spec.2

variable [T2Space M] [PreconnectedSpace M]

theorem normalizedPotential_actualSymmetry_bijective :
    Function.Bijective (potentialToActualSymmetry ψ w μ p₀) := by
  constructor
  · intro f g h
    let A := (potentialToActualSymmetry ψ w μ p₀ f).val
    have he : A = (potentialToActualSymmetry ψ w μ p₀ g).val := congrArg Subtype.val h
    have hf := actualSymmetry_spec_of_potential ψ w μ p₀ f
    have hg : InvariantPotential ψ w A g.val :=
      he.symm ▸ actualSymmetry_spec_of_potential ψ w μ p₀ g
    apply Subtype.ext
    exact (nativeConnectedSymmetry_unique_normalized_potential hf p₀).unique
      ⟨hf,f.property.1⟩ ⟨hg,g.property.1⟩
  · intro A
    obtain ⟨f,hf,_⟩ := nativeConnectedSymmetry_unique_normalized_potential
      A.property.2.choose_spec p₀
    let P : NormalizedCompletePotentials ψ w μ p₀ :=
      ⟨f,hf.2,A.val,A.property.1,hf.1⟩
    refine ⟨P,Subtype.ext ?_⟩
    have h₁ := actualSymmetry_spec_of_potential ψ w μ p₀ P
    exact (sameNativeCompleteFlow_iff_locallyConstant h₁.1 hf.1.1 h₁.2.2 hf.1.2.2).mpr <|
      (IsLocallyConstant.iff_eventually_eq (f-f)).mpr <| fun _ =>
        Filter.Eventually.of_forall fun _ => by simp

def normalizedPotential_actualSymmetryEquiv :
    NormalizedCompletePotentials ψ w μ p₀ ≃ ActualNoetherSymmetries ψ w μ :=
  Equiv.ofBijective _ (normalizedPotential_actualSymmetry_bijective ψ w μ p₀)

theorem normalizedPotential_actualSymmetryEquiv_generates
    (f : NormalizedCompletePotentials ψ w μ p₀) :
    Generates w ((normalizedPotential_actualSymmetryEquiv ψ w μ p₀) f).val f.val :=
  (actualSymmetry_spec_of_potential ψ w μ p₀ f).2.2

#print axioms actualSymmetry_spec_of_potential
#print axioms normalizedPotential_actualSymmetry_bijective
#print axioms normalizedPotential_actualSymmetryEquiv_generates
end CannasHarness.Smooth.Ch24ActualNoetherFiber
