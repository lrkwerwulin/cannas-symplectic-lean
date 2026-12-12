import CannasHarness.Chapter30ActualCircleInvariantRelativeData

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

variable {G E : Type} {M F Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [CompactSpace G] [PreconnectedSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR
local notation "Alt2" => ((F×ℝ) [⋀^Fin 2]→L[ℝ] ℝ)

local instance (priority := 10) actualRawComparisonProductChart (δ : ℝ) :
    ChartedSpace (F×ℝ) (Z×nativeMomentInterval δ) :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)

/-- Original input plus the chosen smooth normalized invariant α.
Build the original actual smooth tube and its derived invariant
primitive with exact native exterior, zero fibre, horizontality
and buffered invariant pencil. No supplied tube, exactness, field,
off-zero nondegeneracy, or primitive covariance. -/
theorem raw_original_actual_circle_relative_pencil_data
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w) (μ : M → ℝ)
    (hμ : ContMDiff IE IR ∞ μ) (hProper : IsProperMap μ)
    (hInv : ∀ (g : G) (p : M), μ (ψ.action g p)=μ p)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E →L[ℝ] ℝ from mfderiv IE IR μ p) v =
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hαInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v) :
    ∃ (δ : ℝ) (hδ : 0<δ)
      (e : Diffeomorph IZ IE (Z × nativeMomentInterval δ) (nativeMomentBand μ hμ.continuous δ) ∞),
      let t₀ : nativeMomentInterval δ := ⟨0,show (0:ℝ)∈Ioo (-δ) δ from ⟨by linarith,hδ⟩⟩
      let f : Z×nativeMomentInterval δ→M := fun z => (e z : M)
      let Γ : Form (F×ℝ) (Z×nativeMomentInterval δ) 2 := Form.pullback f w.form
      let β : Form F Z 2 := Form.pullback i.inclusion w.form
      let σ := actualNativeCouplingForm (δ:=δ) β α
      let P := actualNativeFlatCircleRelativePrimitive (Γ-σ)
      (P.IsSmooth ∧ Form.exteriorDerivative P=Γ-σ ∧ (∀ z, P (z,t₀)=0) ∧
        (∀ (p : Z×nativeMomentInterval δ), Form.eval₁ P p (φ.fundamental (1:ℝ) p.1,0)=0)) ∧
      (∀ g : G,
        Form.pullback ((actualNativeCircleCylinderAction (δ:=δ) φ).action g) P=P ∧
        ∀ s : ℝ, Form.pullback ((actualNativeCircleCylinderAction (δ:=δ) φ).action g)
          (actualNativeCouplingAffine Γ σ s)=actualNativeCouplingAffine Γ σ s) ∧
      ∃ ε : ℝ, 0<ε ∧ ε<δ ∧ ∀ s∈Icc (-1:ℝ) 2, ∀ p : Z×nativeMomentInterval δ, |(p.2:ℝ)|<ε →
        actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine Γ σ s p) := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨δ,hδ,e,hM,hZ,hEq⟩ :=
    actual_original_free_circle_moment_smooth_tube ψ φ w μ hμ hProper hInv i hLevel hI hFree hHam
  let f : Z×nativeMomentInterval δ→M := fun z => (e z : M)
  have hf : ContMDiff IZ IE ∞ f := contMDiff_subtype_val.comp e.contMDiff
  let t₀ : nativeMomentInterval δ := ⟨0,show (0:ℝ)∈Ioo (-δ) δ from ⟨by linarith,hδ⟩⟩
  exact ⟨δ,hδ,e,actual_original_circle_invariant_relative_data ψ φ w hψ μ hμ i hLevel hI hFree hHam
    f hf hEq hM t₀ rfl hZ α hα hNorm hαInv⟩

#print axioms raw_original_actual_circle_relative_pencil_data
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
