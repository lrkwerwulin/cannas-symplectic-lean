import CannasHarness.Chapter30ActualCircleCouplingUniformPencil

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
Construct both actual forms over an original actual smooth tube,
their smooth closed horizontal relative difference, and one whole
positive-width band of genuine nondegeneracy for every buffered
pencil time. No supplied tube, derivative, curvature, or strip. -/
theorem raw_original_actual_coupling_horizontal_and_common_nondegenerate_strip
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M → ℝ)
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
      let η := Γ-σ
      (η.IsSmooth ∧ η.IsClosed ∧
        (∀ (p : Z×nativeMomentInterval δ) (v : F×ℝ), Form.eval₂ η p (φ.fundamental (1:ℝ) p.1,0) v=0) ∧
        ∀ (z : Z) (u v : F), Form.eval₂ η (z,t₀) (u,0) (v,0)=0) ∧
      ∃ ε : ℝ, 0<ε ∧ ε<δ ∧ ∀ s∈Icc (-1:ℝ) 2, ∀ p : Z×nativeMomentInterval δ, |(p.2:ℝ)|<ε →
        actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine Γ σ s p) := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨δ,hδ,e,hM,hZ,hEq⟩ :=
    actual_original_free_circle_moment_smooth_tube ψ φ w μ hμ hProper hInv i hLevel hI hFree hHam
  let f : Z×nativeMomentInterval δ→M := fun z => (e z : M)
  have hf : ContMDiff IZ IE ∞ f := contMDiff_subtype_val.comp e.contMDiff
  let t₀ : nativeMomentInterval δ := ⟨0,show (0:ℝ)∈Ioo (-δ) δ from ⟨by linarith,hδ⟩⟩
  refine ⟨δ,hδ,e,?_,?_⟩
  · exact actual_original_tube_coupling_difference ψ φ w μ hμ i hLevel hI hFree hHam
      f hf hEq hM t₀ rfl hZ α hα hNorm hαInv
  · exact actual_original_circle_coupling_uniform_nondegenerate_pencil ψ φ w μ hμ i hLevel hI hFree hHam
      f hf hM t₀ rfl hZ α hα hNorm

#print axioms raw_original_actual_coupling_horizontal_and_common_nondegenerate_strip
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
