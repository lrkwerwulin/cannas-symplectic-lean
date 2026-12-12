import CannasHarness.Chapter30ActualMomentZeroPencil

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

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
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => ModelWithCorners.prod 𝓘(ℝ,F) IR

/-- Start from the original free circle moment data, without
a tube or normal derivative. Audit its true whole-band pulled
Hamiltonian and the literal signed coupling pencil on the original
zero slice for every real affine parameter. -/
theorem raw_original_actual_moment_tube_Hamiltonian_and_zero_pencil
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (hμ : ContMDiff IE IR ∞ μ) (hProper : IsProperMap μ)
    (hInv : ∀ (g : G) (p : M), μ (ψ.action g p)=μ p)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E →L[ℝ] ℝ from mfderiv IE IR μ p) v =
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (α : Form F Z 1) (hα : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1) :
    ∃ (δ : ℝ) (hδ : 0<δ)
      (e : Diffeomorph IZ IE (Z × nativeMomentInterval δ) (nativeMomentBand μ hμ.continuous δ) ∞),
      let t₀ : nativeMomentInterval δ := ⟨0,show (0:ℝ)∈Ioo (-δ) δ from ⟨by linarith,hδ⟩⟩
      let f : Z × nativeMomentInterval δ → M := fun z => (e z : M)
      let T (z : Z×nativeMomentInterval δ) : (F×ℝ)→L[ℝ] E := mfderiv IZ IE f z
      (∀ z v, Form.eval₂ w.form (f z) (T z (φ.fundamental (1:ℝ) z.1,0)) (T z v)=v.2) ∧
      ∀ (z : Z) (τ : ℝ) (u : F×ℝ),
        (∀ (v : F×ℝ), (1-τ)*Form.eval₂ w.form (i.inclusion z) (T (z,t₀) u) (T (z,t₀) v)+
          τ*(Form.eval₂ (Form.pullback i.inclusion w.form : Form F Z 2) z u.1 v.1+
            Form.eval₁ α z u.1*v.2-u.2*Form.eval₁ α z v.1)=0) → u=0 := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨δ,hδ,e,hM,hZ,hEq⟩ :=
    actual_original_free_circle_moment_smooth_tube ψ φ w μ hμ hProper hInv i hLevel hI hFree hHam
  let f : Z × nativeMomentInterval δ → M := fun z => (e z : M)
  have hf : ContMDiff IZ IE ∞ f := contMDiff_subtype_val.comp e.contMDiff
  let t₀ : nativeMomentInterval δ := ⟨0,show (0:ℝ)∈Ioo (-δ) δ from ⟨by linarith,hδ⟩⟩
  refine ⟨δ,hδ,e,?_,?_⟩
  · exact fun q v => actual_smooth_tube_pulled_hamiltonian ψ φ w μ hμ δ f hf hEq hM hHam q v
  · exact fun z τ q => actual_smooth_circle_moment_tube_zero_pencil ψ φ w μ hμ i hLevel hI hFree hHam
      δ t₀ f hf hZ hM α hα z τ q

#print axioms raw_original_actual_moment_tube_Hamiltonian_and_zero_pencil
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
