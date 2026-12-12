import CannasHarness.Chapter30ActualOriginalCircleCouplingEquivalence

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

variable {G E : Type} {M F Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [CompactSpace G] [PreconnectedSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR

local instance (priority := 10) actualFinalCircleChart (d : ℝ) :
    ChartedSpace (F×ℝ) (Z×nativeMomentInterval d) :=
  prodChartedSpace F Z ℝ (nativeMomentInterval d)
local instance actualFinalCircleMani (d : ℝ) : IsManifold IH ∞ (Z×nativeMomentInterval d) := by
  have h : IsManifold IZ ∞ (Z×nativeMomentInterval d) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

theorem raw_actual_cannas_lemma_30_6_original_moment_bands
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (hψ : ψ.IsSymplectic w)
    (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ) (hProper : IsProperMap μ)
    (hμInv : ∀ g p, μ (ψ.action g p)=μ p)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ g z, i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E→L[ℝ] ℝ from mfderiv IE IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hαInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v) :
    ∃ (c : ℝ) (hc : 0<c)
      (d : Diffeomorph IH IE (Z×nativeMomentInterval c) (nativeMomentBand μ hμ.continuous c) ∞),
      let β : Form F Z 2 := Form.pullback i.inclusion w.form
      let σ := actualNativeCouplingForm (δ:=c) β α
      σ.IsSymplectic ∧
      (Form.pullback (fun p => (d p:M)) w.form : Form (F×ℝ) (Z×nativeMomentInterval c) 2)=σ ∧
      (∀ (p : Z×nativeMomentInterval c), μ (d p:M)=(p.2:ℝ)) ∧
      (∀ (g : G) (z : Z) (t : nativeMomentInterval c),
        (d (φ.action g z,t):M)=ψ.action g (d (z,t):M)) ∧
      ∀ z : Z, (d (z,⟨0,show (0:ℝ)∈Ioo (-c) c from ⟨by linarith,hc⟩⟩):M)=i.inclusion z :=
  actual_cannas_lemma_30_6 ψ φ w hψ μ hμ hProper hμInv i hLevel hI hFree hHam α hα hNorm hαInv

#print axioms raw_actual_cannas_lemma_30_6_original_moment_bands
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
