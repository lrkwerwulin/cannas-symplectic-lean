import CannasHarness.Chapter30ActualParametricPencilNondegeneracy

/-! Apply true native openness and compactness to the actual
pulled-original and literal coupling comparison. The common
buffered strip is constructed, not asserted as a flow hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativePullback

variable {G E F Z M : Type*} {δ : ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [PreconnectedSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "N" => Z×nativeMomentInterval δ
local notation "Alt2" => ((F×ℝ) [⋀^Fin 2]→L[ℝ] ℝ)

local instance (priority := 10) canonicalComparisonProductChart : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)
local instance canonicalComparisonProductManifold : IsManifold IH ∞ N := by
  have h : IsManifold IZ ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- Actual common buffered nondegenerate strip for the original
pulled form and the genuine signed model form. Only the exact
given original free-zero data and verified smooth moment tube
equations enter the proof; no ND off-zero condition supplied. -/
theorem actual_original_circle_coupling_uniform_nondegenerate_pencil
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E→L[ℝ] ℝ from mfderiv IE IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (f : N→M) (hf : ContMDiff IZ IE ∞ f)
    (hMoment : ∀ z t, μ (f (z,t))=(t:ℝ))
    (t₀ : nativeMomentInterval δ) (h0 : (t₀:ℝ)=0)
    (hZero : ∀ z, f (z,t₀)=i.inclusion z)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1) :
    let Γ : Form (F×ℝ) N 2 := Form.pullback f w.form
    let β : Form F Z 2 := Form.pullback i.inclusion w.form
    let σ : Form (F×ℝ) N 2 := actualNativeCouplingForm β α
    ∃ ε : ℝ, 0<ε ∧ ε<δ ∧ ∀ s∈Icc (-1:ℝ) 2, ∀ p : N, |(p.2:ℝ)|<ε →
      actualNativeLeftNondegenerate (show Alt2 from actualNativeCouplingAffine Γ σ s p) := by
  dsimp only
  let Γ : Form (F×ℝ) N 2 := Form.pullback f w.form
  let β : Form F Z 2 := Form.pullback i.inclusion w.form
  let σ : Form (F×ℝ) N 2 := actualNativeCouplingForm β α
  have hF : ContMDiff IH IE ∞ f := by rw [modelWithCornersSelf_prod]; exact hf
  have hΓ : Γ.IsSmooth := native_pullback_smooth f hF w.form w.isSymplectic.1
  have hβ : β.IsSmooth := native_pullback_smooth i.inclusion i.closedEmbedding.1.1 w.form w.isSymplectic.1
  have hβc : β.IsClosed := native_pullback_closed i.inclusion i.closedEmbedding.1.1 w.form
    w.isSymplectic.1 w.isSymplectic.2.1
  have hσ : σ.IsSmooth := (actual_native_coupling_form_smooth_closed (δ:=δ) β hβ hβc α hα).1
  apply actual_native_affine_pencil_uniform_zero_strip Γ σ hΓ hσ t₀ h0
  intro s _hs z u hu
  apply actual_smooth_circle_moment_tube_zero_pencil ψ φ w μ hμ i hLevel hI hFree hHam
    δ t₀ f hf hZero hMoment α hNorm z s u
  intro v
  let T : (F×ℝ)→L[ℝ] E := mfderiv IZ IE f (z,t₀)
  let D : (F×ℝ)→L[ℝ] E := mfderiv IH IE f (z,t₀)
  have hJ : D=T := by dsimp [D,T]; rw [modelWithCornersSelf_prod]; rfl
  have hΓv : Form.eval₂ Γ (z,t₀) u v=Form.eval₂ w.form (i.inclusion z) (T u) (T v) := by
    change Form.eval₂ (Form.pullback f w.form : Form (F×ℝ) N 2) (z,t₀) u v=_
    rw [actual_native_form_eval₂_pullback]
    change Form.eval₂ w.form (f (z,t₀)) (D u) (D v)=_
    rw [hJ,hZero]
  have hσv : Form.eval₂ σ (z,t₀) u v=Form.eval₂ β z u.1 v.1+
      Form.eval₁ α z u.1*v.2-u.2*Form.eval₁ α z v.1 := by
    change Form.eval₂ (actualNativeCouplingForm β α) (z,t₀) u v=_
    rw [actual_native_coupling_form_eval β α hα]
    change _-(t₀:ℝ)*_+_-_ = _
    rw [h0]
    ring
  have h := hu v
  change (1-s)*Form.eval₂ Γ (z,t₀) u v+s*Form.eval₂ σ (z,t₀) u v=0 at h
  rw [hΓv,hσv] at h
  exact h

#print axioms actual_original_circle_coupling_uniform_nondegenerate_pencil
end CannasHarness.Smooth.Ch30ActualCircleCoupling
