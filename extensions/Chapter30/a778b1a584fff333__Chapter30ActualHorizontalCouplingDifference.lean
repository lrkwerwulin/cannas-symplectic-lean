import CannasHarness.Chapter30ActualCircleCurvatureHorizontal
import CannasHarness.Chapter30ActualNativeCouplingForm
import CannasHarness.Chapter30ActualMomentZeroPencil

/-! The native original pulled form and the literal coupling model
have the same genuine moment differential; their actual smooth closed
difference is horizontal and its original tangential zero pullback
vanishes. No primitive or Moser flow is supposed established here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 29000000

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativePullback

variable {E M F Z G : Type*} {δ : ℝ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G] [PreconnectedSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR
local notation "N" => Z×nativeMomentInterval δ

local instance (priority := 10) differenceNativeProductChartedSpace : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)
local instance differenceNativeProductManifold : IsManifold IH ∞ N := by
  have h : IsManifold IZ ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

omit [CompleteSpace F] [PreconnectedSpace G] [CompactSpace Z] in
/-- The literal coupling model contracts with the actual fundamental
vector to the original time differential, using the derived (not
assumed) exterior curvature horizontality. -/
theorem actual_native_coupling_has_time_hamiltonian
    (φ : SmoothAction ℝ G F Z) (β : Form F Z 2) (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v)
    (hβ : ∀ z v, Form.eval₂ β z (φ.fundamental (1:ℝ) z) v=0)
    (p : N) (v : F×ℝ) :
    Form.eval₂ (actualNativeCouplingForm β α) p (φ.fundamental (1:ℝ) p.1,0) v=v.2 := by
  rw [actual_native_coupling_form_eval β α hα]
  have hCurv := actual_circle_curvature_annihilates_fundamental φ α hα hNorm hInv p.1 1 v.1
  change Form.eval₂ β p.1 (φ.fundamental (1:ℝ) p.1) v.1 -
    (p.2:ℝ)*Form.eval₂ (Form.exteriorDerivative α) p.1 (φ.fundamental (1:ℝ) p.1) v.1 +
    Form.eval₁ α p.1 (φ.fundamental (1:ℝ) p.1)*v.2-0*Form.eval₁ α p.1 v.1=v.2
  rw [hβ,hCurv,hNorm]
  ring

omit [FiniteDimensional ℝ F] in
/-- The actual form on the original regular level annihilates its
genuine original circle fundamental tangent; no reduction chart or
chosen kernel is input. -/
theorem actual_original_free_level_form_annihilates_fundamental
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E→L[ℝ] ℝ from mfderiv IE IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (z : Z) (v : F) :
    Form.eval₂ (Form.pullback i.inclusion w.form : Form F Z 2) z
      (φ.fundamental (1:ℝ) z) v=0 := by
  let A : F→L[ℝ] E := mfderiv IF IE i.inclusion z
  let B : E→L[ℝ] ℝ := mfderiv IE IR μ (i.inclusion z)
  have hK : LinearMap.range A.toLinearMap=LinearMap.ker B.toLinearMap :=
    (actual_free_circle_level_native_tangent_geometry ψ φ w μ hμ i 0 hLevel hI hFree hHam z).2.1
  have hA : A (φ.fundamental (1:ℝ) z)=ψ.fundamental (1:ℝ) (i.inclusion z) :=
    actual_circle_level_fundamental_pushforward ψ φ i hI z 1
  have hz : B (A v)=0 := by
    have h : A v∈LinearMap.range A.toLinearMap := ⟨v,rfl⟩
    rw [hK] at h
    exact h
  rw [actual_native_form_eval₂_pullback i.inclusion]
  change Form.eval₂ w.form (i.inclusion z) (A (φ.fundamental (1:ℝ) z)) (A v)=0
  rw [hA]
  exact (hHam (i.inclusion z) (A v)).symm.trans hz

/-- Actual smooth closed horizontal difference on the native original
moment tube, with its true restriction to the zero section vanishing.
The horizontal coefficient is proved using curvature of the actual α. -/
theorem actual_original_tube_coupling_difference
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E→L[ℝ] ℝ from mfderiv IE IR μ p) v=
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (f : N→M) (hf : ContMDiff IZ IE ∞ f)
    (hEq : ∀ g z t,f (φ.action g z,t)=ψ.action g (f (z,t)))
    (hMoment : ∀ z t, μ (f (z,t))=(t:ℝ))
    (t₀ : nativeMomentInterval δ) (h0 : (t₀:ℝ)=0)
    (hZero : ∀ z, f (z,t₀)=i.inclusion z)
    (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v) :
    let β : Form F Z 2 := Form.pullback i.inclusion w.form
    let Γ : Form (F×ℝ) N 2 := Form.pullback f w.form
    let σ : Form (F×ℝ) N 2 := actualNativeCouplingForm β α
    let η : Form (F×ℝ) N 2 := Γ-σ
    η.IsSmooth ∧ η.IsClosed ∧
      (∀ (p : N) (v : F×ℝ), Form.eval₂ η p (φ.fundamental (1:ℝ) p.1,0) v=0) ∧
      (∀ (z : Z) (u v : F), Form.eval₂ η (z,t₀) (u,0) (v,0)=0) := by
  dsimp only
  let β : Form F Z 2 := Form.pullback i.inclusion w.form
  let Γ : Form (F×ℝ) N 2 := Form.pullback f w.form
  let σ : Form (F×ℝ) N 2 := actualNativeCouplingForm β α
  let η : Form (F×ℝ) N 2 := Γ-σ
  have hF : ContMDiff IH IE ∞ f := by rw [modelWithCornersSelf_prod]; exact hf
  have hβs : β.IsSmooth := native_pullback_smooth i.inclusion i.closedEmbedding.1.1 w.form w.isSymplectic.1
  have hβc : β.IsClosed := native_pullback_closed i.inclusion i.closedEmbedding.1.1 w.form w.isSymplectic.1 w.isSymplectic.2.1
  have hΓs : Γ.IsSmooth := native_pullback_smooth f hF w.form w.isSymplectic.1
  have hΓc : Γ.IsClosed := native_pullback_closed f hF w.form w.isSymplectic.1 w.isSymplectic.2.1
  have hσ := actual_native_coupling_form_smooth_closed (δ:=δ) β hβs hβc α hα
  have hη := actual_native_form_sub_smooth_closed Γ σ hΓs hσ.1 hΓc hσ.2
  have hβH := actual_original_free_level_form_annihilates_fundamental ψ φ w μ hμ i hLevel hI hFree hHam
  refine ⟨hη.1,hη.2,?_,?_⟩
  · intro p v
    let J : F×ℝ := (φ.fundamental (1:ℝ) p.1,0)
    change Form.eval₂ Γ p J v-Form.eval₂ σ p J v=0
    have hΓ : Form.eval₂ Γ p J v=v.2 := by
      rw [show Form.eval₂ Γ p J v=_ from actual_native_form_eval₂_pullback f w.form p J v]
      rw [modelWithCornersSelf_prod]
      exact actual_smooth_tube_pulled_hamiltonian ψ φ w μ hμ δ f hf hEq hMoment hHam p v
    rw [hΓ,actual_native_coupling_has_time_hamiltonian φ β α hα hNorm hInv hβH p v,sub_self]
  · intro z u v
    change Form.eval₂ Γ (z,t₀) (u,0) (v,0)-Form.eval₂ σ (z,t₀) (u,0) (v,0)=0
    have hΓ : Form.eval₂ Γ (z,t₀) (u,0) (v,0)=Form.eval₂ β z u v := by
      let T : (F×ℝ)→L[ℝ] E := mfderiv IH IE f (z,t₀)
      let A : F→L[ℝ] E := mfderiv IF IE i.inclusion z
      have hTA (x : F) : T (x,0)=A x := by
        dsimp [T]
        rw [modelWithCornersSelf_prod]
        exact actual_smooth_moment_tube_mderiv_zero_tangent δ t₀ f hf i hZero z x
      change Form.eval₂ (Form.pullback f w.form : Form (F×ℝ) N 2) (z,t₀) (u,0) (v,0)=_
      rw [actual_native_form_eval₂_pullback,show Form.eval₂ β z u v=_ from
        actual_native_form_eval₂_pullback i.inclusion w.form z u v]
      change Form.eval₂ w.form (f (z,t₀)) (T (u,0)) (T (v,0))=
        Form.eval₂ w.form (i.inclusion z) (A u) (A v)
      rw [hTA,hTA,hZero]
    rw [hΓ,show Form.eval₂ σ (z,t₀) (u,0) (v,0)=_ from
      actual_native_coupling_form_eval β α hα (z,t₀) (u,0) (v,0)]
    change _-(_-(t₀:ℝ)*_+_*0-0*_)=0
    rw [h0]
    ring

#print axioms actual_native_coupling_has_time_hamiltonian
#print axioms actual_original_free_level_form_annihilates_fundamental
#print axioms actual_original_tube_coupling_difference
end CannasHarness.Smooth.Ch30ActualCircleCoupling
