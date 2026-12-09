import CannasHarness.CodexAIGCMomentMaps
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! §27.2, p. 171: the infinitesimal orbit image is isotropic for a
Hamiltonian abelian action. No embedded-orbit assertion is needed. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The genuine image of the differential of the orbit map at the unit. -/
def ch27InfinitesimalOrbit (ψ : SmoothAction D G E M) (p : M) :
    Submodule ℝ (TangentSpace 𝓘(ℝ,E) p) :=
  (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) (fun g ↦ ψ.action g p) 1).range

private theorem ch27Moment_component_mfderiv (μ : M → D →L[ℝ] ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ μ)
    (p : M) (U : TangentSpace 𝓘(ℝ,E) p) (X : D) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p U =
      (let Y : D →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p U; Y X) := by
  let L : (D →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hL : MDifferentiableAt 𝓘(ℝ,D →L[ℝ] ℝ) 𝓘(ℝ,ℝ) L (μ p) :=
    L.differentiableAt.mdifferentiableAt
  have hAt := hμ.contMDiffAt.mdifferentiableAt (x := p) (by simp)
  have h := congrArg (fun T ↦ T U) (mfderiv_comp p hL hAt)
  have hL' : mfderiv 𝓘(ℝ,D →L[ℝ] ℝ) 𝓘(ℝ,ℝ) L (μ p) = L := by
    rw [mfderiv_eq_fderiv, L.fderiv] <;> rfl
  exact h.trans (congrArg (fun T : (D →L[ℝ] ℝ) →L[ℝ] ℝ ↦
    T (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p U)) hL')

/-- The kernel of the actual dual-valued moment differential is exactly
the right symplectic orthogonal of the genuine infinitesimal orbit image. -/
theorem ch27MomentKernel_iff_orbitOrthogonal
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ) (p : M)
    (U : TangentSpace 𝓘(ℝ,E) p) :
    U ∈ (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p).ker ↔
      ∀ V ∈ ch27InfinitesimalOrbit ψ p, Form.eval₂ w.form p V U = 0 := by
  constructor
  · intro hu V hV
    obtain ⟨X,rfl⟩ := hV
    have h := (hm.hamiltonian X p U).symm.trans (ch27Moment_component_mfderiv μ hm.smooth p U X)
    have hh : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p U = 0 := hu
    exact h.trans (congrArg (fun f : D →L[ℝ] ℝ ↦ f X) hh)
  · intro h
    change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p U = 0
    apply ContinuousLinearMap.ext
    intro X
    have hh := (ch27Moment_component_mfderiv μ hm.smooth p U X).symm.trans (hm.hamiltonian X p U)
    exact hh.trans (h (ψ.fundamental X p) ⟨X,rfl⟩)

private theorem ch27Abelian_adjointAtOne (g : G)
    (X : TangentSpace 𝓘(ℝ,D) (1 : G)) :
    adjointAtOne (D := D) g X = X := by
  have hg : (fun h : G ↦ g * h * g⁻¹) = id := by
    funext h
    simp [mul_comm g h, mul_assoc]
  unfold adjointAtOne
  rw [hg,mfderiv_id]
  rfl

/-- The infinitesimal orbit of a Hamiltonian abelian action is contained
in the kernel of the genuine moment differential. -/
theorem ch27InfinitesimalOrbit_le_momentKernel
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ) (p : M) :
    ch27InfinitesimalOrbit ψ p ≤ (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p).ker := by
  let A (g : G) := ψ.action g p
  have hA : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,E) A (1 : G) := by
    have hBase : ContMDiffAt 𝓘(ℝ,D) (𝓘(ℝ,D).prod 𝓘(ℝ,E)) ∞
        (fun g : G ↦ (g,p)) 1 := contMDiffAt_id.prodMk contMDiffAt_const
    exact (ψ.smooth.contMDiffAt.comp _ hBase).mdifferentiableAt (by simp)
  have hμ : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ (A 1) :=
    hm.smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hConst : μ ∘ A = fun _ ↦ μ p := by
    funext g
    apply ContinuousLinearMap.ext
    intro X
    exact (hm.equivariant g p X).trans (congrArg (μ p) (ch27Abelian_adjointAtOne g⁻¹ X))
  rintro U ⟨X,rfl⟩
  have h := congrArg (fun L ↦ L X) (mfderiv_comp (1 : G) hμ hA)
  rw [hConst] at h
  have h1 : A 1 = p := ψ.one p
  have hn : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ) (fun _ : G ↦ μ p) 1 = 0 :=
    (hasMFDerivAt_const _ _).mfderiv
  rw [hn] at h
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p (ψ.fundamental X p) = 0
  have he : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ (A 1) (ψ.fundamental X p) = 0 := h.symm
  rwa [h1] at he

/-- §27.2: the genuine infinitesimal orbit image is isotropic. -/
theorem ch27InfinitesimalOrbit_isotropic
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hm : IsMomentMap ψ w μ) (p : M) :
    ∀ U ∈ ch27InfinitesimalOrbit ψ p, ∀ V ∈ ch27InfinitesimalOrbit ψ p,
      Form.eval₂ w.form p V U = 0 :=
  fun U hU ↦ (ch27MomentKernel_iff_orbitOrthogonal ψ w μ hm p U).mp
    (ch27InfinitesimalOrbit_le_momentKernel ψ w μ hm p hU)

end CannasHarness.Smooth
#print axioms CannasHarness.Smooth.ch27MomentKernel_iff_orbitOrthogonal
#print axioms CannasHarness.Smooth.ch27InfinitesimalOrbit_le_momentKernel
#print axioms CannasHarness.Smooth.ch27InfinitesimalOrbit_isotropic
