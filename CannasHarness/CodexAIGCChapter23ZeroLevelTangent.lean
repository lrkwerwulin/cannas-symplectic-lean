import CannasHarness.CodexAIGCChapter23MomentImage
import CannasHarness.CodexAIGCUnnumbered27RegularMomentKernel

/-! Cannas da Silva §23.2 physical PDF150:b002,b005–007.
True infinitesimal orthocomplements for arbitrary G, and the zero-level
infinitesimal orbit is isotropic. No regular submanifold installation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch23MomentImage
open Ch27RegularMomentKernel
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private theorem pair_dmoment (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ w μ) (p : M) (u : E) (X : D) :
    momentLinear μ p u X = nativeBilin w p (orbitLinear ψ p X) u := by
  let L : (D →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hL : MDifferentiableAt 𝓘(ℝ,D →L[ℝ] ℝ) 𝓘(ℝ,ℝ) L (μ p) :=
    L.differentiableAt.mdifferentiableAt
  have hd := mfderiv_comp p hL (h.smooth.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, L.fderiv] at hd
  have he := congrArg (fun T : E →L[ℝ] ℝ ↦ T u) hd
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p u = momentLinear μ p u X at he
  rw [nativeBilin_apply]
  exact he.symm.trans (h.hamiltonian X p u)

private theorem skew_at (w : SymplecticForm E M) (p : M) (x y : E) :
    nativeBilin w p x y = -nativeBilin w p y x := by
  rw [nativeBilin_apply, nativeBilin_apply]
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
  have h := A.toAlternatingMap.map_swap (v := ![y,x]) (by decide : (0 : Fin 2) ≠ 1)
  have he : (![y,x] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![x,y] := by
    funext i
    fin_cases i <;> simp
  change A ![x,y] = -A ![y,x]
  change A ((![y,x] : Fin 2 → E) ∘ Equiv.swap 0 1) = -A ![y,x] at h
  rw [he] at h
  exact h

/-- The actual moment kernel and the actual infinitesimal orbit image
are mutual symplectic orthocomplements, with no commutativity assumption. -/
theorem moment_kernel_orthogonal_pair
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ w μ) (p : M) :
    let K := (momentLinear (E := E) μ p).ker
    let O := (orbitLinear ψ p).range
    K = Linear.orthogonal (nativeBilin w p) O ∧
      O = Linear.orthogonal (nativeBilin w p) K := by
  dsimp only
  have hker : (momentLinear (E := E) μ p).ker =
      Linear.orthogonal (nativeBilin w p) (orbitLinear ψ p).range := by
    ext u
    rw [Linear.mem_orthogonal]
    constructor
    · intro hu _ hv
      obtain ⟨X,rfl⟩ := hv
      have he : momentLinear (E := E) μ p u = 0 := hu
      rw [skew_at, ← pair_dmoment ψ w μ h, he]
      change -(0 : ℝ) = 0
      exact neg_zero
    · intro hu
      change momentLinear (E := E) μ p u = 0
      apply ContinuousLinearMap.ext
      intro X
      rw [pair_dmoment ψ w μ h, skew_at, hu _ ⟨X,rfl⟩, neg_zero]
      rfl
  refine ⟨hker, ?_⟩
  rw [hker, Linear.double_orthogonal (skew_at w p) (ch13TangentSymplecticFlat w p).bijective]


/-- Every actual infinitesimal orbit direction lies in the moment kernel
on the zero level, by differentiating the genuine equivariance identity. -/
theorem orbit_le_moment_kernel_at_zero
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ w μ) (p : M) (hz : μ p = 0) :
    (orbitLinear ψ p).range ≤ (momentLinear (E := E) μ p).ker := by
  let o : G → M := fun g ↦ ψ.action g p
  have ho : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ o :=
    ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hc : μ ∘ o = fun _ : G ↦ 0 := by
    funext g
    apply ContinuousLinearMap.ext
    intro X
    change μ (ψ.action g p) X = 0
    rw [h.equivariant, hz]
    rfl
  have hd := mfderiv_comp (1 : G)
    (h.smooth.mdifferentiableAt (x := o 1) (by simp))
    (ho.mdifferentiableAt (by simp))
  change (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ) (μ ∘ o) 1 : D →L[ℝ] (D →L[ℝ] ℝ)) =
    (momentLinear (E := E) μ (o 1)).comp
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) o 1) at hd
  rw [hc, mfderiv_const, show o 1 = p from ψ.one p] at hd
  rintro _ ⟨X,rfl⟩
  change momentLinear (E := E) μ p (orbitLinear ψ p X) = 0
  exact (congrArg (fun L : D →L[ℝ] (D →L[ℝ] ℝ) ↦ L X) hd).symm

theorem zero_level_orbit_infinitesimally_isotropic
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (h : IsMomentMap ψ w μ) (p : M) (hz : μ p = 0) :
    Linear.IsIsotropic (nativeBilin w p) (orbitLinear ψ p).range := by
  change (orbitLinear ψ p).range ≤ Linear.orthogonal (nativeBilin w p) (orbitLinear ψ p).range
  rw [← (moment_kernel_orthogonal_pair ψ w μ h p).1]
  exact orbit_le_moment_kernel_at_zero ψ w μ h p hz

#print axioms moment_kernel_orthogonal_pair
#print axioms orbit_le_moment_kernel_at_zero
#print axioms zero_level_orbit_infinitesimally_isotropic
end CannasHarness.Smooth.Ch23MomentImage
