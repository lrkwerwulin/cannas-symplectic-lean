import CannasHarness.Chapter22ActualBasisHamiltonians

/-! Direct check of Definition 22.1 in the original §22.1 torus scope.
The statement does not use any basis or drift machinery from the implementation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Smooth CannasHarness.Smooth.Ch22MomentBasis
namespace RawCannasTorusMoment
variable {D G E M κ : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [ConnectedSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IG" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [FiniteDimensional ℝ D] in
theorem original_torus_moment_basis (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M)
    (hs : ∀ g : G, Form.pullback (E := E) (ψ.action g) w.form = w.form)
    (b : Module.Basis κ ℝ D) (μ : M → D →L[ℝ] ℝ)
    (hμ : ContMDiff IM 𝓘(ℝ,D →L[ℝ] ℝ) ∞ μ)
    (hb : ∀ i p (v : E),
      mfderiv IM IR (fun x => μ x (b i)) p v =
        w.form p ![mfderiv IG IM (fun g => ψ.action g p) 1 (b i),v]) :
    (∀ X p (v : E), mfderiv IM IR (fun x => μ x X) p v =
        w.form p ![mfderiv IG IM (fun g => ψ.action g p) 1 X,v]) ∧
    (∀ g p, μ (ψ.action g p) = μ p) ∧
    (∀ g p (X : D), μ (ψ.action g p) X =
        μ p (mfderiv IG IG (fun a : G => g⁻¹ * a * (g⁻¹)⁻¹) 1 X)) := by
  have h : IsMomentMap ψ w μ := (moment_map_iff_basis_only ψ w hs b μ).2 ⟨hμ,hb⟩
  refine ⟨h.hamiltonian,?_,h.equivariant⟩
  intro g p
  ext X
  exact (h.equivariant g p X).trans (congrArg (μ p) (abelian_adjointAtOne g⁻¹ X))

theorem original_torus_assemble_coordinates [Fintype κ] (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M)
    (hs : ∀ g : G, Form.pullback (E := E) (ψ.action g) w.form = w.form)
    (b : Module.Basis κ ℝ D) (H : κ → M → ℝ)
    (hH : ∀ i, ContMDiff IM IR ∞ (H i))
    (hb : ∀ i p (v : E),
      mfderiv IM IR (H i) p v =
        w.form p ![mfderiv IG IM (fun g => ψ.action g p) 1 (b i),v]) :
    ∃! μ : M → D →L[ℝ] ℝ,
      ContMDiff IM 𝓘(ℝ,D →L[ℝ] ℝ) ∞ μ ∧
      (∀ X p (v : E), mfderiv IM IR (fun x => μ x X) p v =
        w.form p ![mfderiv IG IM (fun g => ψ.action g p) 1 X,v]) ∧
      (∀ g p, μ (ψ.action g p) = μ p) ∧
      (∀ i p, μ p (b i) = H i p) := by
  obtain ⟨μ,⟨hm,hbμ⟩,hu⟩ := exists_unique_with_basis_hamiltonians b H ψ w hs hH hb
  obtain ⟨hd,hi,_⟩ := original_torus_moment_basis ψ w hs b μ hm.smooth
    (fun i => hm.hamiltonian (b i))
  refine ⟨μ,⟨hm.smooth,hd,hi,hbμ⟩,?_⟩
  rintro ν ⟨hv,hd,hi,hc⟩
  exact hu ν ⟨⟨hv,hd,fun g p X => by rw [hi g p,abelian_adjointAtOne]⟩,hc⟩

#print axioms original_torus_moment_basis
#print axioms original_torus_assemble_coordinates
end RawCannasTorusMoment
