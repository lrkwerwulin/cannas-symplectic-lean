import CannasHarness.Chapter06OriginalTimeFieldIsotopy
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Manifold
open scoped ContDiff Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch06ActualTimeFlow
namespace RawCannasSixTimeFlow
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "I2" => ModelWithCorners.prod IR (ModelWithCorners.prod IR IE)
theorem raw_original_corrected_global_two_time
    (V : ℝ → (x : M) → TangentSpace IE x)
    (hV : ∀ p : M, ContDiffOn ℝ ∞
      (fun z : ℝ×E => mfderiv IE IE (chartAt E p) ((chartAt E p).symm z.2)
        (V z.1 ((chartAt E p).symm z.2))) (univ×ˢ(chartAt E p).target))
    (hK : ∀ a b : ℝ, ∃ K : Set M, IsCompact K ∧ ∀ t∈Icc a b, ∀ x∉K, V t x=0) :
    ∃ ψ : ℝ→ℝ→M→M,
      ContMDiff I2 IE ∞ (fun z : ℝ×ℝ×M => ψ z.1 z.2.1 z.2.2) ∧
      ContMDiff I2 IE ∞ (fun z : ℝ×ℝ×M => ψ z.2.1 z.1 z.2.2) ∧
      (∀ s x, ψ s s x=x) ∧
      (∀ t s r x, ψ t s (ψ s r x)=ψ t r x) ∧
      (∀ t s, ∃ e : M ≃ₘ⟮IE,IE⟯ M,
        (∀ x, e x=ψ t s x) ∧ (∀ x, e.symm x=ψ s t x)) ∧
      (∀ t s x, MDifferentiableAt IR IE (fun r => ψ r s x) t ∧
        mfderiv IR IE (fun r => ψ r s x) t (1:ℝ)=V t (ψ t s x)) ∧
      (∀ s x (γ : ℝ→M), (∀ u, MDifferentiableAt IR IE γ u ∧
        mfderiv IR IE γ u (1:ℝ)=V u (γ u)) → γ s=x → ∀ t,γ t=ψ t s x) := by
  have hC := (smoothTimeField_iff_native_charts V).mpr hV
  obtain ⟨P⟩ := exists_actual_global_time_flow V hC hK
  have hFlip : ContMDiff I2 I2 ∞ (fun z : ℝ×ℝ×M => (z.2.1,z.1,z.2.2)) :=
    contMDiff_snd.fst.prodMk (contMDiff_fst.prodMk contMDiff_snd.snd)
  refine ⟨P.eval,P.jointly,P.jointly.comp hFlip,P.diagonal,P.composition hC,?_,?_,?_⟩
  · intro t s
    exact ⟨P.diffeo hC t s,P.diffeo_apply hC t s,P.diffeo_symm_apply hC t s⟩
  · intro t s x
    exact (timeSolution_iff_direction V _ _).mp (P.derivative s x) t (mem_univ _)
  · intro s x γ hγ hx t
    exact P.unique hC s x γ ((timeSolution_iff_direction V _ _).mpr (fun u _ => hγ u)) hx t
theorem raw_original_compact_unique_isotopy [CompactSpace M]
    (V : ℝ → (x : M) → TangentSpace IE x) (hV : SmoothTimeFieldInCharts V) :
    ∃! ρ : Isotopy E M, ∀ x : M,∀ t : ℝ,
      MDifferentiableAt IR IE (fun s => ρ.atTime s x) t ∧
      mfderiv IR IE (fun s => ρ.atTime s x) t (1:ℝ)=V t (ρ.atTime t x) :=
  original_global_time_dependent_isotopy V hV (Or.inl isCompact_univ)
theorem raw_original_local_initial_pair
    (V : ℝ → (x : M) → TangentSpace IE x) (hV : SmoothTimeFieldInCharts V)
    (τ : ℝ) (p : M) :
    ∃ a b : ℝ, ∃ U : Set M,
      τ∈Ioo a b ∧ IsOpen U ∧ p∈U ∧
      ∃ ψ : ℝ→ℝ→M→M,
        ContMDiffOn I2 IE ∞ (fun z : ℝ×ℝ×M => ψ z.1 z.2.1 z.2.2) (Ioo a b×ˢ(Ioo a b×ˢU)) ∧
        (∀ s∈Ioo a b, ∀ x∈U, ψ s s x=x) ∧
        (∀ t∈Ioo a b, ∀ s∈Ioo a b, ∃ e : M ≃ₘ⟮IE,IE⟯ M,
          IsOpen (e '' U) ∧ (∀ x, e x=ψ t s x) ∧ (∀ x, e.symm x=ψ s t x)) ∧
        (∀ s∈Ioo a b, ∀ x∈U, ∀ t∈Ioo a b,
          MDifferentiableAt IR IE (fun r => ψ r s x) t ∧
          mfderiv IR IE (fun r => ψ r s x) t (1:ℝ)=V t (ψ t s x)) := by
  obtain ⟨a,b,U,hτ,hU,hp,⟨P⟩⟩ := original_local_time_dependent_flow V hV τ p
  refine ⟨a,b,U,hτ,hU,hp,P.eval,P.jointly,P.diagonal,P.local_diffeo,?_⟩
  intro s hs x hx
  exact (timeSolution_iff_direction V (Ioo a b) _).mp (P.derivative s hs x hx)
#print axioms raw_original_corrected_global_two_time
#print axioms raw_original_compact_unique_isotopy
#print axioms raw_original_local_initial_pair
end RawCannasSixTimeFlow
