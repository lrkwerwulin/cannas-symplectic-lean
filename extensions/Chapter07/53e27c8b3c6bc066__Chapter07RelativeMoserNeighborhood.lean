import CannasHarness.Chapter07NativePencilOpen
import CannasHarness.Chapter07OriginalRelativePrimitive
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07RelativeMoserNeighborhood
open Ch16BanyagaPencil Ch07TwoFormNondegenerateOpen Ch07NativePencilOpen
open Ch07OriginalRelativePrimitive
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)

omit [T2Space M] [SigmaCompactSpace M] in
theorem pencil_at_full_agreement (w₀ w₁ : SymplecticForm E M) (p : M)
    (hp : w₀.form p=w₁.form p) (t : ℝ) :
    (pencil w₀ w₁ t) p=w₀.form p := by
  change (1-t)•w₀.form p+t•w₁.form p=w₀.form p
  rw [←hp,←add_smul]
  have h : (1-t)+t=1 := by ring
  rw [h,one_smul]

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ F] in
/-- Original 7.4 proof step2: an actual OPEN neighborhood of the
whole original submanifold, uniform for every t in [0,1]. No
path-nondegeneracy or neighborhood witness is an input. -/
theorem exists_uniform_pencil_neighborhood (S : ClosedSubmanifold F N E M)
    (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ U : Set M,IsOpen U ∧ range S.inclusion⊆U ∧
      ∀ t∈timeInterval,∀ p∈U,pointNondegenerate (pencil w₀ w₁ t) p := by
  let U : Set M := {p : M | ∀ t∈timeInterval,pointNondegenerate (pencil w₀ w₁ t) p}
  refine ⟨U,uniform_pencil_locus_open w₀ w₁,?_,fun t ht p hp=>hp t ht⟩
  rintro _ ⟨q,rfl⟩ t _
  change radicalZero (show E [⋀^Fin 2]→L[ℝ]ℝ from (pencil w₀ w₁ t) (S.inclusion q))
  rw [pencil_at_full_agreement w₀ w₁ (S.inclusion q) (heq q) t]
  exact w₀.isSymplectic.2.2 (S.inclusion q)

/-- The genuine original hypotheses now supply ALL local Moser
form data at once: a real open neighborhood containing S, an
actual native primitive with full ambient zero on S, and actual
uniform closed-time nondegeneracy of the ORIGINAL pencil.
Neither compactness of M nor compactness of N is required for
these steps. This is not a field-flow or final diffeomorphism claim. -/
theorem exists_original_relative_moser_data [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ (U : Set M) (α : Form E M 1),
      IsOpen U ∧ range S.inclusion⊆U ∧ Form.IsSmoothOn α U ∧
      (∀ p∈U,α.exteriorDerivative p=(w₁.form-w₀.form) p) ∧
      (∀ q : N,α (S.inclusion q)=0) ∧
      ∀ t∈timeInterval,∀ p∈U,pointNondegenerate (pencil w₀ w₁ t) p := by
  obtain ⟨U₀,α,hR,hα,hd,hz⟩ := exists_relative_moser_primitive S w₀ w₁ heq
  obtain ⟨U₁,hU₁,hi₁,hnd⟩ := exists_uniform_pencil_neighborhood S w₀ w₁ heq
  let U := U₀∩U₁
  have hαU : Form.IsSmoothOn α U := by
    intro p
    exact (hα p).mono (fun _ hy=>⟨hy.1,hy.2.1⟩)
  exact ⟨U,α,hR.1.inter hU₁,fun x hx=>⟨hR.2.1 hx,hi₁ hx⟩,hαU,
    fun p hp=>hd p hp.1,hz,fun t ht p hp=>hnd t ht p hp.2⟩

#print axioms pencil_at_full_agreement
#print axioms exists_uniform_pencil_neighborhood
#print axioms exists_original_relative_moser_data
end CannasHarness.Smooth.Ch07RelativeMoserNeighborhood
