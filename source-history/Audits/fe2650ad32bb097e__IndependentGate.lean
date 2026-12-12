import CannasHarness.Chapter07RelativeMoserNeighborhood
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasRelativePencilIndependentGate
open CannasHarness.Smooth Ch16BanyagaPencil Ch07RelativeMoserNeighborhood
open Ch07NativePencilOpen Ch07TwoFormNondegenerateOpen
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)

theorem raw_original_data_without_supplied_tube_primitive_or_pencil [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ (U : Set M) (α : Form E M 1),
      IsOpen U ∧ range S.inclusion⊆U ∧ Form.IsSmoothOn α U ∧
      (∀ p∈U,α.exteriorDerivative p=(w₁.form-w₀.form) p) ∧
      (∀ q : N,α (S.inclusion q)=0) ∧
      ∀ t∈timeInterval,∀ p∈U,pointNondegenerate (pencil w₀ w₁ t) p :=
  exists_original_relative_moser_data S w₀ w₁ heq

theorem raw_literal_full_native_tangent_radical [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ (U : Set M) (α : Form E M 1),
      IsOpen U ∧ range S.inclusion⊆U ∧ Form.IsSmoothOn α U ∧
      (∀ p∈U,α.exteriorDerivative p=(w₁.form-w₀.form) p) ∧
      (∀ q : N,α (S.inclusion q)=0) ∧
      ∀ t∈timeInterval,∀ p∈U,∀ u : TangentSpace IE p,
        (∀ v : TangentSpace IE p,Form.eval₂ (pencil w₀ w₁ t) p u v=0) → u=0 := by
  obtain ⟨U,α,hU,hi,hα,hd,hz,hnd⟩ := exists_original_relative_moser_data S w₀ w₁ heq
  exact ⟨U,α,hU,hi,hα,hd,hz,fun t ht p hp=>(pointNondegenerate_iff _ p).mp (hnd t ht p hp)⟩

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ F] in
theorem raw_uniform_neighborhood_no_nonempty_or_compactness
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ U : Set M,IsOpen U ∧ range S.inclusion⊆U ∧
      ∀ t∈timeInterval,∀ p∈U,pointNondegenerate (pencil w₀ w₁ t) p :=
  exists_uniform_pencil_neighborhood S w₀ w₁ heq

omit [T2Space M] [SigmaCompactSpace M] in
theorem raw_joint_native_locus_open (w₀ w₁ : SymplecticForm E M) :
    IsOpen {z : ℝ×M | pointNondegenerate (pencil w₀ w₁ z.1) z.2} :=
  pencil_locus_open w₀ w₁

omit [T2Space M] [SigmaCompactSpace M] in
theorem raw_uniform_closed_time_locus_open (w₀ w₁ : SymplecticForm E M) :
    IsOpen {p : M | ∀ t∈timeInterval,pointNondegenerate (pencil w₀ w₁ t) p} :=
  uniform_pencil_locus_open w₀ w₁

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
theorem raw_actual_native_chart_bridge (w : Form E M 2) (p : M) (y : E)
    (hy : y∈(chartAt E p).target) :
    radicalZero (w.inChart p y) ↔ pointNondegenerate w ((chartAt E p).symm y) :=
  chart_pointNondegenerate_iff w p y hy

theorem raw_actual_operator_unit_iff (e : E≃L[ℝ](E [⋀^Fin 1]→L[ℝ]ℝ))
    (A : E [⋀^Fin 2]→L[ℝ]ℝ) :
    IsUnit (normalizedContraction e A) ↔ radicalZero A :=
  normalized_unit_iff e A

theorem raw_genuine_coefficient_space_open (e : E≃L[ℝ](E [⋀^Fin 1]→L[ℝ]ℝ)) :
    IsOpen {A : E [⋀^Fin 2]→L[ℝ]ℝ | radicalZero A} :=
  radicalZero_isOpen e

#print axioms raw_original_data_without_supplied_tube_primitive_or_pencil
#print axioms raw_literal_full_native_tangent_radical
#print axioms raw_uniform_neighborhood_no_nonempty_or_compactness
#print axioms raw_joint_native_locus_open
#print axioms raw_uniform_closed_time_locus_open
#print axioms raw_actual_native_chart_bridge
#print axioms raw_actual_operator_unit_iff
#print axioms raw_genuine_coefficient_space_open
end CannasRelativePencilIndependentGate
