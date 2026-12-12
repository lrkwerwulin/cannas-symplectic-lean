import CannasHarness.Chapter07ActualRelativeMoserFlow
import CannasHarness.Chapter07ActualCompleteClock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasRelativeCompactFlowIndependentGate
open CannasHarness.Smooth Ch07ActualRelativeMoserFlow Ch07ActualCompactMoserField
open Ch07NoncompactTimeIntegration Ch07ActualCompleteClock Ch07ActualCompactCutoff
open Ch07RelativeInverseContraction Ch07NativePencilOpen Ch16BanyagaPencil Ch06GrayTimeCutoff
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,ℝ×E)
local instance chartedProd : ChartedSpace (ℝ×E) (ℝ×M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ×M)
  infer_instance
local instance productManifold : IsManifold IP ∞ (ℝ×M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IR) (I' := IE) ℝ M

section Original
variable [CompactSpace N] [Nonempty N]
variable (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
variable (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q))
include heq

theorem raw_original_no_flow_cutoff_or_support_provider :
    Nonempty (RelativeMoserFlowData S w₀ w₁) :=
  exists_actual_relative_moser_flow S w₀ w₁ heq

theorem raw_all_real_original_S_fixed :
    ∃ D : RelativeMoserFlowData S w₀ w₁,
      ∀ (q : N) (t : ℝ),D.isotopy.atTime t (S.inclusion q)=S.inclusion q := by
  obtain ⟨D⟩ := exists_actual_relative_moser_flow S w₀ w₁ heq
  exact ⟨D,D.fixed_submanifold⟩

theorem raw_actual_closed_time_unmodified_native_ODE :
    ∃ D : RelativeMoserFlowData S w₀ w₁,
      ∀ t∈timeInterval,∀ x∈D.initialDomain,
        mfderiv IR IE (fun s : ℝ=>D.isotopy.atTime s x) t (1 : ℝ)=
          moserField w₀ w₁ D.primitive t (D.isotopy.atTime t x) := by
  obtain ⟨D⟩ := exists_actual_relative_moser_flow S w₀ w₁ heq
  exact ⟨D,D.original_equation⟩

theorem raw_both_original_time_endpoints :
    ∃ D : RelativeMoserFlowData S w₀ w₁,∀ x∈D.initialDomain,
      mfderiv IR IE (fun s : ℝ=>D.isotopy.atTime s x) 0 (1 : ℝ)=
        moserField w₀ w₁ D.primitive 0 x ∧
      mfderiv IR IE (fun s : ℝ=>D.isotopy.atTime s x) 1 (1 : ℝ)=
        moserField w₀ w₁ D.primitive 1 (D.isotopy.atTime 1 x) := by
  obtain ⟨D⟩ := exists_actual_relative_moser_flow S w₀ w₁ heq
  refine ⟨D,?_⟩
  intro x hx
  have h0 := D.original_equation 0 ⟨le_rfl,zero_le_one⟩ x hx
  rw [D.isotopy.starts] at h0
  exact ⟨h0,D.original_equation 1 ⟨zero_le_one,le_rfl⟩ x hx⟩

theorem raw_original_negative_contraction_along_actual_flow :
    ∃ D : RelativeMoserFlowData S w₀ w₁,
      ∀ t∈timeInterval,∀ x∈D.initialDomain,∀ v : E,
        Form.eval₂ (pencil w₀ w₁ t) (D.isotopy.atTime t x)
          (mfderiv IR IE (fun s : ℝ=>D.isotopy.atTime s x) t (1 : ℝ)) v=
        -Form.eval₁ D.primitive (D.isotopy.atTime t x) v := by
  obtain ⟨D⟩ := exists_actual_relative_moser_flow S w₀ w₁ heq
  refine ⟨D,?_⟩
  intro t ht x hx v
  rw [D.original_equation t ht x hx]
  exact contraction_eval w₀ w₁ D.primitive t (D.isotopy.atTime t x)
    (D.original_nondegenerate t ht x hx) v

theorem raw_actual_native_inverse_both_directions :
    ∃ D : RelativeMoserFlowData S w₀ w₁,∀ (t : ℝ) (x : M),
      (D.isotopy.atTime t).symm (D.isotopy.atTime t x)=x ∧
      D.isotopy.atTime t ((D.isotopy.atTime t).symm x)=x := by
  obtain ⟨D⟩ := exists_actual_relative_moser_flow S w₀ w₁ heq
  exact ⟨D,fun t x=>⟨(D.isotopy.atTime t).symm_apply_apply x,
    (D.isotopy.atTime t).apply_symm_apply x⟩⟩

theorem raw_actual_global_joint_native_isotopy_smoothness :
    ∃ D : RelativeMoserFlowData S w₀ w₁,
      ContMDiff ((IE).prod IR) IE ∞
        (fun z : M×ℝ=>D.isotopy.atTime z.2 z.1) := by
  obtain ⟨D⟩ := exists_actual_relative_moser_flow S w₀ w₁ heq
  exact ⟨D,D.isotopy.smooth⟩

theorem raw_actual_compact_cutoff_Moser_field :
    Nonempty (CompactMoserFieldData S w₀ w₁) :=
  exists_actual_compact_moser_field S w₀ w₁ heq

theorem raw_common_open_initial_domain_contains_entire_S_and_stays :
    ∃ D : RelativeMoserFlowData S w₀ w₁,
      IsOpen D.initialDomain ∧ range S.inclusion⊆D.initialDomain ∧
      D.initialDomain⊆D.formDomain ∧
      ∀ t∈timeInterval,∀ x∈D.initialDomain,D.isotopy.atTime t x∈D.formDomain := by
  obtain ⟨D⟩ := exists_actual_relative_moser_flow S w₀ w₁ heq
  exact ⟨D,D.open_initialDomain,D.contains_submanifold,D.initialDomain_subset,D.stays⟩
end Original

omit [SigmaCompactSpace M] in
theorem raw_genuine_noncompact_time_integration
    (W : ℝ→(x : M)→TangentSpace IE x)
    (hZ : ContMDiff IP (IP).tangent ∞
      (fun z : ℝ×M=>(⟨z,(0,show E from W z.1 z.2)⟩ : TangentBundle IP (ℝ×M))))
    (K : Set M) (hK : IsCompact K)
    (hSpace : ∀ x∉K,∀ t : ℝ,W t x=0)
    (hTime : ∀ t∉Icc (-2 : ℝ) 3,∀ x : M,W t x=0) :
    ∃ ρ : Isotopy E M,
      (∀ t∈Ioo (-1 : ℝ) 2,∀ x : M,
        mfderiv IR IE (fun s : ℝ=>ρ.atTime s x) t (1 : ℝ)=W t (ρ.atTime t x)) ∧
      ∀ x : M,(∀ t : ℝ,W t x=0) → ∀ t : ℝ,ρ.atTime t x=x :=
  exists_spatially_compact_time_isotopy W hZ K hK hSpace hTime

theorem raw_scalar_clock_actually_constructed :
    ∃ C : Isotopy ℝ ℝ,
      (∀ u : ℝ,IsMIntegralCurve (I := IR) (fun t=>C.atTime t u) clockCutoff) ∧
      ∀ s t u : ℝ,C.atTime (s+t) u=C.atTime s (C.atTime t u) :=
  exists_actual_complete_clock

theorem raw_actual_compact_native_cutoff (K O : Set M) (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K⊆O) :
    ∃ (ρ : M→ℝ) (L P : Set M),ContMDiff IE IR ∞ ρ ∧
      IsCompact L ∧ tsupport ρ⊆L ∧ L⊆O ∧
      IsOpen P ∧ K⊆P ∧ P⊆O ∧ (∀ x∈P,ρ x=1) ∧
      ∀ x : M,ρ x∈Icc (0 : ℝ) 1 :=
  exists_native_compact_cutoff K O hK hO hKO

#print axioms raw_original_no_flow_cutoff_or_support_provider
#print axioms raw_all_real_original_S_fixed
#print axioms raw_actual_closed_time_unmodified_native_ODE
#print axioms raw_both_original_time_endpoints
#print axioms raw_original_negative_contraction_along_actual_flow
#print axioms raw_actual_native_inverse_both_directions
#print axioms raw_actual_global_joint_native_isotopy_smoothness
#print axioms raw_actual_compact_cutoff_Moser_field
#print axioms raw_common_open_initial_domain_contains_entire_S_and_stays
#print axioms raw_genuine_noncompact_time_integration
#print axioms raw_scalar_clock_actually_constructed
#print axioms raw_actual_compact_native_cutoff
end CannasRelativeCompactFlowIndependentGate
