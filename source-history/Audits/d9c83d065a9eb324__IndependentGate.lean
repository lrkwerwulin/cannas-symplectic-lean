import CannasHarness.Chapter07OriginalRelativePrimitive
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasRelativeTubeContractionIndependentGate
open CannasHarness.Smooth
open Ch09ActualTubularContraction Ch07OriginalRelativePrimitive Ch09NativeNormalScaling
open Ch09NormalRadialCore Ch09GeneralNormalAtlas
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem raw_no_tube_metric_contraction_or_compactness [Nonempty N]
    (S : ClosedSubmanifold F N E M) : ∃ U : Set M,SmoothlyRetractsTo S U :=
  exists_original_tubular_retraction S

theorem raw_literal_original_closed_strip [Nonempty N] (S : ClosedSubmanifold F N E M) :
    ∃ (U : Set M) (r : M→N) (H : M×ℝ→M),
      IsOpen U ∧ range S.inclusion⊆U ∧
      ContMDiffOn IE IF ∞ r U ∧
      ContMDiffOn ((IE).prod IR) IE ∞ H (U×ˢtimeInterval) ∧
      (∀ x∈U,H (x,0)=S.inclusion (r x) ∧ H (x,1)=x) ∧
      (∀ x∈U,∀ t∈timeInterval,H (x,t)∈U) ∧
      ∀ q : N,∀ t∈timeInterval,H (S.inclusion q,t)=S.inclusion q := by
  obtain ⟨U,hO,hi,r,H,hr,hH,he,hs,hf⟩ := exists_original_tubular_retraction S
  exact ⟨U,r,H,hO,hi,hr,hH,he,hs,hf⟩

theorem raw_every_positive_degree [Nonempty N] (k : ℕ)
    (S : ClosedSubmanifold F N E M) (w : Form E M (k+1))
    (hw : w.IsSmooth) (hc : w.IsClosed) (hz : ∀ q : N,w (S.inclusion q)=0) :
    ∃ (U : Set M) (α : Form E M k),SmoothlyRetractsTo S U ∧
      Form.IsSmoothOn α U ∧ (∀ p∈U,α.exteriorDerivative p=w p) ∧
      ∀ q : N,α (S.inclusion q)=0 :=
  relative_primitive_from_original S w hw hc hz

theorem raw_degree_one_input [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w : Form E M 1)
    (hw : w.IsSmooth) (hc : w.IsClosed) (hz : ∀ q : N,w (S.inclusion q)=0) :
    ∃ (U : Set M) (α : Form E M 0),SmoothlyRetractsTo S U ∧
      Form.IsSmoothOn α U ∧ (∀ p∈U,α.exteriorDerivative p=w p) ∧
      ∀ q : N,α (S.inclusion q)=0 :=
  relative_primitive_from_original S w hw hc hz

theorem raw_degree_two_input [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w : Form E M 2)
    (hw : w.IsSmooth) (hc : w.IsClosed) (hz : ∀ q : N,w (S.inclusion q)=0) :
    ∃ (U : Set M) (α : Form E M 1),SmoothlyRetractsTo S U ∧
      Form.IsSmoothOn α U ∧ (∀ p∈U,α.exteriorDerivative p=w p) ∧
      ∀ q : N,α (S.inclusion q)=0 :=
  relative_primitive_from_original S w hw hc hz

theorem raw_degree_three_input [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w : Form E M 3)
    (hw : w.IsSmooth) (hc : w.IsClosed) (hz : ∀ q : N,w (S.inclusion q)=0) :
    ∃ (U : Set M) (α : Form E M 2),SmoothlyRetractsTo S U ∧
      Form.IsSmoothOn α U ∧ (∀ p∈U,α.exteriorDerivative p=w p) ∧
      ∀ q : N,α (S.inclusion q)=0 :=
  relative_primitive_from_original S w hw hc hz

theorem raw_literal_seven_four_first_step [Nonempty N] [CompactSpace N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ (U : Set M) (α : Form E M 1),SmoothlyRetractsTo S U ∧
      Form.IsSmoothOn α U ∧ (∀ p∈U,α.exteriorDerivative p=(w₁.form-w₀.form) p) ∧
      ∀ q : N,α (S.inclusion q)=0 :=
  exists_relative_moser_primitive S w₀ w₁ heq

theorem raw_full_ambient_primitive_not_only_tangent_restriction [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ (U : Set M) (α : Form E M 1),SmoothlyRetractsTo S U ∧
      Form.IsSmoothOn α U ∧ (∀ p∈U,α.exteriorDerivative p=(w₁.form-w₀.form) p) ∧
      ∀ (q : N) (vs : Fin 1→E),α (S.inclusion q) vs=0 := by
  obtain ⟨U,α,hR,hα,hd,hz⟩ := exists_relative_moser_primitive S w₀ w₁ heq
  exact ⟨U,α,hR,hα,hd,fun q vs=>congrArg (fun A : E [⋀^Fin 1]→L[ℝ]ℝ=>A vs) (hz q)⟩

omit [SigmaCompactSpace M] in
theorem raw_joint_scaling_in_existing_normal_atlas
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ContMDiff ((IR).prod IE) IE ∞
      (fun z : ℝ×OrthogonalNormalBundle S g=>scale S g z.1 z.2) :=
  scale_smooth S g

omit [SigmaCompactSpace M] in
theorem raw_open_radial_core_and_entire_closed_strip
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (O : Set (OrthogonalNormalBundle S g)) (hO : IsOpen O)
    (hz : ∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈O) :
    IsOpen (radialCore S g O) ∧ radialCore S g O⊆O ∧
      (∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈radialCore S g O) ∧
      ∀ n∈radialCore S g O,∀ t∈timeInterval,scale S g t n∈radialCore S g O :=
  ⟨radialCore_open S g O hO,radialCore_subset S g O,zero_mem_radialCore S g O hz,
    fun n hn t ht=>scale_mem_radialCore S g O n hn t ht⟩

omit [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem raw_actual_normal_endpoints_and_multiplication
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (n : OrthogonalNormalBundle S g) (s t : ℝ) :
    scale S g 1 n=n ∧ scale S g 0 n=orthogonalNormalPoint n.1.1 0 ∧
      scale S g s (scale S g t n)=scale S g (s*t) n :=
  ⟨scale_one S g n,scale_zero S g n,scale_mul S g s t n⟩

def realIdentity : ClosedSubmanifold ℝ ℝ ℝ ℝ where
  inclusion := id
  closedEmbedding := ⟨⟨contMDiff_id,fun _=>by
    intro u v huv
    rw [mfderiv_id] at huv
    exact huv⟩,
    Function.injective_id,fun K hK=>by simpa only [preimage_id] using hK⟩

theorem raw_actual_noncompact_real_manifold :
    ∃ U : Set ℝ,SmoothlyRetractsTo realIdentity U :=
  exists_original_tubular_retraction realIdentity

#print axioms raw_no_tube_metric_contraction_or_compactness
#print axioms raw_literal_original_closed_strip
#print axioms raw_every_positive_degree
#print axioms raw_degree_one_input
#print axioms raw_degree_two_input
#print axioms raw_degree_three_input
#print axioms raw_literal_seven_four_first_step
#print axioms raw_full_ambient_primitive_not_only_tangent_restriction
#print axioms raw_joint_scaling_in_existing_normal_atlas
#print axioms raw_open_radial_core_and_entire_closed_strip
#print axioms raw_actual_normal_endpoints_and_multiplication
#print axioms raw_actual_noncompact_real_manifold
end CannasRelativeTubeContractionIndependentGate
