import CannasHarness.Chapter09WeinsteinDiagonalNeighborhood
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasGraphLagrangianIndependentGate
open CannasHarness.Smooth Ch03TwistedProductSymplectic Ch03GraphLagrangianComplete
open Ch09WeinsteinDiagonalNeighborhood Ch09CanonicalZeroSection Ch08NativeSymplecticPullback
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [T2Space N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IP" => 𝓘(ℝ,E×F)
local instance : IsManifold 𝓘(ℝ,CotangentModel E) ∞ (CotangentBundle E M):=Ch02Cotangent.cotangent_manifold
local instance productCharts : ChartedSpace (E×F) (M×N) := by
  change ChartedSpace (ModelProd E F) (M×N)
  infer_instance
local instance productManifold : IsManifold IP ∞ (M×N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod M N

theorem raw_literal_original_3_8 (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N)
    (f : M≃ₘ⟮IE,IF⟯N) : graphLagrangianStatement w₁ w₂ f:=proposition_3_8 w₁ w₂ f

theorem raw_actual_native_graph_iff (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N)
    (f : M≃ₘ⟮IE,IF⟯N) (hdim : Module.finrank ℝ E=Module.finrank ℝ F) :
    IsSymplectomorphism w₁ w₂ f ↔
      IsLagrangianSubmanifold (twistedSymplectic w₁ w₂) (graphSubmanifold f f.contMDiff):=
  graph_lagrangian_iff w₁ w₂ f hdim

omit [T2Space N] in
theorem raw_actual_twisted_product_symplectic (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N) :
    ∃ W : SymplecticForm (E×F) (M×N),W.form=twistedProductForm w₁ w₂:=⟨twistedSymplectic w₁ w₂,rfl⟩

omit [T2Space N] in
theorem raw_actual_full_twisted_sign (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N)
    (p : M×N) (u v : E×F) :
    Form.eval₂ (twistedProductForm w₁ w₂) p u v=
      Form.eval₂ w₁.form p.1 u.1 v.1-Form.eval₂ w₂.form p.2 u.2 v.2:=twisted_eval w₁ w₂ p u v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem raw_actual_noncompact_closed_proper_graph (f : M→N) (hf : ContMDiff IE IF ∞ f) :
    IsClosedSmoothEmbedding (E := E×F) (F := E) (graph f):=graph_closed_embedding f hf

omit [T2Space N] in
theorem raw_full_actual_graph_pullback (f : M→N) (hf : ContMDiff IE IF ∞ f)
    (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N) :
    Form.pullback (E := E) (graph f) (twistedProductForm w₁ w₂)=
      w₁.form-Form.pullback (E := E) f w₂.form:=graph_pullback f hf w₁ w₂

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N] [T2Space N] in
theorem raw_native_full_graph_derivative (f : M→N) (hf : ContMDiff IE IF ∞ f) (p : M) :
    (mfderiv IE IP (graph f) p : E→L[ℝ](E×F))=
      (ContinuousLinearMap.id ℝ E).prod (mfderiv IE IF f p):=graph_derivative f hf p

theorem raw_actual_native_diagonal_lagrangian [T2Space M] (w : SymplecticForm E M) :
    IsLagrangianSubmanifold (twistedSymplectic w w) (graphSubmanifold (id : M→M) contMDiff_id):=
  diagonal_lagrangian w

theorem raw_actual_diagonal_weinstein_chart [T2Space M] [CompactSpace M] (w : SymplecticForm E M) :
    ∃ (U : TopologicalSpace.Opens (CotangentBundle E M)) (V : TopologicalSpace.Opens (M×M))
      (hz : ∀ p : M,zero p∈U) (_ : ∀ p : M,(p,p)∈V)
      (φ : U≃ₘ⟮𝓘(ℝ,CotangentModel E),𝓘(ℝ,E×E)⟯V),
      (∀ p : M,(φ ⟨zero p,hz p⟩ : M×M)=(p,p)) ∧
      IsSymplectomorphism (restrict U (canonicalSymplectic (F := E) (N := M)))
        (restrict V (twistedSymplectic w w)) φ ∧
      (∀ q : U,φ.symm (φ q)=q) ∧ (∀ y : V,φ (φ.symm y)=y):=
  original_diagonal_weinstein_neighborhood w

theorem raw_empty_original_no_Nonempty [IsEmpty M]
    (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N) (f : M≃ₘ⟮IE,IF⟯N) :
    graphLagrangianStatement w₁ w₂ f:=proposition_3_8 w₁ w₂ f

theorem raw_literal_printed_diagonal_inverse_direction [T2Space M] [CompactSpace M] (w : SymplecticForm E M) :
    ∃ (U : TopologicalSpace.Opens (CotangentBundle E M)) (V : TopologicalSpace.Opens (M×M))
      (_ : ∀ p : M,zero p∈U) (hd : ∀ p : M,(p,p)∈V)
      (ψ : V≃ₘ⟮𝓘(ℝ,E×E),𝓘(ℝ,CotangentModel E)⟯U),
      (∀ p : M,(ψ ⟨(p,p),hd p⟩ : CotangentBundle E M)=zero p) ∧
      IsSymplectomorphism (restrict V (twistedSymplectic w w))
        (restrict U (canonicalSymplectic (F := E) (N := M))) ψ :=
  original_diagonal_weinstein_inverse_chart w

#print axioms raw_literal_printed_diagonal_inverse_direction
#print axioms raw_literal_original_3_8
#print axioms raw_actual_native_graph_iff
#print axioms raw_actual_twisted_product_symplectic
#print axioms raw_actual_full_twisted_sign
#print axioms raw_actual_noncompact_closed_proper_graph
#print axioms raw_full_actual_graph_pullback
#print axioms raw_native_full_graph_derivative
#print axioms raw_actual_native_diagonal_lagrangian
#print axioms raw_actual_diagonal_weinstein_chart
#print axioms raw_empty_original_no_Nonempty
end CannasGraphLagrangianIndependentGate
