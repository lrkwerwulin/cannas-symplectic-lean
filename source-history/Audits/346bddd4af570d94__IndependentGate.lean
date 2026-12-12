import CannasHarness.Chapter30ActualVectorMoserFixedOriginalLevel
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Function Topology Manifold Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle.RawVectorSuspension
open Ch30ActualCircleCoupling Ch27NativeCompactFlow

variable {F Z D G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [T2Space Z] [CompactSpace Z]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {r δ : ℝ}
local notation "J" => Fin 2
local notation "VY" => (J→ℝ)
local notation "VA" => actualNativeVectorDomainBall VY r
local notation "N" => Z×VA
local notation "L" => N×ℝ
local notation "IP" => 𝓘(ℝ,(F×VY)×ℝ)
local notation "IQ" => ModelWithCorners.prod IP 𝓘(ℝ,ℝ)
variable {φ : SmoothAction D G F Z} {σ Ω : Form (F×(Fin 2→ℝ))
  (Z×actualNativeVectorDomainBall (Fin 2→ℝ) r) 2}
  {t₀ : actualNativeVectorDomainBall (Fin 2→ℝ) r} {X : Fin 2→D}

/-- Rank-two test with the literal signed radial primitive, not a
different compact clock or supplied full flow. -/
theorem raw_rank_two_compact_native_equivariant_suspension
    (ht₀ : (t₀:VY)=0)
    (h : ActualVectorMoserPencilData φ σ Ω (actualNativeVectorSignedMoserPrimitive σ Ω) t₀ X δ) :
    ∃ Ψ : L×ℝ→L, ContMDiff IQ IP ∞ Ψ ∧
      (∀ q : L, Ψ (q,0)=q) ∧
      (∀ (q : L) (t : ℝ), ((Ψ (q,t)).1.2:VY)=(q.1.2:VY)) ∧
      (∀ (g : G) (q : L) (t : ℝ),
        Ψ (((φ.action g q.1.1,q.1.2),q.2),t)=((φ.action g (Ψ (q,t)).1.1,(Ψ (q,t)).1.2),(Ψ (q,t)).2)) ∧
      (∀ p : N, ‖(p.2:VY)‖≤δ/4 → (Ψ ((p,0),1)).2=1 ∧ (Ψ ((p,1),-1)).2=0) ∧
      (∀ z : Z, Ψ (((z,t₀),0),1)=((z,t₀),1) ∧ Ψ (((z,t₀),1),-1)=((z,t₀),0)) := by
  obtain ⟨Φ,hΦ,hEq⟩ := exists_actual_vector_moser_suspension_complete_equivariant_flow h
  refine ⟨Φ.eval,hΦ,Φ.zero,actual_native_vector_moser_complete_flow_preserves_moment h Φ,hEq,?_,?_⟩
  · intro p hp
    constructor
    · simpa using actual_native_vector_moser_complete_flow_clock_translation h Φ (p,0) hp
        (by norm_num) 1 (by norm_num)
    · simpa using actual_native_vector_moser_complete_flow_clock_translation h Φ (p,1) hp
        (by norm_num) (-1) (by norm_num)
  · intro z
    constructor
    · simpa using actual_native_vector_moser_complete_flow_fixes_original_zero ht₀ h Φ z
        0 (by norm_num) 1 (by norm_num)
    · simpa using actual_native_vector_moser_complete_flow_fixes_original_zero ht₀ h Φ z
        1 (by norm_num) (-1) (by norm_num)

#print axioms raw_rank_two_compact_native_equivariant_suspension
end CannasHarness.Smooth.Ch30BookCircle.RawVectorSuspension
