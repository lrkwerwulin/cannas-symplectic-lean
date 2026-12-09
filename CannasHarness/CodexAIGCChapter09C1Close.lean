import CannasHarness.CodexAIGCWeinstein
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! # The printed C¹-nearness of actual submanifolds
Cannas da Silva, physical PDF 63:b005 and the parametrization in b006. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set
namespace CannasHarness.Smooth
variable {E F M N N' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    [TopologicalSpace N'] [ChartedSpace F N'] [IsManifold 𝓘(ℝ,F) ∞ N']
local notation "I" => 𝓘(ℝ,F)
local notation "J" => 𝓘(ℝ,E)

/-- The two submanifolds may have distinct source carriers. Closeness to
the selected basic C¹ neighborhood is witnessed by a diffeomorphism onto
the other source, as in the book, not an equality of parametrizations. -/
def ch09SubmanifoldC1Near (X : ClosedSubmanifold F N E M) (Y : ClosedSubmanifold F N' E M)
    (V : Set (M × M)) (K : Set (TangentBundle I N))
    (W : Set (TangentBundle J M × TangentBundle J M)) : Prop :=
  ∃ e : N ≃ₘ⟮I,I⟯ N', C1Near V K W (Y.inclusion ∘ e) X.inclusion

/-- Reparametrize an actual closed submanifold by a diffeomorphism. -/
def ch09Reparametrize (Y : ClosedSubmanifold F N' E M) (e : N ≃ₘ⟮I,I⟯ N') :
    ClosedSubmanifold F N E M where
  inclusion := Y.inclusion ∘ e
  closedEmbedding := by
    have hY := Y.closedEmbedding
    have hd (p : N) : Function.Injective (mfderiv I I e p) := by
      have hEq : ((e.symm : N' → N) ∘ e) = (id : N → N) := funext e.left_inv
      have hD := mfderiv_comp p (e.symm.contMDiff.mdifferentiableAt (by simp))
        (e.contMDiff.mdifferentiableAt (by simp))
      rw [hEq, mfderiv_id] at hD
      intro u v hu
      have h := congrArg (fun L : F →L[ℝ] F ↦ L u = L v) hD
      exact h.mpr (congrArg (fun t ↦ mfderiv I I e.symm (e p) t) hu)
    refine ⟨⟨hY.1.1.comp e.contMDiff, ?_⟩, hY.2.1.comp e.injective, ?_⟩
    · intro p
      rw [mfderiv_comp p (hY.1.1.mdifferentiableAt (by simp))
        (e.contMDiff.mdifferentiableAt (by simp))]
      exact (hY.1.2 (e p)).comp (hd p)
    · intro K hK
      have hk := (hY.2.2 K hK).image e.symm.continuous
      have hset : (e.symm '' (Y.inclusion ⁻¹' K)) = (Y.inclusion ∘ e) ⁻¹' K := by
        ext p
        constructor
        · rintro ⟨z,hz,rfl⟩
          change Y.inclusion (e (e.symm z)) ∈ K
          rwa [e.apply_symm_apply]
        · intro hp
          exact ⟨e p,hp,e.symm_apply_apply p⟩
      exact hset ▸ hk

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem ch09Reparametrize_range (Y : ClosedSubmanifold F N' E M) (e : N ≃ₘ⟮I,I⟯ N') :
    range (ch09Reparametrize Y e).inclusion = range Y.inclusion := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨e p,rfl⟩
  · rintro ⟨q,rfl⟩
    exact ⟨e.symm q, congrArg Y.inclusion (e.apply_symm_apply q)⟩

omit [FiniteDimensional ℝ F] in
theorem ch09Reparametrize_lagrangian (w : SymplecticForm E M)
    (Y : ClosedSubmanifold F N' E M) (hY : IsLagrangianSubmanifold w Y)
    (e : N ≃ₘ⟮I,I⟯ N') : IsLagrangianSubmanifold w (ch09Reparametrize Y e) := by
  refine ⟨?_,hY.2⟩
  funext p
  have hd := mfderiv_comp p (Y.closedEmbedding.1.1.mdifferentiableAt (by simp))
    (e.contMDiff.mdifferentiableAt (by simp))
  have hz := congrFun hY.1 (e p)
  change (w.form (Y.inclusion (e p))).compContinuousLinearMap (mfderiv I J Y.inclusion (e p)) = 0 at hz
  change (w.form (Y.inclusion (e p))).compContinuousLinearMap
    (mfderiv I J (Y.inclusion ∘ e) p) = 0
  rw [hd]
  change ((w.form (Y.inclusion (e p))).compContinuousLinearMap
    (mfderiv I J Y.inclusion (e p))).compContinuousLinearMap (mfderiv I I e p) = 0
  rw [hz]
  ext u
  rfl

/-- Literal distinct-carrier version of Theorem 9.7 using the printed
definition of C¹-close. This is a proposition, not a claimed proof of 9.7. -/
def ch09NearbyLagrangiansStatement [CompactSpace N]
    (X : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (u : UniformSpace M) (ut : UniformSpace (TangentBundle J M)) : Prop :=
  u.toTopologicalSpace = (inferInstance : TopologicalSpace M) →
  ut.toTopologicalSpace = (inferInstance : TopologicalSpace (TangentBundle J M)) →
  Subsingleton (DeRhamCohomology F N univ 1) → IsLagrangianSubmanifold w X →
  ∃ V ∈ u.uniformity, ∃ K : Set (TangentBundle I N), IsCompact K ∧
    ∃ W ∈ ut.uniformity, ∀ Y : ClosedSubmanifold F N' E M,
      IsLagrangianSubmanifold w Y → ch09SubmanifoldC1Near X Y V K W →
      ∃ x ∈ range Y.inclusion ∩ range X.inclusion,
        ∃ y ∈ range Y.inclusion ∩ range X.inclusion, x ≠ y

omit [FiniteDimensional ℝ F] in
/-- The prior common-source formulation entails the distinct-carrier
version using the actual diffeomorphism in the definition. -/
theorem ch09NearbyLagrangians_of_commonSource [CompactSpace N]
    (X : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (u : UniformSpace M) (ut : UniformSpace (TangentBundle J M))
    (h : nearbyLagrangianIntersectionsStatement X w u ut) :
    ch09NearbyLagrangiansStatement (N' := N') X w u ut := by
  intro hu hut hH hX
  obtain ⟨V,hV,K,hK,W,hW,hpred⟩ := h hu hut hH hX
  refine ⟨V,hV,K,hK,W,hW,?_⟩
  rintro Y hY ⟨e,he⟩
  have h' := hpred (ch09Reparametrize Y e) (ch09Reparametrize_lagrangian w Y hY e) he
  simpa only [ch09Reparametrize_range] using h'


omit [FiniteDimensional ℝ F] in
/-- On the same source carrier the old and the explicitly reparametrized
forms of the 9.7 statement are equivalent. -/
theorem ch09NearbyLagrangians_commonSource_iff [CompactSpace N]
    (X : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (u : UniformSpace M) (ut : UniformSpace (TangentBundle J M)) :
    nearbyLagrangianIntersectionsStatement X w u ut ↔
      ch09NearbyLagrangiansStatement (N' := N) X w u ut := by
  refine ⟨ch09NearbyLagrangians_of_commonSource X w u ut, ?_⟩
  intro h hu hut hH hX
  obtain ⟨V,hV,K,hK,W,hW,hpred⟩ := h hu hut hH hX
  refine ⟨V,hV,K,hK,W,hW,?_⟩
  intro Y hY he
  apply hpred Y hY
  exact ⟨Diffeomorph.refl I N ∞, he⟩

#print axioms ch09SubmanifoldC1Near
#print axioms ch09Reparametrize_lagrangian
#print axioms ch09NearbyLagrangiansStatement
#print axioms ch09NearbyLagrangians_of_commonSource
#print axioms ch09NearbyLagrangians_commonSource_iff
end CannasHarness.Smooth
