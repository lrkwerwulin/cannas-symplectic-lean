import CannasHarness.Chapter09CompactLagrangianTube
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasCompactNormalTubeIndependentGate
open CannasHarness.Smooth
open Ch09NativeNormalFiber Ch09NormalBundleMaps Ch09NormalLiftCharts
open Ch09NormalCotangentComplete Ch09NormalAdditionDerivative Ch09NormalAdditionGerm
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  [CompactSpace N] [Nonempty N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,CotangentModel F)
local notation "IV" => 𝓘(ℝ,StrongDual ℝ F)

theorem raw_original_standard_conclusion (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) : standardNormalTubularStatement S g :=
  Ch09CompactLagrangianTube.compact_lagrangian_standard_normal_tubular S g w hLag

theorem raw_actual_cotangent_both_inverses (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    ∃ e : PartialDiffeomorph IC IE (CotangentBundle F N) M ∞,
      (∀ p : N,(⟨p,0⟩ : CotangentBundle F N)∈e.source ∧ e ⟨p,0⟩=S.inclusion p) ∧
      (∀ z∈e.source,e.symm (e z)=z) ∧ (∀ y∈e.target,e (e.symm y)=y) ∧
      ContMDiffOn IC IE ∞ e e.source ∧ ContMDiffOn IE IC ∞ e.symm e.target := by
  obtain ⟨e,he⟩ := Ch09CompactLagrangianTube.exists_cotangent_tube S g w hLag
  exact ⟨e,he,(fun _ hz=>e.toOpenPartialHomeomorph.left_inv hz),(fun _ hy=>e.toOpenPartialHomeomorph.right_inv hy),
    e.contMDiffOn_toFun,e.contMDiffOn_invFun⟩

theorem raw_native_metric_normal_both_inverses (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    ∃ a : ChartedSpace E (OrthogonalNormalBundle S g),
      letI := a
      ∃ _ : IsManifold IE ∞ (OrthogonalNormalBundle S g),
        IsOrthogonalNormalAtlas S g ∧
        ∃ e : OpenPartialHomeomorph (OrthogonalNormalBundle S g) M,
          (∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈e.source ∧
            e (orthogonalNormalPoint p 0)=S.inclusion p) ∧
          (∀ n∈e.source,e.symm (e n)=n) ∧ (∀ y∈e.target,e (e.symm y)=y) ∧
          ContMDiffOn IE IE ∞ e e.source ∧ ContMDiffOn IE IE ∞ e.symm e.target := by
  obtain ⟨a,i,hn,h⟩ := raw_original_standard_conclusion S g w hLag
  letI := a
  letI := i
  obtain ⟨e,hz,hs,hi,_⟩ := h hn
  exact ⟨a,i,hn,e,hz,(fun _ hn=>e.left_inv hn),(fun _ hy=>e.right_inv hy),hs,hi⟩

omit [Nonempty N] in
theorem raw_actual_joint_derivative_from_original_data (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    ∃ A : TangentBundle IE M→M,∀ p : N,
      HasMFDerivAt ((IF).prod IV) IE
        (addition S g w hLag A ∘ (cotangentTriv (F := F) p).symm) (p,0)
        (splitEquiv S g w hLag p).toContinuousLinearMap := by
  have hK : IsCompact (range S.inclusion) := isCompact_range S.closedEmbedding.1.1.continuous
  obtain ⟨A,O,hO,hz,hA,hA0,hvert⟩ :=
    Ch09CompactNativeLocalAddition.exists_native_local_addition_along_compact (E := E) _ hK
  exact ⟨A,fun p=>joint_derivative S g w hLag A O hO hA hz hA0 p (hvert _ ⟨p,rfl⟩)⟩

omit [Nonempty N] in
theorem raw_invertible_total_derivative_not_supplied (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    ∃ A : TangentBundle IE M→M,∀ p : N,∃ L : CotangentModel F≃L[ℝ]E,
      HasMFDerivAt IC IE (addition S g w hLag A) (⟨p,0⟩ : CotangentBundle F N)
        L.toContinuousLinearMap := by
  have hK : IsCompact (range S.inclusion) := isCompact_range S.closedEmbedding.1.1.continuous
  obtain ⟨A,O,hO,hz,hA,hA0,hvert⟩ :=
    Ch09CompactNativeLocalAddition.exists_native_local_addition_along_compact (E := E) _ hK
  exact ⟨A,fun p=>exists_invertible_derivative S g w hLag A O hO hA hz hA0 p (hvert _ ⟨p,rfl⟩)⟩

omit [Nonempty N] in
theorem raw_local_inverse_not_supplied (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) :
    ∃ A : TangentBundle IE M→M,∀ p : N,
      IsLocalDiffeomorphAt IC IE ∞ (addition S g w hLag A) (⟨p,0⟩ : CotangentBundle F N) := by
  have hK : IsCompact (range S.inclusion) := isCompact_range S.closedEmbedding.1.1.continuous
  obtain ⟨A,O,hO,hz,hA,hA0,hvert⟩ :=
    Ch09CompactNativeLocalAddition.exists_native_local_addition_along_compact (E := E) _ hK
  exact ⟨A,fun p=>isLocalDiffeomorphAt_zero S g w hLag A O hO hA hz hA0 p (hvert _ ⟨p,rfl⟩)⟩

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace N] [Nonempty N] in
theorem raw_actual_signed_split (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (p : N) (u : F) (ξ : StrongDual ℝ F) :
    splitEquiv S g w hLag p (u,ξ)=
      (show E from mfderiv IF IE S.inclusion p u)+
        (show E from (fiberEquiv S g w hLag p ξ).1) :=
  splitEquiv_apply S g w hLag p (u,ξ)

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace N] [Nonempty N] in
theorem raw_no_transverse_splitting_assumption (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (p : N) :
    Function.Bijective (splitEquiv S g w hLag p : (F×StrongDual ℝ F)→E) :=
  (splitEquiv S g w hLag p).bijective

#print axioms raw_original_standard_conclusion
#print axioms raw_actual_cotangent_both_inverses
#print axioms raw_native_metric_normal_both_inverses
#print axioms raw_actual_joint_derivative_from_original_data
#print axioms raw_invertible_total_derivative_not_supplied
#print axioms raw_local_inverse_not_supplied
#print axioms raw_actual_signed_split
#print axioms raw_no_transverse_splitting_assumption
end CannasCompactNormalTubeIndependentGate
