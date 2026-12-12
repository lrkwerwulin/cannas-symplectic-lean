import CannasHarness.Chapter09GeneralCompactTubeBook
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasGeneralCompactNormalTubeIndependentGate
open CannasHarness.Smooth
open Ch09NativeNormalFiber Ch09NormalChartData Ch09GeneralNormalChartData
open Ch09GeneralNormalFrames Ch09GeneralNormalTrivialization
open Ch09GeneralNormalAtlas Ch09GeneralNormalNative
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IZ" => ModelWithCorners.prod IF (ModelWithCorners.tangent IE)

theorem raw_intrinsic_original_no_lagrangian_or_nonempty (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∃ (U : TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (V : TopologicalSpace.Opens M)
      (hz : ∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈U)
      (_ : ∀ p : N,S.inclusion p∈V) (ψ : U≃ₘ⟮IE,IE⟯V),
      ∀ p : N,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩ : M)=S.inclusion p :=
  Ch09IntrinsicCompactTube.compact_intrinsic_normal_tubular S g

theorem raw_actual_both_inverse_directions (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∃ (U : TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (V : TopologicalSpace.Opens M)
      (hz : ∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈U)
      (_ : ∀ p : N,S.inclusion p∈V) (ψ : U≃ₘ⟮IE,IE⟯V),
      (∀ p : N,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩ : M)=S.inclusion p) ∧
      (∀ x : U,ψ.symm (ψ x)=x) ∧ (∀ y : V,ψ (ψ.symm y)=y) ∧
      ContMDiff IE IE ∞ ψ ∧ ContMDiff IE IE ∞ ψ.symm := by
  letI := nativeAtlas S g
  obtain ⟨U,V,hz,hi,ψ,hψ⟩ := raw_intrinsic_original_no_lagrangian_or_nonempty S g
  exact ⟨U,V,hz,hi,ψ,hψ,ψ.left_inv,ψ.right_inv,ψ.contMDiff,ψ.symm.contMDiff⟩

theorem raw_literal_historical_conclusion_nonempty [Nonempty N]
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    standardNormalTubularStatement S g :=
  Ch09GeneralCompactNormalTube.compact_standard_normal_tubular S g

omit [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_actual_general_normal_atlas (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    ∃ a : ChartedSpace E (OrthogonalNormalBundle S g),
      letI := a
      IsManifold IE ∞ (OrthogonalNormalBundle S g) ∧ IsOrthogonalNormalAtlas S g :=
  ⟨nativeAtlas S g,native_manifold S g,native_inclusion_smooth S g,
    native_inclusion_injective_mfderiv S g⟩

omit [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_actual_native_immersion_not_supplied (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∀ n : OrthogonalNormalBundle S g,Function.Injective
      (mfderiv IE IZ (Subtype.val : OrthogonalNormalBundle S g→N×TangentBundle IE M) n) :=
  native_inclusion_injective_mfderiv S g

omit [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_actual_local_normal_both_inverses (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p : N) :
    ∃ e : OpenPartialHomeomorph (OrthogonalNormalBundle S g) (N×fixedNormal S g p),
      (∀ v : orthogonalNormalFiber S g p,orthogonalNormalPoint p v∈e.source) ∧
      (∀ v : fixedNormal S g p,(p,v)∈e.target) ∧
      (∀ n∈e.source,e.symm (e n)=n) ∧ (∀ y∈e.target,e (e.symm y)=y) := by
  let e := localTriv S g p (data S g p)
  exact ⟨e,(fun _=>(data S g p).center),(fun _=>⟨(data S g p).center,mem_univ _⟩),
    (fun _ h=>e.left_inv h),(fun _ h=>e.right_inv h)⟩

omit [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_smooth_actual_metric_projector (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p q : N) (hq : q∈patch S p) :
    ContMDiffAt IF 𝓘(ℝ,E→L[ℝ]E) ∞ (projector S g p) q :=
  projector_smoothAt_patch S g p q hq

omit [SigmaCompactSpace M] [CompactSpace N] [T2Space M] in
theorem raw_original_normal_projection_not_postulated (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p q : N) (hq : q∈patch S p) (v : E) :
    Ch09NormalChartData.frameE S p q hq (projector S g p q v)∈orthogonalNormalFiber S g q :=
  projected_frame_is_normal S g p q hq v

omit [SigmaCompactSpace M] [CompactSpace N] [T2Space M] in
theorem raw_actual_arbitrary_codimension_rank (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p : N) :
    Module.finrank ℝ F+Module.finrank ℝ (orthogonalNormalFiber S g p)=Module.finrank ℝ E := by
  have h1 := (fixedSplit S g p).finrank_eq
  have h2 := (fiberEquiv S g p (data S g p) p (data S g p).center).finrank_eq
  rw [Module.finrank_prod,h2] at h1
  exact h1

omit [SigmaCompactSpace M] [T2Space M] [CompactSpace N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem raw_empty_total_inverse_obstruction [IsEmpty N] [Nonempty M]
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    ¬standardNormalTubularStatement S g :=
  Ch09EmptyTubeRepresentation.historical_standard_statement_empty_obstruction S g

theorem raw_actual_general_total_derivative (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∃ A : TangentBundle IE M→M,∀ p : N,∃ L : E≃L[ℝ]E,
      HasMFDerivAt IE IE (Ch09GeneralNormalAdditionGerm.addition S g A)
        (orthogonalNormalPoint p 0) L.toContinuousLinearMap := by
  letI := nativeAtlas S g
  have hK : IsCompact (range S.inclusion) := isCompact_range S.closedEmbedding.1.1.continuous
  obtain ⟨A,O,hO,hz,hA,hA0,hvert⟩ :=
    Ch09CompactNativeLocalAddition.exists_native_local_addition_along_compact (E := E) _ hK
  exact ⟨A,fun p=>Ch09GeneralNormalAdditionGerm.exists_invertible_derivative S g A O hO hA hz hA0 p
    (hvert _ ⟨p,rfl⟩)⟩

theorem raw_actual_general_local_germs (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∃ A : TangentBundle IE M→M,∀ p : N,IsLocalDiffeomorphAt IE IE ∞
      (Ch09GeneralNormalAdditionGerm.addition S g A) (orthogonalNormalPoint p 0) := by
  letI := nativeAtlas S g
  have hK : IsCompact (range S.inclusion) := isCompact_range S.closedEmbedding.1.1.continuous
  obtain ⟨A,O,hO,hz,hA,hA0,hvert⟩ :=
    Ch09CompactNativeLocalAddition.exists_native_local_addition_along_compact (E := E) _ hK
  exact ⟨A,fun p=>Ch09GeneralNormalAdditionGerm.isLocalDiffeomorphAt_zero S g A O hO hA hz hA0 p
    (hvert _ ⟨p,rfl⟩)⟩

omit [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_empty_intrinsic_actual_diffeomorphism [IsEmpty N]
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∃ ψ : (⊥ : TopologicalSpace.Opens (OrthogonalNormalBundle S g)) ≃ₘ⟮IE,IE⟯
        (⊥ : TopologicalSpace.Opens M),
      (∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈(⊥ : TopologicalSpace.Opens (OrthogonalNormalBundle S g))) ∧
      (∀ p : N,S.inclusion p∈(⊥ : TopologicalSpace.Opens M)) ∧
      ContMDiff IE IE ∞ ψ ∧ ContMDiff IE IE ∞ ψ.symm := by
  letI := nativeAtlas S g
  let ψ := Ch09EmptyTubeRepresentation.empty_open_diffeomorph (E := E) (F := E)
    (N := OrthogonalNormalBundle S g) (M := M)
  exact ⟨ψ,(fun p=>isEmptyElim p),(fun p=>isEmptyElim p),ψ.contMDiff,ψ.symm.contMDiff⟩

theorem raw_original_immersion_no_metric_or_properness (i : N→M)
    (hi : IsImmersion (E := E) (F := F) i) (hinj : Function.Injective i) :
    ∃ (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M),
      S.inclusion=i ∧
      letI := nativeAtlas S g
      ∃ (U : TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (V : TopologicalSpace.Opens M)
        (hz : ∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈U)
        (_ : ∀ p : N,i p∈V) (ψ : U≃ₘ⟮IE,IE⟯V),
        ∀ p : N,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩ : M)=i p :=
  Ch09GeneralCompactTubeBook.original_compact_tubular i hi hinj

#print axioms raw_original_immersion_no_metric_or_properness
#print axioms raw_empty_intrinsic_actual_diffeomorphism
#print axioms raw_intrinsic_original_no_lagrangian_or_nonempty
#print axioms raw_actual_both_inverse_directions
#print axioms raw_literal_historical_conclusion_nonempty
#print axioms raw_actual_general_normal_atlas
#print axioms raw_actual_native_immersion_not_supplied
#print axioms raw_actual_local_normal_both_inverses
#print axioms raw_smooth_actual_metric_projector
#print axioms raw_original_normal_projection_not_postulated
#print axioms raw_actual_arbitrary_codimension_rank
#print axioms raw_empty_total_inverse_obstruction
#print axioms raw_actual_general_total_derivative
#print axioms raw_actual_general_local_germs
end CannasGeneralCompactNormalTubeIndependentGate
