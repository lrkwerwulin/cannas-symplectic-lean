import CannasHarness.Chapter09NoncompactTubeBook
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasNoncompactLocalAdditionIndependentGate
open CannasHarness.Smooth
open Ch09GeneralNormalAtlas
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- No compact cover, partition, chart list, smooth germ, derivative,
or flow hypothesis is accepted by this raw whole-M construction. -/
theorem raw_constructed_global_local_addition :
    ∃ (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)),
      IsOpen O ∧ (∀ p : M,(⟨p,0⟩ : TangentBundle IE M)∈O) ∧
      ContMDiffOn (IE).tangent IE ∞ A O ∧ (∀ p : M,A ⟨p,0⟩=p) ∧
      ∀ p : M,HasMFDerivAt IE IE (fun v : E=>A ⟨p,v⟩) 0 (ContinuousLinearMap.id ℝ E) :=
  Ch09NativeGlobalLocalAddition.exists_native_global_local_addition

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] in
theorem raw_native_smooth_and_identity_at_every_zero :
    ∃ A : TangentBundle IE M→M,∀ p : M,
      ContMDiffAt (IE).tangent IE ∞ A (⟨p,0⟩ : TangentBundle IE M) ∧
      A ⟨p,0⟩=p ∧
      HasMFDerivAt IE IE (fun v : E=>A ⟨p,v⟩) 0 (ContinuousLinearMap.id ℝ E) := by
  obtain ⟨A,O,hO,hz,hA,hA0,hvert⟩ := raw_constructed_global_local_addition (E := E) (M := M)
  exact ⟨A,fun p=>⟨hA.contMDiffAt (hO.mem_nhds (hz p)),hA0 p,hvert p⟩⟩

theorem raw_noncompact_original_intrinsic (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∃ (U : TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (V : TopologicalSpace.Opens M)
      (hz : ∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈U)
      (_ : ∀ p : N,S.inclusion p∈V) (ψ : U≃ₘ⟮IE,IE⟯V),
      ∀ p : N,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩ : M)=S.inclusion p :=
  Ch09NoncompactNormalTube.intrinsic_noncompact_normal_tubular S g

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
  obtain ⟨U,V,hz,hi,ψ,hψ⟩ := raw_noncompact_original_intrinsic S g
  exact ⟨U,V,hz,hi,ψ,hψ,ψ.left_inv,ψ.right_inv,ψ.contMDiff,ψ.symm.contMDiff⟩

theorem raw_exact_historical_normal_conclusion [Nonempty N]
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) :
    standardNormalTubularStatement S g :=
  Ch09NoncompactNormalTube.noncompact_standard_normal_tubular S g

theorem raw_actual_normal_total_derivative (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∃ A : TangentBundle IE M→M,∀ p : N,∃ L : E≃L[ℝ]E,
      HasMFDerivAt IE IE (Ch09GeneralNormalAdditionGerm.addition S g A)
        (orthogonalNormalPoint p 0) L.toContinuousLinearMap := by
  letI := nativeAtlas S g
  obtain ⟨A,O,hO,hz,hA,hA0,hvert⟩ := raw_constructed_global_local_addition (E := E) (M := M)
  exact ⟨A,fun p=>Ch09GeneralNormalAdditionGerm.exists_invertible_derivative S g A O hO hA hz hA0 p
    (hvert _)⟩

theorem raw_actual_normal_local_germs (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) :
    letI := nativeAtlas S g
    ∃ A : TangentBundle IE M→M,∀ p : N,IsLocalDiffeomorphAt IE IE ∞
      (Ch09GeneralNormalAdditionGerm.addition S g A) (orthogonalNormalPoint p 0) := by
  letI := nativeAtlas S g
  obtain ⟨A,O,hO,hz,hA,hA0,hvert⟩ := raw_constructed_global_local_addition (E := E) (M := M)
  exact ⟨A,fun p=>Ch09GeneralNormalAdditionGerm.isLocalDiffeomorphAt_zero S g A O hO hA hz hA0 p
    (hvert _)⟩

theorem raw_original_proper_immersion_no_metric (i : N→M)
    (hi : IsImmersion (E := E) (F := F) i) (hinj : Function.Injective i) (hproper : IsProperMap i) :
    ∃ (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M),
      S.inclusion=i ∧
      letI := nativeAtlas S g
      ∃ (U : TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (V : TopologicalSpace.Opens M)
        (hz : ∀ p : N,orthogonalNormalPoint (S := S) (g := g) p 0∈U)
        (_ : ∀ p : N,i p∈V) (ψ : U≃ₘ⟮IE,IE⟯V),
        ∀ p : N,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩ : M)=i p :=
  Ch09NoncompactTubeBook.original_proper_tubular i hi hinj hproper

/-- An actually noncompact original example: R embedded as itself,
with all smooth-immersion/properness hypotheses discharged natively. -/
theorem raw_real_line_original_example :
    ∃ (S : ClosedSubmanifold ℝ ℝ ℝ ℝ) (g : SmoothRiemannianMetric ℝ ℝ),
      S.inclusion=id ∧
      letI := nativeAtlas S g
      ∃ (U : TopologicalSpace.Opens (OrthogonalNormalBundle S g)) (V : TopologicalSpace.Opens ℝ)
        (hz : ∀ p : ℝ,orthogonalNormalPoint (S := S) (g := g) p 0∈U)
        (_ : ∀ p : ℝ,p∈V) (ψ : U≃ₘ⟮𝓘(ℝ,ℝ),𝓘(ℝ,ℝ)⟯V),
        ∀ p : ℝ,(ψ ⟨orthogonalNormalPoint p 0,hz p⟩ : ℝ)=p := by
  have hi : IsImmersion (E := ℝ) (F := ℝ) (id : ℝ→ℝ) :=
    ⟨contMDiff_id,fun p=>by
      rw [mfderiv_id]
      exact fun _ _ h=>h⟩
  exact Ch09NoncompactTubeBook.original_proper_tubular id hi Function.injective_id isProperMap_id

section ActualLocalFiniteGerms
variable {ι : Type*} [LinearOrder ι]
open Ch09FiniteChartLocalAddition Ch09LocallyFiniteChartComposition
omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [LinearOrder ι] in
theorem raw_exact_inactive_deletion (D : ι→Data (E := E) (M := M)) (L : List ι)
    (P : ι→Prop) [DecidablePred P] (u : TangentBundle IE M)
    (h : ∀ i∈L,¬P i→u.proj∉tsupport (D i).weight) :
    compose (L.map D) u=compose ((L.filter (fun i=>decide (P i))).map D) u ∧
      (u∈valid (L.map D) ↔ u∈valid ((L.filter (fun i=>decide (P i))).map D)) :=
  filter_inactive D L P u h

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem raw_actual_finite_local_composition (D : ι→Data (E := E) (M := M))
    (hD : LocallyFinite (fun i=>tsupport (D i).weight)) (u : TangentBundle IE M) :
    ∀ᶠ v in 𝓝 u,addition D hD v=compose (orderedData D (active D hD u.proj)) v ∧
      (v∈validDomain D hD ↔ v∈valid (orderedData D (active D hD u.proj))) :=
  locally_fixed_composition D hD u

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [LinearOrder ι] in
theorem raw_no_new_closed_supports (D : ι→Data (E := E) (M := M))
    (hD : LocallyFinite (fun i=>tsupport (D i).weight)) (p : M) :
    ∀ᶠ q in 𝓝 p,active D hD q⊆active D hD p :=
  active_local_subset D hD p
end ActualLocalFiniteGerms

#print axioms raw_constructed_global_local_addition
#print axioms raw_native_smooth_and_identity_at_every_zero
#print axioms raw_noncompact_original_intrinsic
#print axioms raw_actual_both_inverse_directions
#print axioms raw_exact_historical_normal_conclusion
#print axioms raw_actual_normal_total_derivative
#print axioms raw_actual_normal_local_germs
#print axioms raw_original_proper_immersion_no_metric
#print axioms raw_real_line_original_example
#print axioms raw_exact_inactive_deletion
#print axioms raw_actual_finite_local_composition
#print axioms raw_no_new_closed_supports
end CannasNoncompactLocalAdditionIndependentGate
