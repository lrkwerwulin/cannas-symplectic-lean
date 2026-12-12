import CannasHarness.Chapter08WhitneyFirstJetRealization
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasWhitneyIndependentGate
open CannasHarness.Smooth
open Ch09GeneralNormalAtlas Ch09GeneralNormalNative
open Ch08SmoothPrescribedNormalMap Ch08PrescribedNormalAdditionGerm Ch08WhitneyFirstJetRealization
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

theorem raw_literal_original8_5 (S : ClosedSubmanifold F N E M) (L : N→(E≃L[ℝ]E)) :
    whitneyExtensionStatement S L := whitney_extension_theorem_8_5 S L

theorem raw_actual_native_full_first_jet (S : ClosedSubmanifold F N E M) (L : N→(E≃L[ℝ]E))
    (hL : SmoothAlongSubmanifold S L)
    (hFix : ∀ (p : N) (u : F),L p (mfderiv IF IE S.inclusion p u)=mfderiv IF IE S.inclusion p u) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      ∀ p : N,e (S.inclusion p)=S.inclusion p ∧
        (mfderiv IE IE e (S.inclusion p) : E→L[ℝ]E)=(L p).toContinuousLinearMap :=
  exists_actual_first_jet S L hL hFix

theorem raw_actual_open_inverse_both_directions (S : ClosedSubmanifold F N E M) (L : N→(E≃L[ℝ]E))
    (hL : SmoothAlongSubmanifold S L)
    (hFix : ∀ (p : N) (u : F),L p (mfderiv IF IE S.inclusion p u)=mfderiv IF IE S.inclusion p u) :
    ∃ (e : PartialDiffeomorph IE IE M M ∞)
      (ψ : (⟨e.source,e.open_source⟩ : TopologicalSpace.Opens M)≃ₘ⟮IE,IE⟯
        (⟨e.target,e.open_target⟩ : TopologicalSpace.Opens M)),
      range S.inclusion⊆e.source∩e.target ∧
      (∀ p : N,e (S.inclusion p)=S.inclusion p ∧
        (mfderiv IE IE e (S.inclusion p) : E→L[ℝ]E)=(L p).toContinuousLinearMap) ∧
      (∀ x,ψ.symm (ψ x)=x) ∧ (∀ y,ψ (ψ.symm y)=y) := by
  obtain ⟨e,hi,he⟩ := exists_actual_first_jet S L hL hFix
  let ψ := Ch09IntrinsicCompactTube.openSubsetDiffeomorph IE IE e
  exact ⟨e,ψ,hi,he,ψ.symm_apply_apply,ψ.apply_symm_apply⟩

theorem raw_empty_source_no_Nonempty_premise [IsEmpty N]
    (S : ClosedSubmanifold F N E M) (L : N→(E≃L[ℝ]E)) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      ∀ p : N,e (S.inclusion p)=S.inclusion p ∧
        (mfderiv IE IE e (S.inclusion p) : E→L[ℝ]E)=(L p).toContinuousLinearMap := by
  apply exists_actual_first_jet S L
  · intro x
    dsimp only
    intro p _
    exact isEmptyElim p
  · intro p
    exact isEmptyElim p

omit [SigmaCompactSpace M] in
theorem raw_actual_native_TM_map (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (L : N→(E≃L[ℝ]E)) (hL : SmoothAlongSubmanifold S L) :
    letI := nativeAtlas S g
    ContMDiff IE (IE).tangent ∞ (prescribed S g L) :=
  prescribed_smooth S g L hL

omit [SigmaCompactSpace M] in
theorem raw_original_joint_zero_jet (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (L : N→(E≃L[ℝ]E)) (hL : SmoothAlongSubmanifold S L)
    (hFix : ∀ (p : N) (u : F),L p (mfderiv IF IE S.inclusion p u)=mfderiv IF IE S.inclusion p u)
    (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)) (hO : IsOpen O)
    (hA : ContMDiffOn (IE).tangent IE ∞ A O)
    (hz : ∀ q : M,(⟨q,0⟩ : TangentBundle IE M)∈O) (hA0 : ∀ q : M,A ⟨q,0⟩=q)
    (p : N) (hvert : HasMFDerivAt IE IE
      (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E)) :
    letI := nativeAtlas S g
    HasMFDerivAt ((IF).prod 𝓘(ℝ,Ch09GeneralNormalFrames.fixedNormal S g p)) IE
      (addition S g L A ∘ (nativeTriv S g p).symm) (p,0)
      (Ch08PrescribedNormalAdditionGerm.splitEquiv S g L p).toContinuousLinearMap :=
  joint_derivative S g L hL hFix A O hO hA hz hA0 p hvert

omit [SigmaCompactSpace M] in
theorem raw_actual_native_derivative_comparison (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (L : N→(E≃L[ℝ]E)) (hL : SmoothAlongSubmanifold S L)
    (hFix : ∀ (p : N) (u : F),L p (mfderiv IF IE S.inclusion p u)=mfderiv IF IE S.inclusion p u)
    (A : TangentBundle IE M→M) (O : Set (TangentBundle IE M)) (hO : IsOpen O)
    (hA : ContMDiffOn (IE).tangent IE ∞ A O)
    (hz : ∀ q : M,(⟨q,0⟩ : TangentBundle IE M)∈O) (hA0 : ∀ q : M,A ⟨q,0⟩=q)
    (p : N) (hvert : HasMFDerivAt IE IE
      (fun v : E=>A (⟨S.inclusion p,v⟩ : TangentBundle IE M)) 0 (ContinuousLinearMap.id ℝ E)) :
    letI := nativeAtlas S g
    (mfderiv IE IE (addition S g L A) (orthogonalNormalPoint p 0) : E→L[ℝ]E)=
      (L p).toContinuousLinearMap.comp
        (mfderiv IE IE (Ch09GeneralNormalAdditionGerm.addition S g A) (orthogonalNormalPoint p 0)) :=
  mfderiv_eq_prescribed_comp S g L hL hFix A O hO hA hz hA0 p hvert

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] in
theorem raw_true_chart_conjugation (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (L : N→(E≃L[ℝ]E)) (p : M) (n : OrthogonalNormalBundle S g)
    (hbase : S.inclusion n.1.1∈(chartAt E p).source) :
    ((trivializationAt E (TangentSpace IE) p) (prescribed S g L n)).2 =
      coefficients S L p n.1.1
        (((trivializationAt E (TangentSpace IE) p) n.1.2).2) :=
  prescribed_coefficients S g L p n hbase

#print axioms raw_literal_original8_5
#print axioms raw_actual_native_full_first_jet
#print axioms raw_actual_open_inverse_both_directions
#print axioms raw_empty_source_no_Nonempty_premise
#print axioms raw_actual_native_TM_map
#print axioms raw_original_joint_zero_jet
#print axioms raw_actual_native_derivative_comparison
#print axioms raw_true_chart_conjugation
end CannasWhitneyIndependentGate
