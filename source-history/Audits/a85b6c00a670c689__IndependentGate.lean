import CannasHarness.Chapter08WeinsteinRelativeComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasWeinsteinRelativeIndependentGate
open CannasHarness.Smooth Ch08WeinsteinRelativeComplete Ch08NativeRelativeLinear
open Ch08RelativeNativeFirstJet Ch08NativeSymplecticPullback Ch08RelativeOpenMoserData
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

theorem raw_literal_original8_4 (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M) :
    weinsteinRelativeLagrangianStatement S w₀ w₁ :=
  weinstein_relative_lagrangian_theorem_8_4 S w₀ w₁

theorem raw_native_actual_open_endpoint (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ p : N,e (S.inclusion p)=S.inclusion p) ∧
      (∀ x∈e.source,Form.pullback (E := E) e w₁.form x=w₀.form x) ∧
      Nonempty ((⟨e.source,e.open_source⟩ : TopologicalSpace.Opens M)≃ₘ⟮IE,IE⟯
        (⟨e.target,e.open_target⟩ : TopologicalSpace.Opens M)) :=
  weinstein_relative_native_open_endpoint S w₀ w₁ h₀ h₁

theorem raw_native_both_open_inverse_identities (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S) :
    ∃ (e : PartialDiffeomorph IE IE M M ∞)
      (ψ : (⟨e.source,e.open_source⟩ : TopologicalSpace.Opens M)≃ₘ⟮IE,IE⟯
        (⟨e.target,e.open_target⟩ : TopologicalSpace.Opens M)),
      range S.inclusion⊆e.source∩e.target ∧
      (∀ p : N,e (S.inclusion p)=S.inclusion p) ∧
      (∀ x∈e.source,Form.pullback (E := E) e w₁.form x=w₀.form x) ∧
      (∀ x,ψ.symm (ψ x)=x) ∧ (∀ y,ψ (ψ.symm y)=y) := by
  obtain ⟨e,hi,hFix,hPB,⟨ψ⟩⟩:=weinstein_relative_native_open_endpoint S w₀ w₁ h₀ h₁
  exact ⟨e,ψ,hi,hFix,hPB,ψ.symm_apply_apply,ψ.apply_symm_apply⟩

theorem raw_empty_original_no_Nonempty [IsEmpty N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S) :
    LocallySymplectomorphicRelative S w₀ w₁ :=
  weinstein_relative_lagrangian_theorem_8_4 S w₀ w₁ h₀ h₁

theorem raw_only_original_Lagrangian_hypotheses_correct_polarity
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S) :
    ∃ e : OpenPartialHomeomorph M M,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ p : N,e (S.inclusion p)=S.inclusion p) ∧
      ContMDiffOn IE IE ∞ e e.source ∧ ContMDiffOn IE IE ∞ e.symm e.target ∧
      ∀ x∈e.source,Form.pullback (E := E) e w₁.form x=w₀.form x :=
  weinstein_relative_lagrangian_theorem_8_4 S w₀ w₁ h₀ h₁

omit [CompactSpace N] in
theorem raw_actual_symplectic_first_jet_from_original
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ p : N,e (S.inclusion p)=S.inclusion p) ∧
      ∀ p : N,Form.pullback (E := E) e w₁.form (S.inclusion p)=w₀.form (S.inclusion p) :=
  exists_actual_relative_symplectic_first_jet S w₀ w₁ h₀ h₁

omit [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_constructed_original_all_chart_SmoothAlong
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S) :
    SmoothAlongSubmanifold S (relative S g w₀ w₁ h₀ h₁) :=
  relative_smoothAlong S g w₀ w₁ h₀ h₁

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_actual_L_full_ambient_tensor_preservation
    (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S) (p : N) (u v : E) :
    Form.eval₂ w₁.form (S.inclusion p) (relative S g w₀ w₁ h₀ h₁ p u)
      (relative S g w₀ w₁ h₀ h₁ p v)=Form.eval₂ w₀.form (S.inclusion p) u v :=
  relative_preserves S g w₀ w₁ h₀ h₁ p u v

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_true_open_source_pullback_is_actual_symplectic
    (e : PartialDiffeomorph IE IE M M ∞) (w : SymplecticForm E M) :
    (sourcePullback e w).form.IsSmooth ∧ (sourcePullback e w).form.IsClosed ∧
      (sourcePullback e w).form.IsNondegenerate ∧
      ∀ p : sourceOpen e,(sourcePullback e w).form p=Form.pullback (E := E) e w.form (p:M) :=
  ⟨(sourcePullback e w).isSymplectic.1,(sourcePullback e w).isSymplectic.2.1,
    (sourcePullback e w).isSymplectic.2.2,sourcePullback_form e w⟩

omit [SigmaCompactSpace M] in
theorem raw_actual_lift_preserves_original_immersion_derivative
    (S : ClosedSubmanifold F N E M) (e : PartialDiffeomorph IE IE M M ∞)
    (hi : range S.inclusion⊆e.source) (p : N) :
    (mfderiv IF IE (sourceSubmanifold S e hi).inclusion p : F→L[ℝ]E)=mfderiv IF IE S.inclusion p :=
  Ch09OpenAmbientDerivative.lift_mfderiv_eq (sourceOpen e) S.inclusion
    (fun q=>hi (mem_range_self q)) S.closedEmbedding.1.1 p

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_native_pullback_smooth_and_closed_all_degree
    (f : M→M) (hf : ContMDiff IE IE ∞ f) (k : ℕ) (A : Form E M k)
    (hA : A.IsSmooth) (hc : A.IsClosed) :
    (Form.pullback (E := E) f A).IsSmooth ∧ (Form.pullback (E := E) f A).IsClosed :=
  ⟨pullback_smooth f hf A hA,pullback_closed f hf A hA hc⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_actual_native_open_inverse_derivative (U : TopologicalSpace.Opens M) (hn : Nonempty U)
    (x : M) (hx : x∈U) :
    (mfderiv IE IE (openInclusion (E := E) U hn).invFun x : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E :=
  openInclusion_inverse_derivative (E := E) U hn x hx

#print axioms raw_literal_original8_4
#print axioms raw_native_actual_open_endpoint
#print axioms raw_native_both_open_inverse_identities
#print axioms raw_empty_original_no_Nonempty
#print axioms raw_only_original_Lagrangian_hypotheses_correct_polarity
#print axioms raw_actual_symplectic_first_jet_from_original
#print axioms raw_constructed_original_all_chart_SmoothAlong
#print axioms raw_actual_L_full_ambient_tensor_preservation
#print axioms raw_true_open_source_pullback_is_actual_symplectic
#print axioms raw_actual_lift_preserves_original_immersion_derivative
#print axioms raw_native_pullback_smooth_and_closed_all_degree
#print axioms raw_actual_native_open_inverse_derivative
end CannasWeinsteinRelativeIndependentGate
