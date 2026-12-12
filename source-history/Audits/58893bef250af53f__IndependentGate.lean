import CannasHarness.Chapter08CoisotropicEmbeddingComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasCoisotropicRaw
open CannasHarness.Smooth
open Ch08CoisotropicEmbeddingComplete Ch08NativeCoisotropicLinear
section Native
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N] [CompactSpace N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- Exact UNCHANGED canonical author-corrected8.6, not a wrapper
assuming a smooth relative extension or a coisotropic normal model. -/
theorem raw_corrected_literal (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M) :
    coisotropicNeighborhoodStatement S w₀ w₁ := coisotropic_embedding_theorem_8_6 S w₀ w₁

/-- All original hypotheses and the complete actual local inverse
conclusion appear literally, with no half-dimensional/Lagrangian condition. -/
theorem raw_expanded (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (hc₀ : IsCoisotropicSubmanifold S w₀) (hc₁ : IsCoisotropicSubmanifold S w₁)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) :
    ∃ e : OpenPartialHomeomorph M M,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ p : N,e (S.inclusion p)=S.inclusion p) ∧
      ContMDiffOn IE IE ∞ e e.source ∧ ContMDiffOn IE IE ∞ e.symm e.target ∧
      ∀ p∈e.source,Form.pullback (E := E) e w₁.form p=w₀.form p :=
  coisotropic_embedding_theorem_8_6 S w₀ w₁ hc₀ hc₁ hr

theorem raw_native_endpoint (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (hc₀ : IsCoisotropicSubmanifold S w₀) (hc₁ : IsCoisotropicSubmanifold S w₁)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ p : N,e (S.inclusion p)=S.inclusion p) ∧
      (∀ x∈e.source,Form.pullback (E := E) e w₁.form x=w₀.form x) ∧
      Nonempty ((⟨e.source,e.open_source⟩ : TopologicalSpace.Opens M)≃ₘ⟮IE,IE⟯
        (⟨e.target,e.open_target⟩ : TopologicalSpace.Opens M)) :=
  coisotropic_native_open_endpoint S w₀ w₁ hc₀ hc₁ hr

theorem raw_empty [IsEmpty N] (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M) :
    coisotropicNeighborhoodStatement S w₀ w₁ := coisotropic_embedding_theorem_8_6 S w₀ w₁

omit [CompactSpace N] in
/-- Metric and first jet are CONSTRUCTED, not hypotheses. -/
theorem raw_actual_first_jet (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (hc₀ : IsCoisotropicSubmanifold S w₀)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ p : N,e (S.inclusion p)=S.inclusion p) ∧
      ∀ p : N,Form.pullback (E := E) e w₁.form (S.inclusion p)=w₀.form (S.inclusion p) :=
  Ch08CoisotropicNativeFirstJet.exists_actual_coisotropic_first_jet S w₀ w₁ hc₀ hr

omit [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_actual_allchart_smooth (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M) (hc₀ : IsCoisotropicSubmanifold S w₀)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) :
    SmoothAlongSubmanifold S (relative S g w₀ w₁ hc₀ hr) :=
  Ch08NativeCoisotropicSmooth.relative_smoothAlong S g w₀ w₁ hc₀ hr

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_actual_tangent_fixed (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M) (hc₀ : IsCoisotropicSubmanifold S w₀)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) (p : N) (u : F) :
    relative S g w₀ w₁ hc₀ hr p (nativeD S p u)=nativeD S p u :=
  relative_fixes_tangent S g w₀ w₁ hc₀ hr p u

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace N] in
theorem raw_actual_pairing_preserved (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M) (hc₀ : IsCoisotropicSubmanifold S w₀)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) (p : N) (u v : E) :
    Form.eval₂ w₁.form (S.inclusion p) (relative S g w₀ w₁ hc₀ hr p u)
      (relative S g w₀ w₁ hc₀ hr p v)=Form.eval₂ w₀.form (S.inclusion p) u v :=
  relative_preserves S g w₀ w₁ hc₀ hr p u v
end Native

section Algebra
open Ch08CoisotropicRelativeAlgebra Ch08CoisotropicRelativeOperators Ch08CoisotropicRelativeCovariance
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Generic genuine extension in arbitrary coisotropic dimension;
there is NO half-dimensional or isotropic-subspace premise. -/
theorem raw_coisotropic_extension (A B : Pairing E) (P : E→L[ℝ]E) (T : Submodule ℝ E)
    (hAi : A.IsInvertible) (hBi : B.IsInvertible)
    (hAsk : ∀ u v : E,A u v = -A v u) (hBsk : ∀ u v : E,B u v = -B v u)
    (hP : ∀ x : E,P x∈T) (hPt : ∀ x∈T,P x=x)
    (hr : ∀ u∈T,∀ v∈T,A u v=B u v)
    (hc : ∀ u : E,(∀ v∈T,A u v=0)→u∈T) :
    ∃ L : E≃L[ℝ]E,(∀ t∈T,L t=t) ∧ ∀ u v,B (L u) (L v)=A u v := by
  let L := relativeEquiv A B P T hAi hBi hAsk hBsk hP hPt hr hc
  have hL : L.toContinuousLinearMap=relativeMap A B P := relativeEquiv_map _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨L,?_,?_⟩
  · intro t ht
    change L.toContinuousLinearMap t=t
    rw [hL]
    exact relativeMap_fixed A B P T hBi hAsk hBsk hP hPt hr t ht
  · intro u v
    change B (L.toContinuousLinearMap u) (L.toContinuousLinearMap v)=_
    rw [hL]
    exact relativeMap_preserves A B P T hAi hBi hAsk hBsk hP hPt hr hc u v

omit [FiniteDimensional ℝ E] in
theorem raw_arbitrary_frame (A B : Pairing E) (P : E→L[ℝ]E)
    (hA : A.IsInvertible) (hB : B.IsInvertible) (e : E≃L[ℝ]E) (u : E) :
    e (relativeMap (pull A e) (pull B e) (conjugate P e) u)=relativeMap A B P (e u) :=
  relativeMap_covariance A B P hA hB e u

theorem raw_smooth_parameter {D H X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] {I : ModelWithCorners ℝ D H} [TopologicalSpace X] [ChartedSpace H X]
    {A B : X→Pairing E} {P : X→E→L[ℝ]E} {x : X}
    (hA : ContMDiffAt I 𝓘(ℝ,Pairing E) ∞ A x)
    (hB : ContMDiffAt I 𝓘(ℝ,Pairing E) ∞ B x)
    (hP : ContMDiffAt I 𝓘(ℝ,E→L[ℝ]E) ∞ P x)
    (hAi : (A x).IsInvertible) (hBi : (B x).IsInvertible) :
    ContMDiffAt I 𝓘(ℝ,E→L[ℝ]E) ∞ (fun q => relativeMap (A q) (B q) (P q)) x :=
  relativeMap_smooth hA hB hP hAi hBi

omit [FiniteDimensional ℝ E] in
/-- Full ambient T is coisotropic but is not Lagrangian in positive
dimension: the actual canonical extension is literally identity. -/
theorem raw_full_space (A : Pairing E) (hA : A.IsInvertible)
    (hsk : ∀ u v : E,A u v = -A v u) :
    relativeMap A A (ContinuousLinearMap.id ℝ E)=ContinuousLinearMap.id ℝ E := by
  ext u
  exact relativeMap_fixed A A (ContinuousLinearMap.id ℝ E) ⊤ hA hsk hsk
    (fun _ => Submodule.mem_top) (fun _ _ => rfl) (fun _ _ _ _ => rfl) u Submodule.mem_top
end Algebra
#print axioms raw_corrected_literal
#print axioms raw_expanded
#print axioms raw_native_endpoint
#print axioms raw_empty
#print axioms raw_actual_first_jet
#print axioms raw_actual_allchart_smooth
#print axioms raw_actual_tangent_fixed
#print axioms raw_actual_pairing_preserved
#print axioms raw_coisotropic_extension
#print axioms raw_arbitrary_frame
#print axioms raw_smooth_parameter
#print axioms raw_full_space
end CannasCoisotropicRaw
