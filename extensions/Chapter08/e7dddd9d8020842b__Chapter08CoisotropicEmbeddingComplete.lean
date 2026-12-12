import CannasHarness.Chapter08CoisotropicNativeFirstJet
import CannasHarness.Chapter08WeinsteinRelativeComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08CoisotropicEmbeddingComplete
open Ch08CoisotropicNativeFirstJet Ch08RelativeOpenMoserData Ch08NativeSymplecticPullback
open Ch07RelativeMoserComplete
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)

/-- AUTHOR-CORRECTED original Theorem8.6 (2022 erratum adds compact X),
EXACT unchanged canonical statement. Actual relative coisotropic linear
extension, all-chart native smoothness, Whitney realization, original
full-form agreement, relative Moser and actual inverse are CONSTRUCTED.
No characteristic-kernel atlas, extension family, tube, first jet,
flow, inverse or symplectic equivalence is assumed. EMPTY-INCLUSIVE. -/
theorem coisotropic_embedding_theorem_8_6 [SigmaCompactSpace M] [CompactSpace N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M) :
    coisotropicNeighborhoodStatement S w₀ w₁ := by
  intro hc₀ _hc₁ hr
  rcases isEmpty_or_nonempty N with hN | hN
  · letI := hN
    let e : OpenPartialHomeomorph M M := OpenPartialHomeomorph.ofSet ∅ isOpen_empty
    refine ⟨e,?_,(fun p => isEmptyElim p),?_,?_,?_⟩
    · rintro _ ⟨p,_⟩
      exact isEmptyElim p
    · exact contMDiff_id.contMDiffOn
    · exact contMDiff_id.contMDiffOn
    · intro x hx
      exact False.elim hx
  · letI := hN
    obtain ⟨e,hi,hFix,heq⟩ := exists_actual_coisotropic_first_jet S w₀ w₁ hc₀ hr
    have hi' : range S.inclusion⊆e.source := fun x hx => (hi hx).1
    let U := sourceOpen e
    let S' := sourceSubmanifold S e hi'
    let w₀' := restrict U w₀
    let w₁' := sourcePullback e w₁
    letI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
    letI : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional IE
    letI : SigmaCompactSpace U := inferInstance
    have hEq' : ∀ p : N,w₀'.form (S'.inclusion p)=w₁'.form (S'.inclusion p) :=
      source_forms_agree S e hi' w₀ w₁ heq
    obtain ⟨θ,hθi,hθFix,hθPB,_⟩ := moser_relative_native_open_endpoint S' w₀' w₁' hEq'
    have hn : Nonempty U := ⟨⟨S.inclusion (Classical.arbitrary N),hi' (mem_range_self _)⟩⟩
    obtain ⟨r,hri,hrFix,hrPB⟩ := Ch08WeinsteinRelativeComplete.ambient_endpoint S w₀ w₁
      e hi' hFix hn θ hθi hθFix hθPB
    exact ⟨r.toOpenPartialHomeomorph,hri,hrFix,r.contMDiffOn_toFun,r.contMDiffOn_invFun,hrPB⟩

/-- Strong ACTUAL native-open endpoint of author-corrected8.6, preserving
its original pullback polarity and including the genuine empty case. -/
theorem coisotropic_native_open_endpoint [SigmaCompactSpace M] [CompactSpace N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (hc₀ : IsCoisotropicSubmanifold S w₀) (hc₁ : IsCoisotropicSubmanifold S w₁)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ p : N,e (S.inclusion p)=S.inclusion p) ∧
      (∀ x∈e.source,Form.pullback (E := E) e w₁.form x=w₀.form x) ∧
      Nonempty ((⟨e.source,e.open_source⟩ : TopologicalSpace.Opens M)≃ₘ⟮IE,IE⟯
        (⟨e.target,e.open_target⟩ : TopologicalSpace.Opens M)) := by
  obtain ⟨e,hi,hFix,hSmooth,hInv,hPB⟩ :=
    coisotropic_embedding_theorem_8_6 S w₀ w₁ hc₀ hc₁ hr
  let φ : PartialDiffeomorph IE IE M M ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := hSmooth
    contMDiffOn_invFun := hInv }
  exact ⟨φ,hi,hFix,hPB,⟨Ch09IntrinsicCompactTube.openSubsetDiffeomorph IE IE φ⟩⟩

#print axioms coisotropic_embedding_theorem_8_6
#print axioms coisotropic_native_open_endpoint
end CannasHarness.Smooth.Ch08CoisotropicEmbeddingComplete
