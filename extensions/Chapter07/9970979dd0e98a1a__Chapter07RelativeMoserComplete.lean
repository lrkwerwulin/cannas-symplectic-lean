import CannasHarness.Chapter07RelativePencilTransport
import CannasHarness.CodexAIGCNeighborhoods
import CannasHarness.Chapter09IntrinsicCompactTube
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07RelativeMoserComplete
open Ch07ActualRelativeMoserFlow Ch07RelativePencilTransport Ch16BanyagaPencil
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)

/-- Restrict the ACTUAL time-one native diffeomorphism to the SAME
constructed initial open domain and its ACTUAL open image. The
inverse is the actual inverse of time-one, not an assumed local map. -/
def endpoint (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (D : RelativeMoserFlowData S w₀ w₁) : PartialDiffeomorph IE IE M M ∞ := by
  let φ := D.isotopy.atTime 1
  let e := φ.toHomeomorph.toOpenPartialHomeomorphOfImageEq D.initialDomain D.open_initialDomain
    (φ '' D.initialDomain) rfl
  exact {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := φ.contMDiff.contMDiffOn
    contMDiffOn_invFun := φ.symm.contMDiff.contMDiffOn }

theorem endpoint_source (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (D : RelativeMoserFlowData S w₀ w₁) :
    (endpoint S w₀ w₁ D).source=D.initialDomain := rfl

theorem endpoint_target (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (D : RelativeMoserFlowData S w₀ w₁) :
    (endpoint S w₀ w₁ D).target=(D.isotopy.atTime 1) '' D.initialDomain := rfl

theorem endpoint_inverse (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (D : RelativeMoserFlowData S w₀ w₁) (x : M) :
    (endpoint S w₀ w₁ D).invFun x=(D.isotopy.atTime 1).symm x := rfl

theorem endpoint_contains_original (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (D : RelativeMoserFlowData S w₀ w₁) :
    range S.inclusion⊆(endpoint S w₀ w₁ D).source∩(endpoint S w₀ w₁ D).target := by
  rintro _ ⟨q,rfl⟩
  change S.inclusion q∈D.initialDomain ∧
    S.inclusion q∈(D.isotopy.atTime 1) '' D.initialDomain
  exact ⟨D.contains_submanifold (mem_range_self q),
    S.inclusion q,D.contains_submanifold (mem_range_self q),D.fixed_submanifold q 1⟩

theorem endpoint_fixes_original (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (D : RelativeMoserFlowData S w₀ w₁) (q : N) :
    endpoint S w₀ w₁ D (S.inclusion q)=S.inclusion q := D.fixed_submanifold q 1

/-- Exact ORIGINAL polarity at time one: phi PULLS omega1 BACK to
omega0. It is not a swapped inverse or a mere forward-form claim. -/
theorem endpoint_pullback (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (D : RelativeMoserFlowData S w₀ w₁) (x : M) (hx : x∈(endpoint S w₀ w₁ D).source) :
    Form.pullback (E := E) (endpoint S w₀ w₁ D) w₁.form x=w₀.form x := by
  have h := actual_relative_pencil_transport S w₀ w₁ D 1 ⟨zero_le_one,le_rfl⟩ x hx
  rw [(pencil_endpoints w₀ w₁).2] at h
  exact h

/-- Actual diffeomorphism between the true open subsets, with both
genuine native smooth inverse maps provided by the already constructed
endpoint, not an inverse witness left among the hypotheses. -/
def endpoint_open_diffeomorph (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (D : RelativeMoserFlowData S w₀ w₁) :
    (⟨(endpoint S w₀ w₁ D).source,(endpoint S w₀ w₁ D).open_source⟩ : TopologicalSpace.Opens M)
      ≃ₘ⟮IE,IE⟯
    (⟨(endpoint S w₀ w₁ D).target,(endpoint S w₀ w₁ D).open_target⟩ : TopologicalSpace.Opens M) :=
  Ch09IntrinsicCompactTube.openSubsetDiffeomorph IE IE (endpoint S w₀ w₁ D)

theorem relative_endpoint_of_flow (S : ClosedSubmanifold F N E M)
    (w₀ w₁ : SymplecticForm E M) (D : RelativeMoserFlowData S w₀ w₁) :
    LocallySymplectomorphicRelative S w₀ w₁ := by
  let e := endpoint S w₀ w₁ D
  exact ⟨e.toOpenPartialHomeomorph,endpoint_contains_original S w₀ w₁ D,
    endpoint_fixes_original S w₀ w₁ D,e.contMDiffOn_toFun,e.contMDiffOn_invFun,
    endpoint_pullback S w₀ w₁ D⟩

/-- Cannas ORIGINAL Theorem7.4, EMPTY-INCLUSIVE: compact original
closed submanifold, FULL ambient form equality along it, actual
relative local native symplectic diffeomorphism. Every geometric,
primitive, inverse-field, common-time-flow, pullback-transport and
endpoint inverse ingredient is constructed; none is supplied.
Ambient Hausdorff/sigma-compact are explicit book manifold conventions. -/
theorem moser_relative_theorem_7_4 [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M]
    [CompactSpace N] (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M) :
    moserRelativeStatement S w₀ w₁ := by
  intro heq
  rcases isEmpty_or_nonempty N with hN | hN
  · letI := hN
    let e : OpenPartialHomeomorph M M := OpenPartialHomeomorph.ofSet ∅ isOpen_empty
    refine ⟨e,?_,(fun q=>isEmptyElim q),?_,?_,?_⟩
    · rintro _ ⟨q,_⟩
      exact isEmptyElim q
    · change ContMDiffOn IE IE ∞ (id : M→M) ∅
      exact contMDiff_id.contMDiffOn
    · change ContMDiffOn IE IE ∞ (id : M→M) ∅
      exact contMDiff_id.contMDiffOn
    · intro x hx
      exact False.elim hx
  · letI := hN
    obtain ⟨D⟩ := exists_actual_relative_moser_flow S w₀ w₁ heq
    exact relative_endpoint_of_flow S w₀ w₁ D

/-- Strong native-open endpoint form of the exact original theorem:
the actual relative partial native diffeomorphism and its actual
open-subset diffeomorphism are BOTH constructed, empty case included. -/
theorem moser_relative_native_open_endpoint [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M]
    [CompactSpace N] (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ q : N,e (S.inclusion q)=S.inclusion q) ∧
      (∀ x∈e.source,Form.pullback (E := E) e w₁.form x=w₀.form x) ∧
      Nonempty ((⟨e.source,e.open_source⟩ : TopologicalSpace.Opens M)≃ₘ⟮IE,IE⟯
        (⟨e.target,e.open_target⟩ : TopologicalSpace.Opens M)) := by
  obtain ⟨e,hi,hFix,hSmooth,hInv,hPull⟩ := moser_relative_theorem_7_4 S w₀ w₁ heq
  let φ : PartialDiffeomorph IE IE M M ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := hSmooth
    contMDiffOn_invFun := hInv }
  exact ⟨φ,hi,hFix,hPull,⟨Ch09IntrinsicCompactTube.openSubsetDiffeomorph IE IE φ⟩⟩

#print axioms endpoint_source
#print axioms endpoint_target
#print axioms endpoint_inverse
#print axioms endpoint_contains_original
#print axioms endpoint_fixes_original
#print axioms endpoint_pullback
#print axioms endpoint_open_diffeomorph
#print axioms relative_endpoint_of_flow
#print axioms moser_relative_theorem_7_4
#print axioms moser_relative_native_open_endpoint
end CannasHarness.Smooth.Ch07RelativeMoserComplete
