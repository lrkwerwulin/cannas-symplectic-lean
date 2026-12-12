import CannasHarness.Chapter08NativeCoisotropicSmooth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08CoisotropicNativeFirstJet
open Ch08NativeCoisotropicLinear Ch08NativeCoisotropicSmooth Ch13RawTwoFormPairing
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)

/-- Genuine neighborhood first jet from ORIGINAL coisotropic and
restricted-form hypotheses. The smooth linear extension and its
Whitney neighborhood realization are CONSTRUCTED, not supplied. -/
theorem exists_actual_coisotropic_first_jet [SigmaCompactSpace M]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (hc : IsCoisotropicSubmanifold S w₀)
    (hr : (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2)=
      Form.pullback (E := F) S.inclusion w₁.form) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ p : N,e (S.inclusion p)=S.inclusion p) ∧
      ∀ p : N,Form.pullback (E := E) e w₁.form (S.inclusion p)=w₀.form (S.inclusion p) := by
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IE
  let g := Ch13SmoothMetricExhaustion.smoothMetricOfExhaustion (E := E) (CompactExhaustion.choice M)
  let L := relative S g w₀ w₁ hc hr
  obtain ⟨e,hi,he⟩ := Ch08WhitneyFirstJetRealization.exists_actual_first_jet S L
    (relative_smoothAlong S g w₀ w₁ hc hr) (relative_fixes_tangent S g w₀ w₁ hc hr)
  refine ⟨e,hi,(fun p => (he p).1),?_⟩
  intro p
  let A : E→L[ℝ]E := mfderiv IE IE e (S.inclusion p)
  have hA : A=(L p).toContinuousLinearMap := (he p).2
  have hF : (show TwoForm E from w₁.form (e (S.inclusion p)))=
      (show TwoForm E from w₁.form (S.inclusion p)) :=
    congrArg (fun x : M => (show TwoForm E from w₁.form x)) (he p).1
  change (show TwoForm E from w₁.form (e (S.inclusion p))).compContinuousLinearMap A=
    (show TwoForm E from w₀.form (S.inclusion p))
  rw [hF,hA]
  apply ContinuousAlternatingMap.ext
  intro vs
  have hη : vs=![vs 0,vs 1] := by ext i; fin_cases i <;> rfl
  rw [hη]
  change (show TwoForm E from w₁.form (S.inclusion p))
    (fun i : Fin 2 => (L p) (![vs 0,vs 1] i))=
      (show TwoForm E from w₀.form (S.inclusion p)) ![vs 0,vs 1]
  have hvec : (fun i : Fin 2 => (L p) (![vs 0,vs 1] i))=![L p (vs 0),L p (vs 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec]
  exact relative_preserves S g w₀ w₁ hc hr p (vs 0) (vs 1)

#print axioms exists_actual_coisotropic_first_jet
end CannasHarness.Smooth.Ch08CoisotropicNativeFirstJet
