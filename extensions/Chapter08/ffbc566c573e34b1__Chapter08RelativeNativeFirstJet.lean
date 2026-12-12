import CannasHarness.Chapter08NativeRelativeLinear
import CannasHarness.Chapter08WhitneyFirstJetRealization
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08RelativeNativeFirstJet
open Ch09NormalChartMetric Ch09NormalChartData Ch08SmoothPrescribedNormalMap Ch08NativeRelativeLinear
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "HOM" => Bundle.TotalSpace (E→L[ℝ]E)
  (fun p : M=>TangentSpace IE p→L[ℝ]TangentSpace IE p)
local notation "IH" => ModelWithCorners.prod IE 𝓘(ℝ,E→L[ℝ]E)

def homPoint (S : ClosedSubmanifold F N E M) (L : N→(E≃L[ℝ]E)) (q : N) : HOM :=
  ⟨S.inclusion q,(L q).toContinuousLinearMap⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem hom_coefficients (S : ClosedSubmanifold F N E M) (L : N→(E≃L[ℝ]E))
    (x : M) (q : N) (hq : S.inclusion q∈(chartAt E x).source) :
    ((trivializationAt (E→L[ℝ]E)
      (fun p : M=>TangentSpace IE p→L[ℝ]TangentSpace IE p) x) (homPoint S L q)).2=
      coefficients S L x q := by
  change (show E→L[ℝ]E from (trivializationAt E (TangentSpace IE) x).continuousLinearMapAt ℝ (S.inclusion q)).comp
    ((L q).toContinuousLinearMap.comp
      (show E→L[ℝ]E from (trivializationAt E (TangentSpace IE) x).symmL ℝ (S.inclusion q)))=_
  rw [chartFrame_forward x (S.inclusion q) hq,chartFrame_symmL x (S.inclusion q) hq]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
/-- Centered original coordinate smoothness proves a real smooth map
into the native Hom(TM,TM) bundle. No smooth ambient linear family is
quietly substituted for the original coordinate condition. -/
theorem homPoint_smooth_of_centered (S : ClosedSubmanifold F N E M) (L : N→(E≃L[ℝ]E))
    (hC : ∀ p : N,ContMDiffAt IF 𝓘(ℝ,E→L[ℝ]E) ∞ (coefficients S L (S.inclusion p)) p) :
    ContMDiff IF IH ∞ (homPoint S L) := by
  intro p
  apply (contMDiffAt_hom_bundle (IB := IE) (IM := IF) (n := ∞) (homPoint S L)).mpr
  refine ⟨S.closedEmbedding.1.1.contMDiffAt,?_⟩
  apply (hC p).congr_of_eventuallyEq
  have hnear : ∀ᶠ q : N in 𝓝 p,S.inclusion q∈(chartAt E (S.inclusion p)).source :=
    S.closedEmbedding.1.1.continuous.continuousAt.preimage_mem_nhds
      ((chartAt E (S.inclusion p)).open_source.mem_nhds (mem_chart_source E (S.inclusion p)))
  filter_upwards [hnear] with q hq
  exact hom_coefficients S L (S.inclusion p) q hq

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
/-- A genuine native smooth Hom-bundle family gives EXACT original
SmoothAlong in EVERY original ambient chart, not just chosen centered
charts. Smooth native Hom trivializations supply the actual changes. -/
theorem smoothAlong_of_homPoint (S : ClosedSubmanifold F N E M) (L : N→(E≃L[ℝ]E))
    (hH : ContMDiff IF IH ∞ (homPoint S L)) : SmoothAlongSubmanifold S L := by
  intro x
  dsimp only
  intro p hp
  let t:=trivializationAt (E→L[ℝ]E)
    (fun q : M=>TangentSpace IE q→L[ℝ]TangentSpace IE q) x
  have hsrc : homPoint S L p∈t.source := by
    change S.inclusion p∈(trivializationAt E (TangentSpace IE) x).baseSet∩
      (trivializationAt E (TangentSpace IE) x).baseSet
    have hp' : S.inclusion p∈(chartAt E x).source := hp
    constructor <;> simpa only [TangentBundle.trivializationAt_baseSet] using hp'
  have hT : ContMDiffAt IH ((IE).prod 𝓘(ℝ,E→L[ℝ]E)) ∞ t (homPoint S L p) :=
    (t.contMDiffOn (IB := IE) (n := ∞)).contMDiffAt (t.open_source.mem_nhds hsrc)
  have hK := (hT.comp p (hH p)).snd
  apply ContMDiffAt.contMDiffWithinAt (hK.congr_of_eventuallyEq ?_)
  have hnear : ∀ᶠ q : N in 𝓝 p,S.inclusion q∈(chartAt E x).source :=
    S.closedEmbedding.1.1.continuous.continuousAt.preimage_mem_nhds
      ((chartAt E x).open_source.mem_nhds hp)
  filter_upwards [hnear] with q hq
  exact (hom_coefficients S L x q hq).symm

theorem relative_smoothAlong (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S) :
    SmoothAlongSubmanifold S (relative S g w₀ w₁ h₀ h₁) :=
  smoothAlong_of_homPoint S _ (homPoint_smooth_of_centered S _
    (relative_centered_smooth S g w₀ w₁ h₀ h₁))

/-- Actual native neighborhood first jet with FULL ambient equality of
pulled-back original forms on S. It is constructed from two original
Lagrangian structures, not supplied as a symplectic extension witness.
The final relative Moser assembly on true open forms is separate. -/
theorem exists_actual_relative_symplectic_first_jet [SigmaCompactSpace M]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (h₀ : IsLagrangianSubmanifold w₀ S) (h₁ : IsLagrangianSubmanifold w₁ S) :
    ∃ e : PartialDiffeomorph IE IE M M ∞,
      range S.inclusion⊆e.source∩e.target ∧
      (∀ p : N,e (S.inclusion p)=S.inclusion p) ∧
      ∀ p : N,Form.pullback (E := E) e w₁.form (S.inclusion p)=w₀.form (S.inclusion p) := by
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IE
  let g:=Ch13SmoothMetricExhaustion.smoothMetricOfExhaustion (E := E) (CompactExhaustion.choice M)
  let L:=relative S g w₀ w₁ h₀ h₁
  obtain ⟨e,hi,he⟩:=Ch08WhitneyFirstJetRealization.exists_actual_first_jet S L
    (relative_smoothAlong S g w₀ w₁ h₀ h₁)
    (relative_fixes_tangent S g w₀ w₁ h₀ h₁)
  refine ⟨e,hi,(fun p=>(he p).1),?_⟩
  intro p
  let A : E→L[ℝ]E := mfderiv IE IE e (S.inclusion p)
  have hA : A=(L p).toContinuousLinearMap := (he p).2
  have hF : (show Ch13RawTwoFormPairing.TwoForm E from w₁.form (e (S.inclusion p)))=
      (show Ch13RawTwoFormPairing.TwoForm E from w₁.form (S.inclusion p)) :=
    congrArg (fun x : M=>(show Ch13RawTwoFormPairing.TwoForm E from w₁.form x)) (he p).1
  apply ContinuousAlternatingMap.ext
  intro vs
  have hv : (vs : Fin 2→E)=![vs 0,vs 1] := by funext i;fin_cases i <;>rfl
  change (show Ch13RawTwoFormPairing.TwoForm E from w₁.form (e (S.inclusion p)))
    (fun i : Fin 2=>A (vs i))=(show Ch13RawTwoFormPairing.TwoForm E from w₀.form (S.inclusion p)) vs
  rw [hF,hv,hA]
  have hvec : (fun i : Fin 2=>(L p) (![vs 0,vs 1] i))=![L p (vs 0),L p (vs 1)] := by
    funext i
    fin_cases i <;>rfl
  change (show Ch13RawTwoFormPairing.TwoForm E from w₁.form (S.inclusion p))
    (fun i : Fin 2=>(L p) (![vs 0,vs 1] i))=_
  rw [hvec]
  exact relative_preserves S g w₀ w₁ h₀ h₁ p (vs 0) (vs 1)

#print axioms hom_coefficients
#print axioms homPoint_smooth_of_centered
#print axioms smoothAlong_of_homPoint
#print axioms relative_smoothAlong
#print axioms exists_actual_relative_symplectic_first_jet
end CannasHarness.Smooth.Ch08RelativeNativeFirstJet
