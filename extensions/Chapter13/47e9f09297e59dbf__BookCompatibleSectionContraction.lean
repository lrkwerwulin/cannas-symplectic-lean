import CannasHarness.CodexAIGCChapter13CompatibleSections
import CannasHarness.BookCor12_7_9
import CannasHarness.BookProp12_8
import Mathlib.Topology.Homotopy.Basic

/-! # Cannas §13.1: contraction of the genuine space of compatible sections
Print p.74 / PDF82 b003 and b006. This uses the ambient compact-open
topology of actual sections of the literal compatible total space, not
a pointwise topology or a C^∞ mapping-space topology. Joint evaluation,
actual tangent-bundle coordinates and invertibility of the Cayley
denominator give continuity in the moving compatible structure and time.
The full compatible subbundle local-triviality construction is separate. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Bundle Set Filter Topology
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.BookCompatibleSectionContraction

open Ch13Sections BookCor12_7_9 BookProp12_8 BookCompatibleFiberCayley
  BookCayleyFamily BookTwoFormLinearClassification BookSymplecticLocalGauge

section RationalContinuity

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace X]

/-- The operator formula is continuous at any invertible denominator,
even when its input parameter type is not a normed space. -/
private theorem continuousAt_cayley {A B : X → Operator V} {t : X → ℝ} {x : X}
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) (ht : ContinuousAt t x)
    (hD : (cayleyDenom (A x) (B x) (t x)).IsInvertible) :
    ContinuousAt (fun z => cayleyContraction (A z) (B z) (t z)) x := by
  let Q (z : X) := relativePositive (A z) (B z)
  let D (z : X) := cayleyDenom (A z) (B z) (t z)
  let N (z : X) := cayleyNumer (A z) (B z) (t z)
  have hQ : ContinuousAt Q x := (hA.clm_comp hB).neg
  have h₂ : ContinuousAt (fun z => (2 : ℝ) - t z) x := continuousAt_const.sub ht
  have hI : ContinuousAt (fun _ : X => ContinuousLinearMap.id ℝ V) x := continuousAt_const
  have hDc : ContinuousAt D x := (ht.smul hQ).add (h₂.smul hI)
  have hNc : ContinuousAt N x := (h₂.smul hQ).add (ht.smul hI)
  have hInv : ContinuousAt (fun z => (D z).inverse) x :=
    (hD.contDiffAt_map_inverse (n := ∞)).continuousAt.comp (f := D) hDc
  exact hA.clm_comp (hNc.clm_comp hInv)

end RationalContinuity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)

/-- The actual compatible structure on a manifold, not just a bare
continuous tangent endomorphism, throughout the contraction. -/
def sectionCayleyContraction (w : SymplecticForm E M) (A : Ch13CompatibleSections w)
    (z : unitInterval × Ch13CompatibleSections w) : Ch13CompatibleSections w :=
  ⟨clampedCayleyPath w z.2.property A.property z.1,
    clampedCayleyPath_compatible w z.2.property A.property z.1⟩

theorem sectionCayleyContraction_zero (w : SymplecticForm E M)
    (A B : Ch13CompatibleSections w) : sectionCayleyContraction w A (0,B) = B :=
  Subtype.ext (clampedCayleyPath_zero w B.property A.property)

theorem sectionCayleyContraction_one (w : SymplecticForm E M)
    (A B : Ch13CompatibleSections w) : sectionCayleyContraction w A (1,B) = A :=
  Subtype.ext (clampedCayleyPath_one w B.property A.property)

private def endCoord (a q : M) (D : TangentSpace IE q →L[ℝ] TangentSpace IE q) : Operator E :=
  ContinuousLinearMap.inCoordinates E (TangentSpace IE) E (TangentSpace IE) a q a q D

omit [FiniteDimensional ℝ E] in
private def tangentTrivEquiv (a q : M) (hq : q ∈ (chartAt E a).source) : E ≃L[ℝ] E :=
  (trivializationAt E (TangentSpace IE) a).continuousLinearEquivAt ℝ q hq

omit [FiniteDimensional ℝ E] in
private theorem endCoord_conjugation (a q : M)
    (D : TangentSpace IE q →L[ℝ] TangentSpace IE q) (hq : q ∈ (chartAt E a).source) :
    endCoord a q D = conjugation (tangentTrivEquiv a q hq) (show Operator E from D) := by
  have hs : q ∈ (trivializationAt E (TangentSpace IE) a).baseSet := hq
  exact ContinuousLinearMap.inCoordinates_eq hs hs

private theorem endpoint_mem (w : SymplecticForm E M) (A : Ch13CompatibleSections w) (q : M) :
    (show Operator E from A.val.endomorphism q) ∈
      compatibleSet (asBilinear (show TwoForm E from w.form q)) := by
  rw [bookCompatibleFiber_eq w q]
  obtain ⟨g,hg⟩ := A.property
  refine ⟨A.val.square_neg q, ?_, ?_⟩
  · intro u v
    exact (hg q u v).symm.trans (((g.metric q).symmetric u v).trans (hg q v u))
  · intro u hu
    exact (hg q u u) ▸ (g.metric q).positive u hu

private theorem contraction_fiber (w : SymplecticForm E M) (A : Ch13CompatibleSections w)
    (z : unitInterval × Ch13CompatibleSections w) (q : M) :
    (show Operator E from (sectionCayleyContraction w A z).val.endomorphism q) =
      cayleyContraction (show Operator E from A.val.endomorphism q)
        (show Operator E from z.2.val.endomorphism q) z.1 := by
  let C : Operator E := A.val.endomorphism q
  let D : Operator E := z.2.val.endomorphism q
  change cayleyContraction C D (max 0 (min (z.1 : ℝ) 1)) = cayleyContraction C D z.1
  rw [min_eq_left z.1.property.2, max_eq_right z.1.property.1]

private theorem contraction_inCoordinates (w : SymplecticForm E M)
    (A : Ch13CompatibleSections w) (z : unitInterval × Ch13CompatibleSections w)
    (a q : M) (hq : q ∈ (chartAt E a).source) :
    endCoord (E := E) a q ((sectionCayleyContraction w A z).val.endomorphism q) =
      cayleyContraction (endCoord a q (A.val.endomorphism q))
        (endCoord a q (z.2.val.endomorphism q)) z.1 := by
  let d := tangentTrivEquiv a q hq
  let C : Operator E := A.val.endomorphism q
  let D : Operator E := z.2.val.endomorphism q
  calc
    _ = conjugation d (show Operator E from (sectionCayleyContraction w A z).val.endomorphism q) :=
      endCoord_conjugation a q _ hq
    _ = conjugation d (cayleyContraction C D z.1) :=
      congrArg (fun L : Operator E => conjugation d L) (contraction_fiber w A z q)
    _ = cayleyContraction (conjugation d C) (conjugation d D) z.1 :=
      conjugation_cayleyContraction d C D z.1
    _ = _ := congrArg₂ (fun U V : Operator E => cayleyContraction U V z.1)
      (endCoord_conjugation a q (A.val.endomorphism q) hq).symm
      (endCoord_conjugation a q (z.2.val.endomorphism q) hq).symm

private theorem denominator_inCoordinates (w : SymplecticForm E M)
    (A : Ch13CompatibleSections w) (z : unitInterval × Ch13CompatibleSections w)
    (a q : M) (hq : q ∈ (chartAt E a).source) :
    (cayleyDenom (endCoord a q (A.val.endomorphism q))
      (endCoord a q (z.2.val.endomorphism q)) z.1).IsInvertible := by
  rw [endCoord_conjugation _ _ _ hq, endCoord_conjugation _ _ _ hq,
    ← conjugation_cayleyDenom, conjugation_isInvertible]
  exact cayleyDenom_isInvertible (asBilinear (show TwoForm E from w.form q))
    (endpoint_mem w A q) (endpoint_mem w z.2 q) z.1.property

omit [FiniteDimensional ℝ E] in
private theorem complex_eq_of_endomorphism {A B : AlmostComplexStructure E M}
    (h : A.endomorphism = B.endomorphism) : A = B := by
  cases A
  cases B
  cases h
  rfl

theorem sectionCayleyContraction_fixed (w : SymplecticForm E M)
    (A : Ch13CompatibleSections w) (t : unitInterval) : sectionCayleyContraction w A (t,A) = A := by
  apply Subtype.ext
  apply complex_eq_of_endomorphism
  funext q
  let D : Operator E := A.val.endomorphism q
  change (show Operator E from (sectionCayleyContraction w A (t,A)).val.endomorphism q) = D
  exact (contraction_fiber w A (t,A) q).trans
    (cayleyContraction_fixed (asBilinear (show TwoForm E from w.form q))
      (endpoint_mem w A q) t.property)

/-- Joint continuity as an actual total tangent-endomorphism-bundle
section, with both the compatible structure and time moving. -/
theorem sectionCayleyContraction_jointTotal (w : SymplecticForm E M)
    (A : Ch13CompatibleSections w) :
    letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
    Continuous (fun z : (unitInterval × Ch13CompatibleSections w) × M =>
      tangentEndSection (sectionCayleyContraction w A z.1).val z.2) := by
  let S := Ch13CompatibleSections w
  letI : TopologicalSpace S := ch13CompatibleSectionsTopology w
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H := E) (M := M)
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P := (unitInterval × S) × M
  let F (z : P) : TangentEndBundle E M :=
    tangentEndSection (sectionCayleyContraction w A z.1).val z.2
  let evalEnd (z : S × M) : TangentEndBundle E M :=
    (ch13ContinuousSection w z.1 z.2).val
  have hSec : Continuous (ch13ContinuousSection w) := continuous_induced_dom
  have hEvalSub : Continuous (fun z : S × M => ch13ContinuousSection w z.1 z.2) :=
    continuous_eval.comp (hSec.prodMap continuous_id)
  have hEvalEnd : Continuous evalEnd := hEvalSub.subtype_val
  let X₀ (z : P) : TangentEndBundle E M := evalEnd (A,z.2)
  let X₁ (z : P) : TangentEndBundle E M := evalEnd (z.1.2,z.2)
  have hX₀ : Continuous X₀ := hEvalEnd.comp (continuous_const.prodMk continuous_snd)
  have hX₁ : Continuous X₁ :=
    hEvalEnd.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  let t (z : P) : ℝ := z.1.1
  have ht : Continuous t := (continuous_fst.comp continuous_fst).subtype_val
  change Continuous F
  apply continuous_iff_continuousAt.mpr
  intro x
  let a := x.2
  let T₀ (z : P) := endCoord a z.2 (A.val.endomorphism z.2)
  let T₁ (z : P) := endCoord a z.2 (z.1.2.val.endomorphism z.2)
  have hT₀ : ContinuousAt T₀ x := ((continuousAt_hom_bundle (RingHom.id ℝ) X₀).mp hX₀.continuousAt).2
  have hT₁ : ContinuousAt T₁ x := ((continuousAt_hom_bundle (RingHom.id ℝ) X₁).mp hX₁.continuousAt).2
  have hsa : a ∈ (chartAt E a).source := mem_chart_source E a
  have hD : (cayleyDenom (T₀ x) (T₁ x) (t x)).IsInvertible :=
    denominator_inCoordinates w A x.1 a a hsa
  have hC := continuousAt_cayley hT₀ hT₁ ht.continuousAt hD
  have hq : ContinuousAt (Prod.snd : P → M) x := continuous_snd.continuousAt
  refine (continuousAt_hom_bundle (RingHom.id ℝ) F).mpr ⟨hq,?_⟩
  apply hC.congr
  filter_upwards [hq.eventually_mem ((chartAt E a).open_source.mem_nhds hsa)] with z hz
  exact (contraction_inCoordinates w A z.1 a z.2 hz).symm

/-- Continuity for the literal compact-open topology of smooth sections
of the actual compatible total space. -/
theorem sectionCayleyContraction_continuous (w : SymplecticForm E M)
    (A : Ch13CompatibleSections w) :
    letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
    Continuous (sectionCayleyContraction w A) := by
  let S := Ch13CompatibleSections w
  letI : TopologicalSpace S := ch13CompatibleSectionsTopology w
  apply continuous_induced_rng.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (sectionCayleyContraction_jointTotal w A).subtype_mk _

/-- Actual homotopy from the identity to the chosen compatible structure;
it uses the ambient section compact-open topology from the book model. -/
def sectionCayleyHomotopy (w : SymplecticForm E M) (A : Ch13CompatibleSections w) :
    letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
    ContinuousMap.Homotopy (ContinuousMap.id (Ch13CompatibleSections w)) (ContinuousMap.const _ A) := by
  letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
  exact
    { toFun := sectionCayleyContraction w A
      continuous_toFun := sectionCayleyContraction_continuous w A
      map_zero_left := sectionCayleyContraction_zero w A
      map_one_left := sectionCayleyContraction_one w A }

variable [T2Space M] [SecondCountableTopology M]

/-- §13.1 b003/b006, strengthened to a strong contraction. Actual smooth
sections are preserved and the chosen anchor is fixed at every time. -/
theorem sectionSpaceStrongContraction (w : SymplecticForm E M) :
    letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
    ∃ A : Ch13CompatibleSections w,
      ∃ H : ContinuousMap.Homotopy (ContinuousMap.id (Ch13CompatibleSections w))
        (ContinuousMap.const _ A), ∀ t : unitInterval, H (t,A) = A := by
  letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
  obtain ⟨J,hJ⟩ := corollary12_7 w
  let A : Ch13CompatibleSections w := ⟨J,hJ⟩
  refine ⟨A,sectionCayleyHomotopy w A,?_⟩
  intro t
  change sectionCayleyContraction w A (t,A) = A
  exact sectionCayleyContraction_fixed w A t

/-- Exact pre-existing original proposition from the §13.1 ledger. -/
theorem sectionSpaceContractible (w : SymplecticForm E M) :
    ch13CompatibleSectionsContractibleStatement w := by
  letI : TopologicalSpace (Ch13CompatibleSections w) := ch13CompatibleSectionsTopology w
  obtain ⟨A,H,_⟩ := sectionSpaceStrongContraction w
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨A,⟨H⟩⟩

end CannasHarness.Smooth.BookCompatibleSectionContraction
