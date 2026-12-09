import CannasHarness.BookProp12_6
import CannasHarness.BookProp12_8
import CannasHarness.BookSmoothMetricExhaustion
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Connected.PathConnected

/-! # Cannas Corollaries 12.7 and 12.9
Print p.71 / PDF79 b001 and b005. With the book's Hausdorff, second countable
manifold convention, native metric existence gives an actual compatible
structure. The previously proved smooth paths give the exact archived
joint coordinate proposition as well as genuine path connectedness
in the induced compact-open chart topology. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.BookCor12_7_9

open BookProp12_6 BookProp12_8 BookSmoothMetricExhaustion

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual globally smooth compatible almost complex structures. -/
abbrev CompatibleStructures (w : SymplecticForm E M) :=
  {J : AlmostComplexStructure E M // J.IsCompatible w}

/-- The continuous chart expression of an original smooth structure. -/
def coordinateReadout (J : AlmostComplexStructure E M) (p : M) :
    C(↥((chartAt E p).target), E →L[ℝ] E) :=
  ⟨_,continuousOn_iff_continuous_restrict.mp (J.smooth p).continuousOn⟩

/-- The chartwise compact-open topology, not the weaker pointwise
evaluation topology. No global topology instance is replaced. -/
@[implicit_reducible]
def compatibleStructureTopology (w : SymplecticForm E M) :
    TopologicalSpace (CompatibleStructures w) :=
  TopologicalSpace.induced
    (fun J : CompatibleStructures w => fun p : M => coordinateReadout J.val p) inferInstance

variable [T2Space M] [SecondCountableTopology M]

/-- Original Corollary 12.7, with no assumed metric. -/
theorem corollary12_7 (w : SymplecticForm E M) :
    compatibleAlmostComplexExistsStatement w := by
  obtain ⟨g⟩ := smoothMetric_exists (E := E) (M := M)
  exact ⟨nativePolarComplex w g,nativePolarComplex_compatible w g⟩

/-- Original 12.9 in the archived statement's exact nonemptiness plus
joint-chart-continuous paths reading. -/
theorem corollary12_9_joint (w : SymplecticForm E M) :
    (∃ J : AlmostComplexStructure E M, J.IsCompatible w) ∧
    ∀ J₀ J₁ : AlmostComplexStructure E M, J₀.IsCompatible w → J₁.IsCompatible w →
      ∃ J : ℝ → AlmostComplexStructure E M,
        J 0 = J₀ ∧ J 1 = J₁ ∧ (∀ t ∈ timeInterval, (J t).IsCompatible w) ∧
        ∀ p : M, ContinuousOn
          (fun ty : ℝ × E => TangentEndomorphism.inChart (J ty.1).endomorphism p ty.2)
          (timeInterval ×ˢ (chartAt E p).target) := by
  refine ⟨corollary12_7 w,?_⟩
  intro J₀ J₁ h₀ h₁
  obtain ⟨J,hJ0,hJ1,hC,hS⟩ := proposition12_8 w J₀ J₁ h₀ h₁
  exact ⟨J,hJ0,hJ1,hC,fun p => (hS p).continuousOn⟩

/-- Genuine topological path connectedness of the compatible locus for
the induced compact-open chart topology. -/
theorem corollary12_9 (w : SymplecticForm E M) :
    @PathConnectedSpace (CompatibleStructures w) (compatibleStructureTopology w) := by
  letI : TopologicalSpace (CompatibleStructures w) := compatibleStructureTopology w
  obtain ⟨hNonempty,hPath⟩ := corollary12_9_joint w
  refine ⟨?_,?_⟩
  · obtain ⟨J,hJ⟩ := hNonempty
    exact ⟨⟨J,hJ⟩⟩
  · intro J₀ J₁
    obtain ⟨J,hJ0,hJ1,hComp,hCont⟩ := hPath J₀.val J₁.val J₀.property J₁.property
    let γ : unitInterval → CompatibleStructures w := fun t => ⟨J t,hComp t t.property⟩
    have hγ : Continuous γ := by
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro p
      let F : unitInterval × ↥((chartAt E p).target) → ℝ × E :=
        fun z => (z.1.val,z.2.val)
      have hF : Continuous F := continuous_subtype_val.prodMap continuous_subtype_val
      have hMaps (z : unitInterval × ↥((chartAt E p).target)) :
          F z ∈ timeInterval ×ˢ (chartAt E p).target := ⟨z.1.property,z.2.property⟩
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (hCont p).comp_continuous hF hMaps
    refine ⟨{ toFun := γ, continuous_toFun := hγ, source' := ?_, target' := ?_ }⟩
    · exact Subtype.ext hJ0
    · exact Subtype.ext hJ1

end CannasHarness.Smooth.BookCor12_7_9
