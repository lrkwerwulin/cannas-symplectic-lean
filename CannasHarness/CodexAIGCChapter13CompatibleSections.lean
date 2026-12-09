import CannasHarness.CodexAIGCAlmostComplex
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Homotopy.Contractible

/-! # The space of sections of the compatible almost-complex bundle
Cannas da Silva §13.1, physical PDF 82:b006.
The contractibility assertion is typed, not assumed or proved. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Bundle Set Filter Topology
namespace CannasHarness.Smooth.Ch13Sections

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IMdl" => 𝓘(ℝ,E)

abbrev TangentEndBundle (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  TotalSpace (E →L[ℝ] E) (fun p : M ↦ TangentSpace 𝓘(ℝ,E) p →L[ℝ] TangentSpace 𝓘(ℝ,E) p)

def tangentEndSection (J : AlmostComplexStructure E M) (p : M) : TangentEndBundle E M :=
  ⟨p, J.endomorphism p⟩

private theorem actualCoeff_eq (J : AlmostComplexStructure E M) (a p : M)
    (hp : p ∈ (chartAt E a).source) :
    ContinuousLinearMap.inCoordinates E (TangentSpace IMdl) E (TangentSpace IMdl)
      a p a p (J.endomorphism p) =
      TangentEndomorphism.inChart J.endomorphism a (chartAt E a p) := by
  have h1 : (trivializationAt E (TangentSpace IMdl) a).continuousLinearMapAt ℝ p =
      mfderiv IMdl IMdl (chartAt E a) p := by
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using
      (TangentBundle.continuousLinearMapAt_trivializationAt (I := IMdl) hp)
  have h2 : (trivializationAt E (TangentSpace IMdl) a).symmL ℝ p =
      mfderiv IMdl IMdl (chartAt E a).symm (chartAt E a p) := by
    simpa only [extChartAt_coe_symm, extChartAt_coe, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, range_id, mfderivWithin_univ, Function.comp_id, Function.id_comp] using
      (TangentBundle.symmL_trivializationAt (I := IMdl) hp)
  unfold ContinuousLinearMap.inCoordinates TangentEndomorphism.inChart
  rw [h1,h2]
  let G : M → E →L[ℝ] E := fun q ↦
    (mfderiv IMdl IMdl (chartAt E a) q).comp
      ((J.endomorphism q).comp (mfderiv IMdl IMdl (chartAt E a).symm (chartAt E a p)))
  exact congrArg G ((chartAt E a).left_inv hp).symm

/-- The existing smooth tangent operator becomes a genuine smooth section
of Mathlib's tangent endomorphism bundle. -/
theorem tangentEndSection_contMDiff (J : AlmostComplexStructure E M) :
    ContMDiff IMdl ((IMdl).prod 𝓘(ℝ,E →L[ℝ] E)) ∞ (tangentEndSection J) := by
  intro a
  refine (contMDiffAt_hom_bundle (IB := 𝓘(ℝ,E)) (IM := 𝓘(ℝ,E)) (n := ∞)
    (tangentEndSection J) (x₀ := a)).mpr ⟨contMDiffAt_id, ?_⟩
  have hs := mem_chart_source E a
  have ht := (chartAt E a).map_source hs
  have hJ := (J.smooth a _ ht).contDiffAt ((chartAt E a).open_target.mem_nhds ht)
  have hc := contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) a) hs
  apply (hJ.contMDiffAt.comp a hc).congr_of_eventuallyEq
  filter_upwards [(chartAt E a).open_source.mem_nhds hs] with p hp
  exact actualCoeff_eq J a p hp

variable [FiniteDimensional ℝ E]

/-- The actual total space with fiber equal to the existing compatible
locus at each tangent point, with its subspace topology. -/
def ch13CompatibleTotal (w : SymplecticForm E M) : Set (TangentEndBundle E M) :=
  {z | z.snd ∈ CompatibleFiber w z.proj}

/-- The smooth compatible structures of the textbook, with no topology
assumed in their data. -/
abbrev Ch13CompatibleSections (w : SymplecticForm E M) :=
  {J : AlmostComplexStructure E M // J.IsCompatible w}

private theorem mem_compatibleFiber (w : SymplecticForm E M)
    (J : Ch13CompatibleSections w) (p : M) :
    J.val.endomorphism p ∈ CompatibleFiber w p := by
  obtain ⟨g,hg⟩ := J.property
  refine ⟨J.val.square_neg p, ?_, ?_⟩
  · intro u v
    exact (hg p u v).symm.trans (((g.metric p).symmetric u v).trans (hg p v u))
  · intro u hu
    exact (hg p u u) ▸ (g.metric p).positive u hu

/-- The actual section map lands in the fiberwise compatible locus. -/
def ch13ContinuousSection (w : SymplecticForm E M) (J : Ch13CompatibleSections w) :
    C(M, ↥(ch13CompatibleTotal w)) :=
  ⟨fun p ↦ ⟨tangentEndSection J.val p, mem_compatibleFiber w J p⟩,
    (tangentEndSection_contMDiff J.val).continuous.subtype_mk _⟩

@[simp] theorem ch13ContinuousSection_proj (w : SymplecticForm E M)
    (J : Ch13CompatibleSections w) (p : M) :
    (ch13ContinuousSection w J p).1.proj = p := rfl

/-- The inherited compact-open topology of sections viewed as maps to
the literal compatible total space. -/
@[implicit_reducible] def ch13CompatibleSectionsTopology (w : SymplecticForm E M) :
    TopologicalSpace (Ch13CompatibleSections w) :=
  TopologicalSpace.induced (ch13ContinuousSection w) inferInstance

/-- The global section-space assertion of PDF 82:b006, as opposed to
the prior pointwise contraction and the path-connectedness assertion.
This is a proposition definition, not a theorem of contractibility. -/
def ch13CompatibleSectionsContractibleStatement [T2Space M] [SecondCountableTopology M]
    (w : SymplecticForm E M) : Prop :=
  letI := ch13CompatibleSectionsTopology w
  ContractibleSpace (Ch13CompatibleSections w)

#print axioms tangentEndSection_contMDiff
#print axioms ch13CompatibleTotal
#print axioms ch13ContinuousSection
#print axioms ch13ContinuousSection_proj
#print axioms ch13CompatibleSectionsTopology
#print axioms ch13CompatibleSectionsContractibleStatement
end CannasHarness.Smooth.Ch13Sections
