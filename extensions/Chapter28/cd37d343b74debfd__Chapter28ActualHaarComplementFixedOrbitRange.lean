import CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice
import CannasHarness.Chapter27HaarFixedSymplecticTangent
import Mathlib.LinearAlgebra.Projection
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology MeasureTheory
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualHaarComplementFixedOrbitRange
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27MorseFixed
open CannasHarness.Smooth.Ch27HaarFixedTangent
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28ActualBochnerInvariantTransverseSlice

section Linear
variable {G E : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
local instance haarBorelParameterMeasurable : MeasurableSpace G := borel G
local instance haarBorelParameter : BorelSpace G := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- The chosen actual Haar projection is invariant under precomposition
by the original compact abelian representation. This is a true
change of variables, not an assumed orthogonal splitting. -/
theorem actualHaarFixedProjection_precompose
    (ρ : G→*(E≃L[ℝ]E)) (g : G) (v : E) :
    haarFixedProjection ρ (ρ g v)=haarFixedProjection ρ v := by
  unfold haarFixedProjection
  have he : (fun a : G↦ρ a (ρ g v))=fun a : G↦ρ (g*a) v := by
    funext a
    rw [mul_comm g a,map_mul]
    rfl
  rw [he]
  exact integral_mul_left_eq_self (μ:=compactProbabilityHaar (G:=G)) (fun a : G↦ρ a v) g

/-- Construct an invariant complement to every genuine pointwise
fixed tangent submodule. An arbitrary projection onto that submodule
is precomposed with the actual normalized Haar projection; its
literal kernel is invariant and complementary. -/
theorem exists_actualHaarComplement_to_fixed_submodule
    (ρ : G→*(E≃L[ℝ]E)) (hρ : Continuous (fun g : G↦(ρ g).toContinuousLinearMap))
    (U : Submodule ℝ E) (hU : U≤fixedVectorSubspace ρ) :
    ∃ W : Submodule ℝ E, IsCompl U W ∧ ∀ (g : G)(w : W),ρ g w.val∈W := by
  obtain ⟨V,hUV⟩ := U.exists_isCompl
  let p : E→ₗ[ℝ]U := U.projectionOnto V hUV
  let P : E→L[ℝ]E := (fixedVectorSubspace ρ).subtypeL.comp (haarFixedProjectionCLM ρ hρ)
  let q : E→ₗ[ℝ]U := p.comp P.toLinearMap
  have hId (u : U) : q u.val=u := by
    have h := haarFixedProjection_of_fixed ρ u.val (hU u.property)
    change p (haarFixedProjection ρ u.val)=u
    rw [h]
    exact Submodule.projectionOnto_apply_left hUV u
  refine ⟨q.ker,LinearMap.isCompl_of_proj hId,?_⟩
  intro g w
  change p (haarFixedProjection ρ (ρ g w.val))=0
  rw [actualHaarFixedProjection_precompose]
  exact w.property

end Linear

section Original
variable {D E B G M X : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace X] [ChartedSpace B X]
variable (ψ : SmoothAction D G E M) (p : M) (hp : ∀ g : G,ψ.action g p=p)
local notation "IM" => 𝓘(ℝ,E)
local notation "IX" => 𝓘(ℝ,B)
local notation "R" => fixedTangentRepresentation ψ p hp
variable (o : X→M) (b : X) (hb : o b=p)
  (hO : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E) ∞ o)
  (hFix : ∀ (g : G)(x : X),ψ.action g (o x)=o x)
local notation "L" => (show B→L[ℝ]E from mfderiv IX IM o b)
local notation "U" => (L).toLinearMap.range

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
include hb hO hFix in
/-- Pointwise fixation of the original orbit implies fixation of its
actual native derivative range. This compares the native derivative
at the same original point, not an auxiliary representation. -/
theorem actualFixedOrbitRange_le_fixedTangent : U≤fixedVectorSubspace R := by
  rintro w ⟨v,rfl⟩ g
  let F : M→M := ψ.action g
  have hF : ContMDiff IM IM ∞ F := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have h := mfderiv_comp b (hF.mdifferentiableAt (by simp)) (hO.mdifferentiableAt (by simp))
  have hC : (mfderiv IX IM (F ∘ o) b : B→L[ℝ]E)=
    (mfderiv IM IM F (o b) : E→L[ℝ]E).comp (L) := h
  have he : F ∘ o=o := funext (hFix g)
  let Q (f : X→M) : B→L[ℝ]E := mfderiv IX IM f b
  have hJ : (mfderiv IX IM (F ∘ o) b : B→L[ℝ]E)=L := congrArg Q he
  have hJD : (mfderiv IM IM F (o b) : E→L[ℝ]E).comp (L)=L := hC.symm.trans hJ
  have hV : (mfderiv IM IM F (o b) : E→L[ℝ]E) ((L) v)=(L) v :=
    congrArg (fun A : B→L[ℝ]E↦A v) hJD
  change (mfderiv IM IM F p : E→L[ℝ]E) ((L) v)=(L) v
  exact hb ▸ hV

end Original
end CannasHarness.Chapter28ActualHaarComplementFixedOrbitRange
