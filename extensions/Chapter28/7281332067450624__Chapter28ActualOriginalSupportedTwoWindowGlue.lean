import CannasHarness.Chapter28ActualNativeSupportedPhysicalGauge
import CannasHarness.Chapter28ActualNativeSaturatedTwoWindowGlue
import CannasHarness.Chapter28ActualNativeComparisonAtlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalSupportedTwoWindowGlue
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeSaturatedTwoWindowGlue
open CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge
open CannasHarness.Chapter28ActualNativeSupportedPhysicalGauge

variable {N E F M P ι:Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "D" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (D→L[ℝ]ℝ)
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "A" => PartialDiffeomorph I₀ I₁ M P ∞
local notation "T" => PartialDiffeomorph I₁ I₁ P P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- The literal identity on an open original physical cut. -/
def actualNativeMomentWindowIdentity (ν:P→V) (O:Set V) (hO:IsOpen (ν ⁻¹' O)) : T where
  toPartialEquiv :=
    { toFun := id
      invFun := id
      source := ν ⁻¹' O
      target := ν ⁻¹' O
      map_source' := fun _ h↦h
      map_target' := fun _ h↦h
      left_inv' := fun _ _↦rfl
      right_inv' := fun _ _↦rfl }
  open_source := hO
  open_target := hO
  contMDiffOn_toFun := contMDiff_id.contMDiffOn
  contMDiffOn_invFun := contMDiff_id.contMDiffOn

theorem actualNativeMomentWindowIdentity_checked
    (φ:SmoothAction D G F P) (ζ:SymplecticForm F P) (ν:P→V)
    (hν:Continuous ν) (hI:∀g:G,∀y:P,ν (φ.action g y)=ν y) (O:Set V) (hO:IsOpen O) :
    ActualNativeSaturatedComparison φ.action φ.action ν ν ζ.form ζ.form O
      (actualNativeMomentWindowIdentity ν O (hO.preimage hν)) := by
  refine ⟨hO,rfl,rfl,?_,?_,fun _ _↦rfl,fun y _↦actualNativeSaturated_pullback_idAt ζ.form y⟩
  · intro g y hy
    refine ⟨?_,rfl⟩
    change ν (φ.action g y)∈O
    rw [hI g y]
    exact hy
  · intro g y hy
    change ν (φ.action g y)∈O
    rw [hI g y]
    exact hy

/-- A supported gauge pastes exactly two of the true comparison
arrows, on specified ordinary cuts whose whole attained seam is
inside the proven plateau. A real shared original point is retained
and no coverage of other charts is imposed. -/
theorem exists_actualNativeSupportedGauge_glueTwoWindows
    (φ:SmoothAction D G F P) (ζ:SymplecticForm F P) (ν:P→V)
    (hν:IsMomentMap φ ζ ν)
    {a:G→M→M} {μ:M→V} {Ω:Form E M 2}
    (S:ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form) (i j:ι)
    {P₀ Q W:Set V} {f:V→ℝ} {C:G} {q:V}
    (H:ActualNativeSupportedPhysicalGauge φ ζ ν P₀ Q W f C q univ)
    (hB:EqOn H.gauge (S.transition i j) (ν ⁻¹' H.plateau))
    (L R:Set V) (hL:IsOpen L) (hR:IsOpen R)
    (hSeam:range μ∩((S.windows i∩L)∩(S.windows j∩R))⊆H.plateau)
    (z:M) (hzL:μ z∈S.windows i∩L) (hzR:μ z∈S.windows j∩R) :
    ∃ e:A, ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form
        ((S.windows i∩L)∪(S.windows j∩R)) e ∧
      EqOn e (H.gauge∘S.arrows i) (μ ⁻¹' (S.windows i∩L)) ∧
      EqOn e (S.arrows j) (μ ⁻¹' (S.windows j∩R)) ∧
      z∈e.source ∧ e z=S.arrows j z ∧
      (∀w:M, μ w∈S.windows i∩L→μ w∉tsupport H.cutoff→e w=S.arrows i w) := by
  have hInv := actualOriginalMoment_invariant_of_abelian φ ζ ν hν
  let p : T := actualNativeMomentWindowIdentity ν L (hL.preimage hν.smooth.continuous)
  let r : T := actualNativeMomentWindowIdentity ν R (hR.preimage hν.smooth.continuous)
  let Eₗ := ((S.arrows i).trans p).trans H.gauge
  let Eᵣ := (S.arrows j).trans r
  have hH : ActualNativeSaturatedComparison φ.action φ.action ν ν ζ.form ζ.form univ H.gauge := by
    have hS := H.checked.source_eq
    have hT := H.checked.target_eq
    refine ⟨isOpen_univ,by rw [hS,preimage_univ],by rw [hT,preimage_univ],?_,?_,?_,?_⟩
    · intro g y _
      exact ⟨hS.symm ▸ mem_univ _,(H.checked.equivariant g y (mem_univ _)).2⟩
    · intro g y _
      exact hT.symm ▸ mem_univ _
    · exact fun y _↦H.checked.moment y (mem_univ _)
    · exact fun y _↦H.checked.symplectic y (mem_univ _)
  have hp : ActualNativeSaturatedComparison φ.action φ.action ν ν ζ.form ζ.form L p :=
    actualNativeMomentWindowIdentity_checked φ ζ ν hν.smooth.continuous hInv L hL
  have hr : ActualNativeSaturatedComparison φ.action φ.action ν ν ζ.form ζ.form R r :=
    actualNativeMomentWindowIdentity_checked φ ζ ν hν.smooth.continuous hInv R hR
  have hEₗ : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (S.windows i∩L) Eₗ := by
    simpa only [inter_univ] using (((S.checked i).actualTrans hp).actualTrans hH)
  have hEᵣ : ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (S.windows j∩R) Eᵣ :=
    (S.checked j).actualTrans hr
  have heq : EqOn (Eₗ:M→P) Eᵣ (Eₗ.source∩Eᵣ.source) := by
    intro y hy
    have hvₗ := (hEₗ.source_iff y).mp hy.1
    have hvᵣ := (hEᵣ.source_iff y).mp hy.2
    have hin := hSeam ⟨mem_range_self y,hvₗ,hvᵣ⟩
    have hyi := ((S.checked i).source_iff y).mpr hvₗ.1
    have hyj := ((S.checked j).source_iff y).mpr hvᵣ.1
    have hV : ν (S.arrows i y)∈H.plateau := (S.checked i).physical_moment y hyi |>.symm ▸ hin
    change H.gauge (S.arrows i y)=S.arrows j y
    exact (hB hV).trans (S.transition_at_shared_source i j y hyi hyj).2
  obtain ⟨e,he,hEl,hEr⟩ := exists_actualNativeSaturatedComparison_glueTwo Eₗ Eᵣ hEₗ hEᵣ heq
  refine ⟨e,he,?_,?_,(he.source_iff z).mpr (Or.inl hzL),
    hEr ((hEᵣ.source_iff z).mpr hzR),?_⟩
  · exact fun y hy↦hEl ((hEₗ.source_iff y).mpr hy)
  · exact fun y hy↦hEr ((hEᵣ.source_iff y).mpr hy)
  · intro w hw hs
    have hl := hEl ((hEₗ.source_iff w).mpr hw)
    have hμw := (S.checked i).physical_moment w (((S.checked i).source_iff w).mpr hw.1)
    have hSupport : ν (S.arrows i w)∉tsupport H.cutoff := hμw.symm ▸ hs
    exact hl.trans (H.stationary _ (mem_univ _) hSupport)

#print axioms actualNativeMomentWindowIdentity_checked
#print axioms exists_actualNativeSupportedGauge_glueTwoWindows
end CannasHarness.Chapter28ActualOriginalSupportedTwoWindowGlue
