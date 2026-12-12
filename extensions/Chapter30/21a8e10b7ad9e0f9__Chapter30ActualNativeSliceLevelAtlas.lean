import CannasHarness.Chapter30ActualSliceFixedValueLocalChart
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Glue the actual local slice charts on the inherited level
subtype. Ambient local inverses and forward charts prove smooth
transitions and smooth inclusion. No differentiable structure on
the level is supplied. The canonical second model has codimension
equal to the dimension of the original value space. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Function Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceLevelAtlas

variable {E F K M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => 𝓘(ℝ,F×K)

abbrev ActualStandardLevelCoordinates (E F : Type*)
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E-Module.finrank ℝ F))

def actualNativeFixedLevelAmbientSplit
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (c : F)
    (hRank : ∀ p : ActualNativeFixedLevel f c,Surjective (mfderiv IE IF f p.val : E→L[ℝ]F))
    (hDim : ∀ _p : ActualNativeFixedLevel f c,
      Module.finrank ℝ E=Module.finrank ℝ F+Module.finrank ℝ K)
    (p : ActualNativeFixedLevel f c) :
    PartialDiffeomorph IE IP M (F×K) ∞ :=
  Classical.choose (exists_actual_native_CInfinity_split_projection_chart f hf p.val (hRank p) (hDim p))

theorem actual_native_fixed_level_ambient_split_spec
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (c : F)
    (hRank : ∀ p : ActualNativeFixedLevel f c,Surjective (mfderiv IE IF f p.val : E→L[ℝ]F))
    (hDim : ∀ _p : ActualNativeFixedLevel f c,
      Module.finrank ℝ E=Module.finrank ℝ F+Module.finrank ℝ K)
    (p : ActualNativeFixedLevel f c) :
    let a := actualNativeFixedLevelAmbientSplit f hf c hRank hDim p
    p.val∈a.source ∧ ∀ x∈a.source,(a x).1=f x :=
  Classical.choose_spec (exists_actual_native_CInfinity_split_projection_chart f hf p.val (hRank p) (hDim p))

def actualNativeFixedLevelOpenChart
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (c : F)
    (hRank : ∀ p : ActualNativeFixedLevel f c,Surjective (mfderiv IE IF f p.val : E→L[ℝ]F))
    (hDim : ∀ _p : ActualNativeFixedLevel f c,
      Module.finrank ℝ E=Module.finrank ℝ F+Module.finrank ℝ K)
    (p : ActualNativeFixedLevel f c) :
    OpenPartialHomeomorph (ActualNativeFixedLevel f c) K :=
  actualFixedLevelLocalChart f c (actualNativeFixedLevelAmbientSplit f hf c hRank hDim p).toOpenPartialHomeomorph
    (actual_native_fixed_level_ambient_split_spec f hf c hRank hDim p).2 p

/-- The actual inherited level topology is unchanged; only the
smooth-compatible atlas is constructed. No nonemptiness needed. -/
@[reducible]
def actualNativeFixedLevelChartedSpace
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (c : F)
    (hRank : ∀ p : ActualNativeFixedLevel f c,Surjective (mfderiv IE IF f p.val : E→L[ℝ]F))
    (hDim : ∀ _p : ActualNativeFixedLevel f c,
      Module.finrank ℝ E=Module.finrank ℝ F+Module.finrank ℝ K) : ChartedSpace K (ActualNativeFixedLevel f c) where
  atlas := range (actualNativeFixedLevelOpenChart f hf c hRank hDim)
  chartAt p := actualNativeFixedLevelOpenChart f hf c hRank hDim p
  mem_chart_source p := (actual_native_fixed_level_ambient_split_spec f hf c hRank hDim p).1
  chart_mem_atlas p := mem_range_self p

theorem actual_native_fixed_level_isManifold
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (c : F)
    (hRank : ∀ p : ActualNativeFixedLevel f c,Surjective (mfderiv IE IF f p.val : E→L[ℝ]F))
    (hDim : ∀ _p : ActualNativeFixedLevel f c,
      Module.finrank ℝ E=Module.finrank ℝ F+Module.finrank ℝ K) :
    letI := actualNativeFixedLevelChartedSpace f hf c hRank hDim
    IsManifold IK ∞ (ActualNativeFixedLevel f c) := by
  letI := actualNativeFixedLevelChartedSpace f hf c hRank hDim
  refine isManifold_of_contDiffOn IK ∞ (ActualNativeFixedLevel f c) (fun a b ha hb=>?_ )
  obtain ⟨p,rfl⟩ := ha
  obtain ⟨q,rfl⟩ := hb
  let a := actualNativeFixedLevelOpenChart f hf c hRank hDim p
  let b := actualNativeFixedLevelOpenChart f hf c hRank hDim q
  let Q := actualNativeFixedLevelAmbientSplit f hf c hRank hDim q
  let V := (a.symm.trans b).source
  let j : ActualNativeFixedLevel f c→M := Subtype.val
  have ha : ContMDiffOn IK IE ∞ (j∘a.symm) a.target :=
    actual_fixed_level_local_chart_lifted_inverse f c
      (actualNativeFixedLevelAmbientSplit f hf c hRank hDim p)
      (actual_native_fixed_level_ambient_split_spec f hf c hRank hDim p).2 p
  have hb : ContMDiffOn IE IK ∞ ((Prod.snd : F×K→K)∘Q) Q.source :=
    actual_fixed_level_ambient_forward_smooth Q
  have hV : V⊆a.target := fun _ hx=>hx.1
  have hMaps : MapsTo (j∘a.symm) V Q.source := fun _ hx=>hx.2
  have h := (hb.comp (ha.mono hV) hMaps).contDiffOn
  change ContDiffOn ℝ ∞ (a.symm.trans b) (V ∩ range (id : K→K))
  rw [range_id,inter_univ]
  exact h

/-- Smoothness on the constructed actual level, not just of each
ambient parameterization separately. -/
theorem actual_native_fixed_level_inclusion_smooth
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (c : F)
    (hRank : ∀ p : ActualNativeFixedLevel f c,Surjective (mfderiv IE IF f p.val : E→L[ℝ]F))
    (hDim : ∀ _p : ActualNativeFixedLevel f c,
      Module.finrank ℝ E=Module.finrank ℝ F+Module.finrank ℝ K) :
    letI := actualNativeFixedLevelChartedSpace f hf c hRank hDim
    ContMDiff IK IE ∞ (Subtype.val : ActualNativeFixedLevel f c→M) := by
  letI := actualNativeFixedLevelChartedSpace f hf c hRank hDim
  letI : IsManifold IK ∞ (ActualNativeFixedLevel f c) :=
    actual_native_fixed_level_isManifold f hf c hRank hDim
  intro p
  let a := chartAt K p
  let j : ActualNativeFixedLevel f c→M := Subtype.val
  have hp : p∈a.source := mem_chart_source K p
  have ha : ContMDiffAt IK IK ∞ (a : ActualNativeFixedLevel f c→K) p :=
    (contMDiffOn_chart (I:=IK) (n:=∞)).contMDiffAt (a.open_source.mem_nhds hp)
  have hi : ContMDiffOn IK IE ∞ (j∘a.symm) a.target :=
    actual_fixed_level_local_chart_lifted_inverse f c
      (actualNativeFixedLevelAmbientSplit f hf c hRank hDim p)
      (actual_native_fixed_level_ambient_split_spec f hf c hRank hDim p).2 p
  have hc := (hi.contMDiffAt (a.open_target.mem_nhds (a.map_source hp))).comp p ha
  exact hc.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (a.open_source.mem_nhds hp) (fun _ hx=>
      (congrArg j (a.left_inv hx)).symm))

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ F] in
/-- The standard coordinate dimension follows from actual
surjectivity at every point of the literal level, even for an
empty level and without a global nonemptiness assumption. -/
theorem actual_native_fixed_level_standard_finrank
    (f : M→F) (c : F)
    (hRank : ∀ p : ActualNativeFixedLevel f c,Surjective (mfderiv IE IF f p.val : E→L[ℝ]F))
    (p : ActualNativeFixedLevel f c) :
    Module.finrank ℝ E =
      Module.finrank ℝ F + Module.finrank ℝ (ActualStandardLevelCoordinates E F) := by
  rw [finrank_euclideanSpace_fin]
  let D : E→L[ℝ]F := mfderiv IE IF f p.val
  have hD := D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hRank p),finrank_top] at hD
  omega

omit [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] in
theorem exists_actual_native_fixed_level_smooth_atlas
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (c : F)
    (hRank : ∀ p : ActualNativeFixedLevel f c,Surjective (mfderiv IE IF f p.val : E→L[ℝ]F)) :
    ∃ A : ChartedSpace (ActualStandardLevelCoordinates E F) (ActualNativeFixedLevel f c),
      letI := A
      IsManifold 𝓘(ℝ,ActualStandardLevelCoordinates E F) ∞ (ActualNativeFixedLevel f c) ∧
      ContMDiff 𝓘(ℝ,ActualStandardLevelCoordinates E F) IE ∞ (Subtype.val : ActualNativeFixedLevel f c→M) := by
  have hL := actual_native_fixed_level_standard_finrank f c hRank
  exact ⟨actualNativeFixedLevelChartedSpace f hf c hRank hL,
    actual_native_fixed_level_isManifold f hf c hRank hL,
    actual_native_fixed_level_inclusion_smooth f hf c hRank hL⟩

#print axioms actualNativeFixedLevelChartedSpace
#print axioms actual_native_fixed_level_isManifold
#print axioms actual_native_fixed_level_inclusion_smooth
#print axioms actual_native_fixed_level_standard_finrank
#print axioms exists_actual_native_fixed_level_smooth_atlas
end CannasHarness.Smooth.Ch30ActualSliceLevelAtlas
