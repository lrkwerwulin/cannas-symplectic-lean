import CannasHarness.Chapter30ActualCoareaSplitSliceCharts

/-! Restrict the actual split chart to one clock value and its
literal level set. The forward and inverse maps are smooth in
the actual inherited level atlas, not just a linear jet comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IK" => 𝓘(ℝ,KS)
local notation "IP" => 𝓘(ℝ,TD×KS)
variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)

/-- The actual open of the literal level cut out by the original
split source, with the same topology as its true level atlas. -/
def actualCoareaSplitFibreImage (clock : TD) : Opens (W.Level μ clock) := by
  refine ⟨{x : W.Level μ clock | x.val∈a.source},?_⟩
  exact a.open_source.preimage (continuous_subtype_val : Continuous (Subtype.val : W.Level μ clock→X))

def actualCoareaSplitFibreHomeomorph (c : TD) :
    actualCoareaSplitFibreOpen a c ≃ₜ actualCoareaSplitFibreImage W μ a c where
  toFun z := ⟨actualCoareaSplitFibreLift W μ a hFirst c z,a.map_target z.property⟩
  invFun x := ⟨(a x.val.val).2,by
    have hF : (a x.val.val).1=c := (hFirst _ x.property).trans x.val.property
    have h := a.map_source x.property
    change (c,(a x.val.val).2)∈a.target
    simpa only [←hF,Prod.mk.eta] using h⟩
  left_inv z := Subtype.ext (congrArg Prod.snd (a.right_inv z.property))
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    have hF : (a x.val.val).1=c := (hFirst _ x.property).trans x.val.property
    change a.symm (c,(a x.val.val).2) = x.val.val
    have he : (c,(a x.val.val).2) = a x.val.val := Prod.ext hF.symm rfl
    exact (congrArg (a.symm : TD×KS→X) he).trans (a.left_inv x.property)
  continuous_toFun := by
    let z := actualCoareaSplitFibreInverse a c
    have hc : Continuous z := (actual_coarea_split_fibre_inverse_smooth a c).continuous
    exact (hc.subtype_mk _).subtype_mk _
  continuous_invFun := by
    let V := actualCoareaSplitFibreImage W μ a c
    have hIn : Continuous (fun x : V => x.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hA : Continuous (fun x : V => a x.val.val) :=
      a.contMDiffOn_toFun.continuousOn.comp_continuous hIn (fun x=>x.property)
    exact (continuous_snd.comp hA).subtype_mk _

include hμ hmul hFirst in
theorem actual_coarea_split_fibre_homeomorph_smooth (c : TD) :
    letI := W.levelChart μ c hμ hmul
    ContMDiff IK IK ∞ (fun z : actualCoareaSplitFibreOpen a c =>
      actualCoareaSplitFibreHomeomorph W μ a hFirst c z) := by
  letI := W.levelChart μ c hμ hmul
  exact (ContMDiff.subtypeVal_comp_iff _ _).1
    (actual_coarea_split_fibre_lift_smooth W μ hμ a hFirst hmul c)

include hμ hmul hFirst in
theorem actual_coarea_split_fibre_homeomorph_inverse_smooth (c : TD) :
    letI := W.levelChart μ c hμ hmul
    ContMDiff IK IK ∞ (fun y : actualCoareaSplitFibreImage W μ a c =>
      (actualCoareaSplitFibreHomeomorph W μ a hFirst c).symm y) := by
  letI := W.levelChart μ c hμ hmul
  let V := actualCoareaSplitFibreImage W μ a c
  have hIn : ContMDiff IK IB ∞ (fun x : V=>x.val.val) :=
    (W.levelIncl_smooth μ c hμ hmul).comp contMDiff_subtype_val
  have hA : ContMDiff IK IP ∞ (fun x : V=>a x.val.val) :=
    a.contMDiffOn_toFun.comp_contMDiff hIn (fun x=>x.property)
  exact (ContMDiff.subtypeVal_comp_iff _ _).1
    ((ContinuousLinearMap.snd ℝ TD KS).contDiff.contMDiff.comp hA)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ X]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] in
include hFirst in
theorem actual_coarea_split_fibre_lift_isOpenEmbedding (c : TD) :
    IsOpenEmbedding (actualCoareaSplitFibreLift W μ a hFirst c) := by
  change IsOpenEmbedding
    ((Subtype.val : actualCoareaSplitFibreImage W μ a c→W.Level μ c) ∘
      (actualCoareaSplitFibreHomeomorph W μ a hFirst c))
  exact (actualCoareaSplitFibreImage W μ a c).isOpen.isOpenEmbedding_subtypeVal.comp
    (actualCoareaSplitFibreHomeomorph W μ a hFirst c).isOpenEmbedding

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ X]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] in
include hFirst in
theorem actual_coarea_split_fibre_lift_range (c : TD) :
    range (actualCoareaSplitFibreLift W μ a hFirst c) =
      (actualCoareaSplitFibreImage W μ a c : Set (W.Level μ c)) := by
  let e := actualCoareaSplitFibreHomeomorph W μ a hFirst c
  change range ((Subtype.val : actualCoareaSplitFibreImage W μ a c→W.Level μ c) ∘ e) = _
  rw [Set.range_comp,e.surjective.range_eq,Set.image_univ]
  exact Subtype.range_coe_subtype

#print axioms actualCoareaSplitFibreHomeomorph
#print axioms actual_coarea_split_fibre_homeomorph_smooth
#print axioms actual_coarea_split_fibre_homeomorph_inverse_smooth
#print axioms actual_coarea_split_fibre_lift_isOpenEmbedding
#print axioms actual_coarea_split_fibre_lift_range
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
