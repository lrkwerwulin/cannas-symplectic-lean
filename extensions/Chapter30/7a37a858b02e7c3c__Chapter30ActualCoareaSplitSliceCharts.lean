import CannasHarness.Chapter30ActualSignedPhaseMomentJets

/-! Use a real submersion chart with the literal original moment
as first coordinate across a neighborhood. Each open slice of
its inverse lifts to the previously verified true level atlas,
with no supplied equality of differentiable structures. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000
noncomputable section
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualFiniteLevelSliceAction

section Slice
variable {F K B X : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
local notation "IB" => 𝓘(ℝ,B)
local notation "IF" => 𝓘(ℝ,F)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => 𝓘(ℝ,F×K)

variable (a : PartialDiffeomorph 𝓘(ℝ,B) 𝓘(ℝ,F×K) X (F×K) ∞) (f : X→F)
variable (hFirst : ∀ x∈a.source,(a x).1=f x)

include hFirst in
theorem actual_coarea_split_moment_value (y : F×K) (hy : y∈a.target) :
    f (a.symm y)=y.1 := by
  exact (hFirst (a.symm y) (a.map_target hy)).symm.trans (congrArg Prod.fst (a.right_inv hy))

theorem actual_coarea_split_inverse_localDiff (y : F×K) (hy : y∈a.target) :
    IsLocalDiffeomorphAt IP IB ∞ (a.symm : F×K→X) y :=
  ⟨a.symm,hy,fun _ _=>rfl⟩

def actualCoareaSplitInverseJet (y : F×K) (hy : y∈a.target) : (F×K)≃L[ℝ]B :=
  (actual_coarea_split_inverse_localDiff a y hy).mfderivToContinuousLinearEquiv (by simp)

include hFirst in
theorem actual_coarea_split_inverse_moment_jet
    (hf : ContMDiff IB IF ∞ f) (y : F×K) (hy : y∈a.target) (v : F×K) :
    (mfderiv IB IF f (a.symm y) : B→L[ℝ]F) (actualCoareaSplitInverseJet a y hy v) = v.1 := by
  let L : B→L[ℝ]F := mfderiv IB IF f (a.symm y)
  let J := actualCoareaSplitInverseJet a y hy
  have hA : HasMFDerivAt IP IB a.symm y J.toContinuousLinearMap :=
    (actual_coarea_split_inverse_localDiff a y hy).mdifferentiableAt (by simp) |>.hasMFDerivAt
  have hB : HasMFDerivAt IB IF f (a.symm y) L :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have hE : f∘(a.symm : F×K→X) =ᶠ[𝓝 y] (Prod.fst : F×K→F) :=
    Filter.eventuallyEq_of_mem (a.open_target.mem_nhds hy)
      (fun z hz => actual_coarea_split_moment_value a f hFirst z hz)
  have hPr : HasMFDerivAt IP IF (Prod.fst : F×K→F) y (ContinuousLinearMap.fst ℝ F K) :=
    (ContinuousLinearMap.fst ℝ F K).hasFDerivAt.hasMFDerivAt
  have hh : L.comp J.toContinuousLinearMap = ContinuousLinearMap.fst ℝ F K :=
    (hB.comp y hA).mfderiv.symm.trans ((hE.mfderiv_eq (I:=IP) (I':=IF)).trans hPr.mfderiv)
  exact DFunLike.congr_fun hh v

/-- Actual open piece of the exact clock fibre, with the very same
second coordinate used across the split chart. -/
def actualCoareaSplitFibreOpen (c : F) : Opens K :=
  ⟨actualFixedLevelAxis c ⁻¹' a.target,
    a.open_target.preimage (continuous_const.prodMk continuous_id)⟩

def actualCoareaSplitFibreInverse (c : F) (z : actualCoareaSplitFibreOpen a c) : X :=
  a.symm (c,z.val)

theorem actual_coarea_split_fibre_inverse_smooth (c : F) :
    ContMDiff IK IB ∞ (actualCoareaSplitFibreInverse a c) := by
  exact a.contMDiffOn_invFun.comp_contMDiff
    ((actual_fixed_level_axis_smooth c).comp contMDiff_subtype_val) (fun z => z.property)

include hFirst in
theorem actual_coarea_split_fibre_moment (c : F) (z : actualCoareaSplitFibreOpen a c) :
    f (actualCoareaSplitFibreInverse a c z)=c :=
  actual_coarea_split_moment_value a f hFirst (c,z.val) z.property

private theorem actual_coarea_open_model_inclusion (U : Opens K) (z : U) :
    HasMFDerivAt IK IK (Subtype.val : U→K) z (ContinuousLinearMap.id ℝ K) := by
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  have hz : extChartAt IK z z=z.val := rfl
  rw [hz,ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ]
  have h := Opens.chartAt_subtype_val_symm_eventuallyEq (H:=K) U (x:=z)
  have he : writtenInExtChartAt IK IK z (Subtype.val : U→K)=ᶠ[𝓝 z.val] id := by
    change (Subtype.val ∘ (chartAt K z).symm)=ᶠ[𝓝 z.val] id
    exact h.symm
  exact (hasFDerivAt_id z.val).congr_of_eventuallyEq he

/-- Its derivative is exactly the zero-clock slice of the inverse
submersion derivative, in the inherited open-subtype chart. -/
theorem actual_coarea_split_fibre_inverse_jet (c : F) (z : actualCoareaSplitFibreOpen a c) (v : K) :
    (mfderiv IK IB (actualCoareaSplitFibreInverse a c) z : K→L[ℝ]B) v =
      actualCoareaSplitInverseJet a (c,z.val) z.property (0,v) := by
  let A : K→L[ℝ](F×K) := (0 : K→L[ℝ]F).prod (ContinuousLinearMap.id ℝ K)
  have hAxis : HasMFDerivAt IK IP (actualFixedLevelAxis (K:=K) c) z.val A :=
    ((hasFDerivAt_const (𝕜:=ℝ) c z.val).prodMk (hasFDerivAt_id (𝕜:=ℝ) z.val)).hasMFDerivAt
  have hi : HasMFDerivAt IK IK (Subtype.val : actualCoareaSplitFibreOpen a c→K) z
      (ContinuousLinearMap.id ℝ K) := actual_coarea_open_model_inclusion _ z
  have hj : HasMFDerivAt IP IB a.symm (c,z.val)
      (actualCoareaSplitInverseJet a (c,z.val) z.property).toContinuousLinearMap :=
    (actual_coarea_split_inverse_localDiff a (c,z.val) z.property).mdifferentiableAt (by simp) |>.hasMFDerivAt
  exact DFunLike.congr_fun (hj.comp z (hAxis.comp z hi)).mfderiv v
end Slice

section Original
variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IK" => 𝓘(ℝ,KS)
local notation "IP" => 𝓘(ℝ,TD×KS)

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)

include hμ in
theorem exists_actual_coarea_slice_split_chart
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G => t.1*t.2)) (x : X) :
    ∃ a : PartialDiffeomorph IB IP X (TD×KS) ∞,
      x∈a.source ∧ ∀ y∈a.source,(a y).1=W.moment μ y := by
  let h := W.moment_submersion μ hμ hmul
  let m := W.moment μ
  let p : ActualNativeFixedLevel m (m x) := ⟨x,rfl⟩
  exact exists_actual_native_CInfinity_split_projection_chart m h.1 x (h.2 x)
    (actual_native_fixed_level_standard_finrank m (m x) (fun p=>h.2 p.val) p)

variable
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)

/-- Literal local lift to the true moment-level atlas, for every
clock value through this same chart, not only the central value. -/
def actualCoareaSplitFibreLift (c : TD) :
    actualCoareaSplitFibreOpen a c→W.Level μ c :=
  actualNativeFixedLevelLift (W.moment μ) c (actualCoareaSplitFibreInverse a c)
    (actual_coarea_split_fibre_moment a (W.moment μ) hFirst c)

include hμ in
theorem actual_coarea_split_fibre_lift_smooth
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G => t.1*t.2)) (c : TD) :
    letI := W.levelChart μ c hμ hmul
    ContMDiff IK IK ∞ (actualCoareaSplitFibreLift W μ a hFirst c) :=
  W.levelLift_smooth μ c hμ hmul _ (actual_coarea_split_fibre_inverse_smooth a c)
    (actual_coarea_split_fibre_moment a (W.moment μ) hFirst c)
end Original

#print axioms actual_coarea_split_inverse_moment_jet
#print axioms actual_coarea_split_fibre_inverse_jet
#print axioms exists_actual_coarea_slice_split_chart
#print axioms actual_coarea_split_fibre_lift_smooth
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
