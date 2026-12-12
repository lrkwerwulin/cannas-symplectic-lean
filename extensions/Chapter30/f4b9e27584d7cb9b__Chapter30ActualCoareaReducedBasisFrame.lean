import CannasHarness.Chapter30ActualCoareaSplitFibreChart
import CannasHarness.Chapter30ActualBetaArbitraryParamJacobian
import CannasHarness.Chapter30ActualCoareaBorelChangeOfVariables
import CannasHarness.Chapter30ActualOriginalCoarseBetaOverlapAtPoint

/-! The square root in the actual coarea formula is exactly the
absolute signed reduced top form in the basis d. Euclidean volume
maps to the normalized Haar of this very basis, not to an
unspecified multiple. The total parameter is used only on its
genuine open split-level domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
noncomputable section
open Set Function Topology TopologicalSpace Module MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualTopWedge
open Ch30ActualReducedBeta Ch30ActualCoarseBetaAgreement Ch30FiniteCoverVolume

section Frame
variable {K J : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Fintype J] [DecidableEq J] {m : ℕ}
local notation "EU" => RealCoordinates (2*m)

def actualCoareaReducedBasisFrame (d : Basis J ℝ K) (k : Fin (2*m)≃J) : EU≃L[ℝ]K :=
  ((actualLiouvilleOrderedBasis m).equiv d k).toContinuousLinearEquiv

omit [FiniteDimensional ℝ K] [Fintype J] [DecidableEq J] in
theorem actual_coarea_reduced_basis_frame_apply (d : Basis J ℝ K) (k : Fin (2*m)≃J)
    (i : Fin (2*m)) :
    actualCoareaReducedBasisFrame d k (actualLiouvilleOrderedBasis m i)=d (k i) :=
  (actualLiouvilleOrderedBasis m).equiv_apply i d k

omit [DecidableEq J] in
theorem actual_coarea_reduced_frame_map_volume [MeasurableSpace K] [BorelSpace K]
    (d : Basis J ℝ K) (k : Fin (2*m)≃J) :
    Measure.map (actualCoareaReducedBasisFrame d k) volume = d.addHaar := by
  let E := actualCoareaReducedBasisFrame d k
  have hb : (actualLiouvilleOrderedBasis m).map E.toLinearEquiv = d.reindex k.symm := by
    refine DFunLike.ext _ _ fun i=>?_
    rw [Basis.map_apply,Basis.reindex_apply,Equiv.symm_symm]
    exact actual_coarea_reduced_basis_frame_apply d k i
  have hv : (actualLiouvilleOrderedBasis m).addHaar=(volume : Measure EU) :=
    (EuclideanSpace.basisFun _ ℝ).addHaar_eq_volume
  rw [←hv,Basis.map_addHaar,hb,Basis.addHaar_reindex]

omit [FiniteDimensional ℝ K] [DecidableEq J] in
theorem exists_actual_coarea_reduced_frame_order
    (d : Basis J ℝ K) (e : EU≃L[ℝ]K) :
    Nonempty (Fin (2*m)≃J) := by
  have h := Module.finrank_eq_card_basis (d.map e.symm.toLinearEquiv)
  rw [finrank_euclideanSpace_fin] at h
  exact ⟨Fintype.equivOfCardEq ((Fintype.card_fin (2*m)).trans h)⟩
end Frame

section SplitParameter
variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n m : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IK" => 𝓘(ℝ,KS)
local notation "EU" => RealCoordinates (2*m)
local notation "IE" => 𝓘(ℝ,EU)
variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)

def actualCoareaTotalSplitFibreLift (c : TD) (p : W.Level μ c) (z : KS) : W.Level μ c := by
  classical
  exact if hz : z∈actualCoareaSplitFibreOpen a c then
    actualCoareaSplitFibreLift W μ a hFirst c ⟨z,hz⟩ else p

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ X]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] in
theorem actual_coarea_total_split_fibre_lift_apply (c : TD) (p : W.Level μ c)
    (z : actualCoareaSplitFibreOpen a c) :
    actualCoareaTotalSplitFibreLift W μ a hFirst c p z.val =
      actualCoareaSplitFibreLift W μ a hFirst c z := by
  unfold actualCoareaTotalSplitFibreLift
  rw [dif_pos z.property]

include hμ hmul hFirst in
theorem actual_coarea_total_split_fibre_lift_smoothAt (c : TD) (p : W.Level μ c)
    (z : actualCoareaSplitFibreOpen a c) :
    letI := W.levelChart μ c hμ hmul
    ContMDiffAt IK IK ∞ (actualCoareaTotalSplitFibreLift W μ a hFirst c p) z.val := by
  letI := W.levelChart μ c hμ hmul
  apply (contMDiffAt_subtype_iff (x:=z)).1
  have h := actual_coarea_split_fibre_lift_smooth W μ hμ a hFirst hmul c
  have he : (fun v : actualCoareaSplitFibreOpen a c =>
      actualCoareaTotalSplitFibreLift W μ a hFirst c p v.val) =
      actualCoareaSplitFibreLift W μ a hFirst c :=
    funext (actual_coarea_total_split_fibre_lift_apply W μ a hFirst c p)
  rw [he]
  exact h.contMDiffAt

private theorem actual_coarea_open_model_derivative {K : Type*}
    [NormedAddCommGroup K] [NormedSpace ℝ K] (U : Opens K) (z : U) :
    HasMFDerivAt 𝓘(ℝ,K) 𝓘(ℝ,K) (Subtype.val : U→K) z (ContinuousLinearMap.id ℝ K) := by
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  have hz : extChartAt 𝓘(ℝ,K) z z=z.val := rfl
  rw [hz,ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ]
  have h := Opens.chartAt_subtype_val_symm_eventuallyEq (H:=K) U (x:=z)
  have he : writtenInExtChartAt 𝓘(ℝ,K) 𝓘(ℝ,K) z (Subtype.val : U→K)=ᶠ[𝓝 z.val] id := by
    change (Subtype.val ∘ (chartAt K z).symm)=ᶠ[𝓝 z.val] id
    exact h.symm
  exact (hasFDerivAt_id z.val).congr_of_eventuallyEq he

include hμ hmul hFirst in
theorem actual_coarea_total_split_fibre_lift_jet (c : TD) (p : W.Level μ c)
    (z : actualCoareaSplitFibreOpen a c) :
    letI := W.levelChart μ c hμ hmul
    (mfderiv IK IK (actualCoareaTotalSplitFibreLift W μ a hFirst c p) z.val : KS→L[ℝ]KS) =
      mfderiv IK IK (actualCoareaSplitFibreLift W μ a hFirst c) z := by
  letI := W.levelChart μ c hμ hmul
  let F := actualCoareaTotalSplitFibreLift W μ a hFirst c p
  let f := actualCoareaSplitFibreLift W μ a hFirst c
  have hV := actual_coarea_open_model_derivative _ z
  have hF₀ := actual_coarea_total_split_fibre_lift_smoothAt W μ hμ hmul a hFirst c p z
  have hF := (hF₀.mdifferentiableAt (by simp)).hasMFDerivAt
  have he : F∘(Subtype.val : actualCoareaSplitFibreOpen a c→KS)=f :=
    funext (actual_coarea_total_split_fibre_lift_apply W μ a hFirst c p)
  have h := (hF.comp z hV).mfderiv
  rw [he] at h
  change (mfderiv IK IK f z : KS→L[ℝ]KS) =
    (mfderiv IK IK F z.val : KS→L[ℝ]KS).comp (ContinuousLinearMap.id ℝ KS) at h
  simpa only [ContinuousLinearMap.comp_id] using h.symm

variable {J : Type*} [Fintype J] [DecidableEq J]

def actualCoareaEuclideanReducedParam (c : TD) (p : W.Level μ c)
    (d : Basis J ℝ KS) (k : Fin (2*m)≃J) : EU→W.Level μ c :=
  actualCoareaTotalSplitFibreLift W μ a hFirst c p ∘ actualCoareaReducedBasisFrame d k

omit [Fintype J] [DecidableEq J] in
include hμ hmul hFirst in
theorem actual_coarea_euclidean_reduced_param_smoothAt (c : TD) (p : W.Level μ c)
    (d : Basis J ℝ KS) (k : Fin (2*m)≃J)
    (x : EU) (hx : actualCoareaReducedBasisFrame d k x∈actualCoareaSplitFibreOpen a c) :
    letI := W.levelChart μ c hμ hmul
    ContMDiffAt IE IK ∞ (actualCoareaEuclideanReducedParam W μ a hFirst c p d k) x := by
  letI := W.levelChart μ c hμ hmul
  exact (actual_coarea_total_split_fibre_lift_smoothAt W μ hμ hmul a hFirst c p ⟨_,hx⟩).comp x
    (actualCoareaReducedBasisFrame d k).toContinuousLinearMap.contMDiff.contMDiffAt

include hμ hmul hFirst in
theorem actual_coarea_euclidean_reduced_abs_signed (c : TD) (p : W.Level μ c)
    (d : Basis J ℝ KS) (k : Fin (2*m)≃J) (hω : ψ.IsSymplectic w)
    (x : EU) (hx : actualCoareaReducedBasisFrame d k x∈actualCoareaSplitFibreOpen a c) :
    letI := W.levelChart μ c hμ hmul
    letI := W.levelIsManifold μ c hμ hmul
    ENNReal.ofReal |actualBetaParamSigned (actualOriginalWindowBeta hω μ hμ hmul W c)
      (actualCoareaEuclideanReducedParam W μ a hFirst c p d k) x| =
        actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d
          (c,actualCoareaReducedBasisFrame d k x) := by
  letI := W.levelChart μ c hμ hmul
  letI := W.levelIsManifold μ c hμ hmul
  let E := actualCoareaReducedBasisFrame d k
  let F := actualCoareaTotalSplitFibreLift W μ a hFirst c p
  let f := actualCoareaSplitFibreLift W μ a hFirst c
  let j := actualCoareaEuclideanReducedParam W μ a hFirst c p d k
  let v : actualCoareaSplitFibreOpen a c := ⟨E x,hx⟩
  let β := actualOriginalWindowBeta hω μ hμ hmul W c
  let β₀ := actualCoareaPulledSliceBeta W μ hμ hmul a hFirst c
  let C := Form.pullback (E:=EU) j β.form x
  let C₂ := actualAlternatingTwoBilin C.toAlternatingMap
  have hj : j x=f v := actual_coarea_total_split_fibre_lift_apply W μ a hFirst c p v
  have hJ : (mfderiv IE IK j x : EU→L[ℝ]KS) =
      (mfderiv IK IK f v : KS→L[ℝ]KS).comp E.toContinuousLinearMap := by
    have hF₀ := actual_coarea_total_split_fibre_lift_smoothAt W μ hμ hmul a hFirst c p v
    have hF := (hF₀.mdifferentiableAt (by simp)).hasMFDerivAt
    have hE := E.toContinuousLinearMap.hasFDerivAt (x:=x) |>.hasMFDerivAt
    have hj₀ := (hF.comp x hE).mfderiv
    change (mfderiv IE IK j x : EU→L[ℝ]KS) =
      (mfderiv IK IK F (E x) : KS→L[ℝ]KS).comp E.toContinuousLinearMap at hj₀
    exact hj₀.trans (congrArg (fun T : KS→L[ℝ]KS=>T.comp E.toContinuousLinearMap)
      (actual_coarea_total_split_fibre_lift_jet W μ hμ hmul a hFirst c p v))
  have hEval (u y : EU) : C₂ u y=Form.eval₂ β₀ v (E u) (E y) := by
    change Form.eval₂ (Form.pullback (E:=EU) j β.form) x u y=_
    rw [actual_cover_native_form_pullback_eval₂,hJ,hj]
    change Form.eval₂ β.form (f v) ((mfderiv IK IK f v : KS→L[ℝ]KS) (E u))
      ((mfderiv IK IK f v : KS→L[ℝ]KS) (E y)) = _
    exact (actual_cover_native_form_pullback_eval₂ f β.form v (E u) (E y)).symm
  let o := actualPairedChartOrder m
  let q : Fin m×Bool→EU := actualLiouvilleOrderedBasis m ∘ o
  let A := actualCoareaSliceBetaMatrix W μ hμ hmul a hFirst d c v
  let A₀ : Matrix (Fin m×Bool) (Fin m×Bool) ℝ := fun i l=>C₂ (q i) (q l)
  have hND (u : EU) (hu : ∀ y : EU,C₂ u y=0) : u=0 := by
    apply E.injective
    rw [map_zero]
    apply actual_coarea_pulled_slice_beta_nonDegenerate W μ hμ hmul a hFirst hω c v
    intro y
    obtain ⟨t,rfl⟩ := E.surjective y
    exact (hEval u t).symm.trans (hu t)
  have hA : A₀ = A.submatrix (o.trans k) (o.trans k) := by
    ext i l
    change C₂ (q i) (q l) = Form.eval₂ β₀ v (d (k (o i))) (d (k (o l)))
    rw [hEval]
    change Form.eval₂ β₀ v (E (actualLiouvilleOrderedBasis m (o i)))
      (E (actualLiouvilleOrderedBasis m (o l))) = _
    rw [actual_coarea_reduced_basis_frame_apply,actual_coarea_reduced_basis_frame_apply]
  have hDim : Module.finrank ℝ EU=2*m := by rw [finrank_euclideanSpace_fin]
  have ht := actual_nondegenerate_sqrt_skew_det_eq_abs_normalized_top_wedge m hDim C₂
    (actual_alternating_two_bilin_isAlt C.toAlternatingMap) hND q
  change Real.sqrt A₀.det=|actualBetaParamSigned β j x| at ht
  rw [hA,Matrix.det_submatrix_equiv_self] at ht
  unfold actualCoareaReducedCoordinateDensity
  have hy : (c,actualCoareaReducedBasisFrame d k x)∈a.target := hx
  rw [dif_pos hy]
  exact congrArg ENNReal.ofReal ht.symm
end SplitParameter

#print axioms actual_coarea_reduced_basis_frame_apply
#print axioms actual_coarea_reduced_frame_map_volume
#print axioms exists_actual_coarea_reduced_frame_order
#print axioms actual_coarea_total_split_fibre_lift_smoothAt
#print axioms actual_coarea_total_split_fibre_lift_jet
#print axioms actual_coarea_euclidean_reduced_param_smoothAt
#print axioms actual_coarea_euclidean_reduced_abs_signed
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
