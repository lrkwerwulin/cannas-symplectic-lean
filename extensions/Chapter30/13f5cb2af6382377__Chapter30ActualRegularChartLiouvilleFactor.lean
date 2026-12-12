import CannasHarness.Chapter30ActualRegularChartSkewBlocks

/-! The residual block is the actual signed reduced beta on each
literal slice, pulled back by its true level-coordinate lift.
Its determinant and the ambient determinant therefore give the
pointwise Liouville coarea factor. This does not yet integrate
over a phase chart or assert any quotient volume. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2950000
noncomputable section
open Set Function Topology TopologicalSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30FiniteCoverVolume Ch30LiteralLiouville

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
local notation "IS" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IK" => 𝓘(ℝ,KS)
local notation "IP" => ModelWithCorners.prod ID IB

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)

def actualCoareaPulledSliceBeta (c : TD) : Form KS (actualCoareaSplitFibreOpen a c) 2 :=
  letI := W.levelChart μ c hμ hmul
  Form.pullback (E:=KS) (actualCoareaSplitFibreLift W μ a hFirst c)
    (Form.pullback (E:=KS) (W.levelAnchor μ c) w.form)

include hμ hmul hFirst in
theorem actual_coarea_reduced_chart_jet_bijective
    (c : TD) (z : actualCoareaSplitFibreOpen a c) :
    letI := W.levelChart μ c hμ hmul
    Bijective (mfderiv IK IK (actualCoareaSplitFibreLift W μ a hFirst c) z : KS→L[ℝ]KS) := by
  letI := W.levelChart μ c hμ hmul
  let s := actualCoareaSplitFibreLift W μ a hFirst c
  let i : W.Level μ c→X := Subtype.val
  let j := actualCoareaSplitFibreInverse a c
  let J : KS→L[ℝ]KS := mfderiv IK IK s z
  let P : KS→L[ℝ]B := mfderiv IK IB i (s z)
  have hS : HasMFDerivAt IK IK s z J :=
    ((actual_coarea_split_fibre_lift_smooth W μ hμ a hFirst hmul c).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hI : HasMFDerivAt IK IB i (s z) P :=
    ((W.levelIncl_smooth μ c hμ hmul).mdifferentiableAt (by simp)).hasMFDerivAt
  have hf : i∘s=j := rfl
  have hh : (mfderiv IK IB j z : KS→L[ℝ]B)=P.comp J := hf ▸ (hI.comp z hS).mfderiv
  have hinj : Injective J := by
    intro u v huv
    have hd := congrArg P huv
    change (P.comp J) u = (P.comp J) v at hd
    rw [←hh] at hd
    have he := (actual_coarea_split_fibre_inverse_jet a c z u).symm.trans
      (hd.trans (actual_coarea_split_fibre_inverse_jet a c z v))
    exact congrArg Prod.snd ((actualCoareaSplitInverseJet a (c,z.val) z.property).injective he)
  let Jlin : KS→ₗ[ℝ]KS := J.toLinearMap
  exact ⟨hinj,(LinearMap.injective_iff_surjective (f:=Jlin)).mp (show Injective Jlin from hinj)⟩

include hμ hmul hFirst in
theorem actual_coarea_pulled_slice_beta_nonDegenerate
    (hω : ψ.IsSymplectic w) (c : TD) (z : actualCoareaSplitFibreOpen a c) (u : KS)
    (h : ∀ v : KS,Form.eval₂ (actualCoareaPulledSliceBeta W μ hμ hmul a hFirst c) z u v=0) :
    u=0 := by
  letI := W.levelChart μ c hμ hmul
  let s := actualCoareaSplitFibreLift W μ a hFirst c
  let β := Form.pullback (E:=KS) (W.levelAnchor μ c) w.form
  have hβ : β.IsSymplectic := (W.canonical_level_symplectic_and_product μ c hμ hmul hω).2.1
  let J : KS→L[ℝ]KS := mfderiv IK IK s z
  have hJ := actual_coarea_reduced_chart_jet_bijective W μ hμ hmul a hFirst c z
  have hZero : J u=0 := by
    apply hβ.2.2 (s z) (J u)
    intro v
    obtain ⟨k,rfl⟩ := hJ.2 v
    exact (actual_cover_native_form_pullback_eval₂ s β z u k).symm.trans (h k)
  exact hJ.1 (hZero.trans (map_zero J).symm)

variable {I J : Type*} [Fintype I] [DecidableEq I]
  (b : Basis I ℝ D) (d : Basis J ℝ (ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)))

def actualCoareaSliceBetaMatrix (c : TD) (z : actualCoareaSplitFibreOpen a c) : Matrix J J ℝ :=
  fun i j => Form.eval₂ (actualCoareaPulledSliceBeta W μ hμ hmul a hFirst c) z (d i) (d j)

include hμ hmul hFirst in
theorem actual_coarea_original_reduced_block_eq_beta
    (hω : ψ.IsSymplectic w) (g : G) (y : TD×KS) (hy : y∈a.target) (T : D≃L[ℝ]D) :
    actualCoareaReducedBlock (actualCoareaAmbientSkew W a g y hy T b d w) =
      actualCoareaSliceBetaMatrix W μ hμ hmul a hFirst d y.1 ⟨y.2,hy⟩ := by
  letI := W.levelChart μ y.1 hμ hmul
  let z : actualCoareaSplitFibreOpen a y.1 := ⟨y.2,hy⟩
  let s := actualCoareaSplitFibreLift W μ a hFirst y.1
  let j := actualCoareaSplitFibreInverse a y.1
  let k : actualCoareaSplitFibreOpen a y.1→G×X := fun v => (g,j v)
  let F : actualCoareaSplitFibreOpen a y.1→M := W.ambient∘k
  let D₀ : (D×B)→L[ℝ]ES := mfderiv IP IS W.ambient (k z)
  let D₁ : KS→L[ℝ]B := mfderiv IK IB j z
  let L := actualCoareaProductJet W a g y hy T
  have hs := actual_coarea_split_fibre_lift_smooth W μ hμ a hFirst hmul y.1
  have hj := actual_coarea_split_fibre_inverse_smooth a y.1
  have hK : HasMFDerivAt IK IP k z ((0 : KS→L[ℝ]D).prod D₁) :=
    (hasMFDerivAt_const (I:=IK) (I':=ID) g z).prodMk
      (hj.mdifferentiableAt (by simp)).hasMFDerivAt
  have hDF : HasMFDerivAt IK IS F z (D₀.comp ((0 : KS→L[ℝ]D).prod D₁)) :=
    (W.ambient_localDiff.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp z hK
  have hSame (v : KS) : (mfderiv IK IS F z : KS→L[ℝ]ES) v = L (0,(0,v)) := by
    have h := DFunLike.congr_fun hDF.mfderiv v
    have hv : D₁ v=actualCoareaSplitInverseJet a (y.1,z.val) z.property (0,v) :=
      actual_coarea_split_fibre_inverse_jet a y.1 z v
    have hL : L (0,(0,v))=D₀ (0,actualCoareaSplitInverseJet a (y.1,z.val) z.property (0,v)) := by
      change D₀ (T 0,_) = D₀ (0,_)
      exact congrArg D₀ (Prod.ext (map_zero T) rfl)
    exact h.trans ((congrArg (fun v' : B=>D₀ (0,v')) hv).trans hL.symm)
  let A := W.levelAnchor μ y.1
  have hA := W.levelAnchor_smooth μ y.1 hμ hmul
  have hψ : ContMDiff IS IS ∞ (ψ.action g) :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hE : F=ψ.action g ∘ (A∘s) := funext fun v => W.ambient_apply (k v)
  have hForm : Form.pullback (E:=KS) F w.form = actualCoareaPulledSliceBeta W μ hμ hmul a hFirst y.1 := by
    rw [hE,actual_native_cover_form_pullback_comp (A∘s) (ψ.action g) (hA.comp hs) hψ,
      hω g,actual_native_cover_form_pullback_comp s A hs hA]
    rfl
  ext i j'
  unfold actualCoareaReducedBlock actualCoareaAmbientSkew actualCoareaSliceBetaMatrix
  rw [actual_coarea_basis_reduced,actual_coarea_basis_reduced]
  have h := (actual_cover_native_form_pullback_eval₂ F w.form z (d i) (d j')).symm
  rw [hSame,hSame,hForm] at h
  exact h

include hμ hmul hFirst in
/-- The original local ambient density in the actual paired frame
is reduced beta density times the left-trivialized phase chart
Jacobian. Clock coordinates were not rescaled: their frame is
the exact continuous dual of the Lie frame. -/
theorem actual_coarea_original_phase_slice_liouville_factor [Fintype J] [DecidableEq J]
    (hω : ψ.IsSymplectic w) (g : G) (y : TD×KS) (hy : y∈a.target) (T : D≃L[ℝ]D) :
    Real.sqrt (actualCoareaAmbientSkew W a g y hy T b d w).det =
      |LinearMap.det (T.trans (actualCoareaLeftPhaseJet hmul g).symm).toLinearEquiv.toLinearMap| *
      Real.sqrt (actualCoareaSliceBetaMatrix W μ hμ hmul a hFirst d y.1 ⟨y.2,hy⟩).det := by
  let A := actualCoareaAmbientSkew W a g y hy T b d w
  have he := actual_coarea_original_reduced_block_eq_beta W μ hμ hmul a hFirst b d hω g y hy T
  have hR : 0 < (actualCoareaReducedBlock A).det := by
    change 0 < (actualCoareaReducedBlock (actualCoareaAmbientSkew W a g y hy T b d w)).det
    rw [he]
    exact actual_nondegenerate_alternating_two_form_coordinate_det_pos d
      (actualCoareaPulledSliceBeta W μ hμ hmul a hFirst y.1 ⟨y.2,hy⟩)
      (fun u hu=>actual_coarea_pulled_slice_beta_nonDegenerate W μ hμ hmul a hFirst hω y.1 _ u hu)
  have h := actual_phase_moment_sqrt_skew_det A
    (actual_coarea_ambient_skew_transpose W a g y hy T b d w)
    (actual_coarea_original_phase_phase_zero W a g y hy T b d w μ hμ hFirst hmul)
    (actual_coarea_original_phase_reduced_zero W a g y hy T b d w μ hμ hFirst hmul)
    (actual_coarea_original_ambient_det_pos W a g y hy T b d w).le hR.le
  change Real.sqrt A.det = _
  rw [h,he,actual_coarea_original_phase_moment_det W a g y hy T b d w μ hμ hFirst hmul]

#print axioms actual_coarea_reduced_chart_jet_bijective
#print axioms actual_coarea_pulled_slice_beta_nonDegenerate
#print axioms actual_coarea_original_reduced_block_eq_beta
#print axioms actual_coarea_original_phase_slice_liouville_factor
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
