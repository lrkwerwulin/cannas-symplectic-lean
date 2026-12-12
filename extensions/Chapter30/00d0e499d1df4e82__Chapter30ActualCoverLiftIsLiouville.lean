import CannasHarness.Chapter30ActualCoverAdaptedNativeAtlas
import CannasHarness.Chapter30ActualCoverBorelLiftAndDegree
import CannasHarness.Chapter30ActualNativeFiniteCoverHamiltonian
import CannasHarness.CodexAIGCVolume

/-! The independently constructed Borel lift is proved to be the
actual Liouville measure of the signed pullback form in genuine
common coordinates. The finite-cover factor is then applied to
that same measure, not used to define it. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
noncomputable section
open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualCoverLiouville
open Ch30FiniteCoverVolume
open CannasHarness

variable {n : ℕ} {B H P N : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace H]
  [TopologicalSpace P] [ChartedSpace H P] [MeasurableSpace P] [BorelSpace P]
  [TopologicalSpace N] [ChartedSpace (RealCoordinates (2*n)) N]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ N] [MeasurableSpace N] [BorelSpace N]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
variable (I : ModelWithCorners ℝ B H) (q : P→N)
  (hq : IsLocalDiffeomorph I 𝓘(ℝ,RealCoordinates (2*n)) ∞ q)

def actualCoverAdaptedSignedPullback (v : SymplecticForm ES N) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) I q hq
    letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
    SymplecticForm ES P := by
  letI := actualCoverAdaptedChartedSpace (E:=ES) I q hq
  letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
  exact actualNativeLocalDiffPullbackSymplectic q (actual_cover_adapted_local_diffeomorph I q hq) v

omit [MeasurableSpace P] [BorelSpace P] [MeasurableSpace N] [BorelSpace N] in
theorem actual_cover_adapted_signed_pullback_is_literal (v : SymplecticForm ES N) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) I q hq
    letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
    (actualCoverAdaptedSignedPullback (n:=n) I q hq v).form=Form.pullback (E:=ES) (F:=ES) q v.form := rfl

omit [MeasurableSpace P] [BorelSpace P] [MeasurableSpace N] [BorelSpace N] in
/-- Equality of the actual chartwise alternating tensors, not just
an equality of densities or a claim about unspecified Jacobians. -/
theorem actual_cover_adapted_signed_chart_tensors (v : SymplecticForm ES N) (p : P) (t : ES) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) I q hq
    letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
    t∈(chartAt ES p).target →
      Form.inChart (actualCoverAdaptedSignedPullback (n:=n) I q hq v).form p t=
      Form.inChart v.form (q p) t := by
  letI := actualCoverAdaptedChartedSpace (E:=ES) I q hq
  letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
  intro ht
  let b := chartAt ES (q p)
  let c := chartAt ES p
  have hEq : EqOn (q ∘ c.symm) b.symm c.target := actual_cover_adapted_inverse_projection_eq I q hq p
  have he : (q ∘ c.symm)=ᶠ[𝓝 t] b.symm :=
    Filter.eventuallyEq_of_mem (c.open_target.mem_nhds ht) (fun _ hy=>hEq hy)
  have hs : MDifferentiableAt IE IE c.symm t :=
    ((contMDiffOn_chart_symm (I:=IE) (n:=∞) (x:=p) t ht).contMDiffAt
      (c.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
  have hq₀ : MDifferentiableAt IE IE q (c.symm t) :=
    ((actual_cover_adapted_local_diffeomorph I q hq).contMDiff).mdifferentiableAt (by simp)
  have hD := (mfderiv_comp t hq₀ hs).symm.trans (he.mfderiv_eq (I:=IE) (I':=IE))
  apply ContinuousAlternatingMap.ext
  intro a
  change v.form (q (c.symm t)) ((mfderiv IE IE q (c.symm t) : ES→L[ℝ]ES) ∘
      (mfderiv IE IE c.symm t : ES→L[ℝ]ES) ∘ a) =
    v.form (b.symm t) ((mfderiv IE IE b.symm t : ES→L[ℝ]ES) ∘ a)
  have hPt : q (c.symm t)=b.symm t := hEq ht
  have hSeq : ((mfderiv IE IE q (c.symm t) : ES→L[ℝ]ES) ∘
      (mfderiv IE IE c.symm t : ES→L[ℝ]ES) ∘ a) =
      (mfderiv IE IE b.symm t : ES→L[ℝ]ES) ∘ a :=
    funext fun i=>DFunLike.congr_fun hD (a i)
  exact congrArg₂ (fun (z : N) (u : Fin 2→ES)=>v.form z u) hPt hSeq

/-- Any Borel lift constructed with the sheet criterion is
literally the actual Liouville measure for the pullback. No
Jacobian law for the cover is supplied as a hypothesis. -/
def actualCoverAdaptedLiouvilleFromBorelLift
    (v : SymplecticForm ES N) (ν : LiouvilleMeasure v)
    (η : Measure P) (hLift : ∀ S : Set P,MeasurableSet S → InjOn q S → η S=ν.measure (q '' S)) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) I q hq
    letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
    LiouvilleMeasure (actualCoverAdaptedSignedPullback (n:=n) I q hq v) := by
  letI := actualCoverAdaptedChartedSpace (E:=ES) I q hq
  letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
  refine ⟨η,?_⟩
  intro p T hT hTsub
  let b := chartAt ES (q p)
  let c := chartAt ES p
  let A := actualCoverChosenNativeGerm I q hq p
  let S := c.symm '' T
  have hEq : EqOn (q ∘ c.symm) b.symm c.target := actual_cover_adapted_inverse_projection_eq I q hq p
  have hbt : c.target⊆b.target := fun _ hx=>hx.1
  have hAq : EqOn q A A.source := (actual_cover_chosen_native_germ_spec I q hq p).2
  have hs : S⊆A.source := by
    rintro _ ⟨t,ht,rfl⟩
    exact (c.map_target (hTsub ht)).1
  have hIn : InjOn q S := by
    intro x hx y hy hxy
    exact A.injOn (hs hx) (hs hy) ((hAq (hs hx)).symm.trans (hxy.trans (hAq (hs hy))))
  have hMeas : MeasurableSet S := by
    let f : c.target→P := fun x=>c.symm x
    have hf : MeasurableEmbedding f := c.symm.isOpenEmbedding_restrict.measurableEmbedding
    have he : f '' ((Subtype.val : c.target→ES) ⁻¹' T)=S := by
      ext x
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨a.val,ha,rfl⟩
      · rintro ⟨t,ht,rfl⟩
        exact ⟨⟨t,hTsub ht⟩,ht,rfl⟩
    exact he ▸ hf.measurableSet_image.mpr (measurable_subtype_coe hT)
  have hIm : q '' S=b.symm '' T := by
    change q '' (c.symm '' T)=_
    rw [←image_comp]
    exact (hEq.mono hTsub).image_eq
  change η S=_
  rw [hLift S hMeas hIn,hIm,ν.local_density (q p) T hT (hTsub.trans hbt)]
  apply setLIntegral_congr_fun hT
  intro t ht
  let f (A : ContinuousAlternatingMap ℝ ES ℝ (Fin 2)) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.sqrt (Matrix.det (show Matrix (Fin (2*n)) (Fin (2*n)) ℝ from
      fun i j=>A ![EuclideanSpace.single i 1,EuclideanSpace.single j 1])))
  exact congrArg f (actual_cover_adapted_signed_chart_tensors (n:=n) I q hq v p t (hTsub ht)).symm

/-- Existence and finite-degree scaling of the actual Liouville
measure for the signed pullback in common coordinates. The
upstairs measure is constructed first and independently checked. -/
theorem exists_actual_adapted_cover_Liouville_with_degree
    [LindelofSpace P] [LindelofSpace N] (v : SymplecticForm ES N) (ν : LiouvilleMeasure v)
    (hCover : IsCoveringMap q) (d : ℕ)
    (hCard : ∀ y : N,Nonempty ((q ⁻¹' {y}) ≃ Fin d)) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) I q hq
    letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
    ∃ η : LiouvilleMeasure (actualCoverAdaptedSignedPullback (n:=n) I q hq v),
      (∀ S : Set P,MeasurableSet S → InjOn q S → η.measure S=ν.measure (q '' S)) ∧
      Measure.map q η.measure=(d:ℝ≥0∞) • ν.measure := by
  letI := actualCoverAdaptedChartedSpace (E:=ES) I q hq
  letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
  obtain ⟨m,hM⟩ := exists_actual_local_homeomorph_borel_measure_lift q ν.measure hq.isLocalHomeomorph
  let η := actualCoverAdaptedLiouvilleFromBorelLift (n:=n) I q hq v ν m hM
  have hMeasure : η.measure=m := rfl
  refine ⟨η,?_,?_⟩
  · rw [hMeasure]
    exact hM
  · rw [hMeasure]
    exact actual_cover_lift_pushforward_eq_degree q ν.measure m hq.contMDiff.continuous
      hCover d hCard hM

#print axioms actual_cover_adapted_signed_pullback_is_literal
#print axioms actual_cover_adapted_signed_chart_tensors
#print axioms actualCoverAdaptedLiouvilleFromBorelLift
#print axioms exists_actual_adapted_cover_Liouville_with_degree
end CannasHarness.Smooth.Ch30ActualCoverLiouville
