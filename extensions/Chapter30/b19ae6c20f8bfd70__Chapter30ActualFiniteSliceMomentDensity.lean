import CannasHarness.Chapter30ActualNativeFiniteCoverHamiltonian
import CannasHarness.Chapter30ActualFiniteSliceOrbitCover

/-! Restrict the very original Liouville measure to an actual open
orbit window, construct the native pullback forms, and normalize
a measured slice presentation without replacing the original
measure. The remaining local smooth geometry and upstairs density
are stated as explicit premises. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30FiniteCoverVolume

section OriginalOpenRestriction
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (RealCoordinates (2*n)) M] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)

omit [IsManifold IE ∞ M] in
/-- The true inclusion of an original open subset is a native
local diffeomorphism, with the stock local open inverse. -/
theorem actual_dh_open_inclusion_local_diff (O : Opens M) :
    IsLocalDiffeomorph IE IE ∞ (Subtype.val : O→M) := by
  intro x
  let a := O.openPartialHomeomorphSubtypeCoe ⟨x⟩
  let C : PartialDiffeomorph IE IE O M ∞ :=
    { toPartialEquiv := a.toPartialEquiv
      open_source := a.open_source
      open_target := a.open_target
      contMDiffOn_toFun := contMDiff_subtype_val.contMDiffOn
      contMDiffOn_invFun := by
        intro y hy
        apply (ContMDiffWithinAt.subtypeVal_comp_iff O a.symm a.target y).mp
        have hr : EqOn (Subtype.val ∘ a.symm) (id : M→M) a.target :=
          fun t ht => a.right_inv ht
        exact contMDiffWithinAt_id.congr (fun _ ht => hr ht) (hr hy) }
  refine ⟨C,?_,?_⟩
  · change x∈a.source
    rw [show a.source=(univ:Set O) from O.openPartialHomeomorphSubtypeCoe_source ⟨x⟩]
    exact mem_univ _
  · exact fun _ _ => rfl

def actual_dh_original_open_symplectic (w : SymplecticForm ES M) (O : Opens M) :
    SymplecticForm ES O :=
  actualNativeLocalDiffPullbackSymplectic (Subtype.val : O→M) (actual_dh_open_inclusion_local_diff O) w

variable [MeasurableSpace M] [BorelSpace M]

/-- This is the original Liouville measure restricted to the true
open subtype: its chart density is verified, not postulated. -/
def actual_dh_original_open_liouville
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w) (O : Opens M) :
    LiouvilleMeasure (actual_dh_original_open_symplectic w O) := by
  classical
  let ι : O→M := Subtype.val
  let η₀ : Measure O := Measure.comap ι η.measure
  refine ⟨η₀,?_⟩
  intro x T hT hTsub
  let c := chartAt ES x.val
  let b := chartAt ES x
  have hbc : b=c.subtypeRestr ⟨x⟩ := rfl
  have hSub : b.target⊆c.target := by
    intro t ht
    rw [hbc] at ht
    exact ht.1
  have hEq (t : ES) (ht : t∈b.target) : ι (b.symm t)=c.symm t := by
    rw [hbc] at ht ⊢
    exact c.subtypeRestr_symm_apply ⟨x⟩ ht
  have hIm : ι '' (b.symm '' T)=c.symm '' T := by
    ext y
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      exact ⟨t,ht,(hEq t (hTsub ht)).symm⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨b.symm t,⟨t,ht,rfl⟩,hEq t (hTsub ht)⟩
  let a : O→ES := b.source.piecewise b (fun _ => 0)
  have ha : Measurable a :=
    b.continuousOn.measurable_piecewise continuousOn_const b.open_source.measurableSet
  have hPre : b.symm '' T=b.source∩a ⁻¹' T := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩
      have hb : b.symm t∈b.source := b.map_target (hTsub ht)
      exact ⟨hb,by change a (b.symm t)∈T
                   rw [show a (b.symm t)=b (b.symm t) from piecewise_eq_of_mem _ _ _ hb,
                     b.right_inv (hTsub ht)]
                   exact ht⟩
    · rintro ⟨hy,hTy⟩
      have he : b y∈T := by
        change a y∈T at hTy
        rwa [show a y=b y from piecewise_eq_of_mem _ _ _ hy] at hTy
      exact ⟨b y,he,b.left_inv hy⟩
  have hMeas : MeasurableSet (b.symm '' T) := hPre.symm ▸ b.open_source.measurableSet.inter (ha hT)
  let hi : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe O.2.measurableSet
  change η₀ (b.symm '' T) = _
  rw [Measure.comap_apply _ hi.injective (fun A hA => hi.measurableSet_image.mpr hA) η.measure hMeas,hIm,
    η.local_density x.val T hT (hTsub.trans hSub)]
  apply setLIntegral_congr_fun hT
  intro t ht
  have hb := hTsub ht
  have hAt : (ι ∘ b.symm)=ᶠ[𝓝 t] c.symm :=
    (Filter.mem_of_superset (b.open_target.mem_nhds hb) fun y hy => hEq y hy)
  have hS := ((contMDiffOn_chart_symm (I:=IE) (n:=∞) (x:=x) t hb).contMDiffAt
    (b.open_target.mem_nhds hb)).mdifferentiableAt (by simp)
  have hι := (contMDiff_subtype_val (I:=IE) (n:=∞) (U:=O)).mdifferentiableAt (by simp) (x:=b.symm t)
  have hD := (mfderiv_comp t hι hS).symm.trans (hAt.mfderiv_eq (I:=IE) (I':=IE))
  have hA : Form.inChart ((actual_dh_original_open_symplectic w O).form) x t =
      Form.inChart w.form x.val t := by
    apply ContinuousAlternatingMap.ext
    intro v
    change w.form (ι (b.symm t)) ((mfderiv IE IE ι (b.symm t) : ES→L[ℝ]ES) ∘
      (mfderiv IE IE b.symm t : ES→L[ℝ]ES) ∘ v) =
        w.form (c.symm t) ((mfderiv IE IE c.symm t : ES→L[ℝ]ES) ∘ v)
    rw [hEq t hb]
    congr 1
    funext i
    exact DFunLike.congr_fun hD (v i)
  unfold liouvilleDensity
  simp only [hA]

theorem actual_dh_original_open_liouville_map
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w) (O : Opens M) :
    Measure.map (Subtype.val : O→M) (actual_dh_original_open_liouville w η O).measure =
      η.measure.restrict O :=
  map_comap_subtype_coe O.2.measurableSet η.measure
end OriginalOpenRestriction

section Density
variable {n : ℕ} {M P K : Type*} [Group K] [Fintype K]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace P] [T2Space P] [ChartedSpace (RealCoordinates (2*n)) P]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ P] [MeasurableSpace P] [BorelSpace P] [MulAction K P]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)

/-- Exact density on the actual original open footprint, not the
whole original moment band unless that equality is independently
proved. The target Liouville measure is the literal restriction;
the cover form is constructed by native symplectic pullback. -/
theorem actual_original_open_finite_cover_DH_density
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w) (O : Opens M) [LindelofSpace O]
    (q : P→O) (hq : IsLocalDiffeomorph IE IE ∞ q) (hCov : IsQuotientCoveringMap q K)
    (ηup : LiouvilleMeasure (actualNativeLocalDiffPullbackSymplectic q hq
      (actual_dh_original_open_symplectic w O)))
    {Y : Type*} [MeasurableSpace Y] (μ : M→Y) (hm : Measurable μ)
    (κ : Measure Y) (A : Set Y) (r : Y→ℝ≥0∞)
    (hL : (Measure.map (μ ∘ (Subtype.val : O→M) ∘ q) ηup.measure).restrict A=
      (κ.restrict A).withDensity r) :
    (Measure.map μ (η.measure.restrict O)).restrict A=
      (κ.restrict A).withDensity (fun t => r t/(Fintype.card K:ℝ≥0∞)) := by
  letI := hCov.toContinuousConstSMul
  letI := hCov.isCancelSMul
  let v := actual_dh_original_open_symplectic w O
  let ν := actual_dh_original_open_liouville w η O
  let m : O→Y := μ ∘ Subtype.val
  let vUp := actualNativeLocalDiffPullbackSymplectic q hq v
  have h := actual_finite_symplectic_quotient_DH_density_div_card vUp v ηup ν q
    hq.contMDiff (actualNativeLocalDiffPullbackSymplectic_form q hq v).symm
    hCov.toIsQuotientMap hCov.apply_eq_iff_mem_orbit m (hm.comp measurable_subtype_coe)
    κ A r hL
  change (Measure.map (μ ∘ (Subtype.val : O→M)) ν.measure).restrict A=_ at h
  rwa [←Measure.map_map hm measurable_subtype_coe,
    show Measure.map (Subtype.val : O→M) ν.measure=η.measure.restrict O from
      actual_dh_original_open_liouville_map w η O] at h
end Density

#print axioms actual_dh_open_inclusion_local_diff
#print axioms actual_dh_original_open_symplectic
#print axioms actual_dh_original_open_liouville
#print axioms actual_dh_original_open_liouville_map
#print axioms actual_original_open_finite_cover_DH_density
end CannasHarness.Smooth.Ch30FiniteCoverVolume
