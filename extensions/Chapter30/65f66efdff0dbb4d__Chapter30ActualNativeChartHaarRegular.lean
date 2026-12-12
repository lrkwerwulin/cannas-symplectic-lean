import CannasHarness.Chapter30ActualHaarLocalSubmersionNull
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! Exact native regular source and local source-null tests without a
hypothesis about the size of the critical source. The chart-density
interface takes the literal integral in the existing atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30DirectRegularSource

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- The genuine full-rank SOURCE locus, not the inverse image of
the set of values all of whose preimages happen to be regular. -/
def actualNativeRegularSource (f : M → F) : Set M :=
  {p | Surjective (show E →L[ℝ] F from mfderiv IE IF f p)}

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_written_native_fderiv_eq_comp
    (f : M → F) (hf : ContMDiff IE IF ∞ f) (p : M)
    (y : E) (hy : y∈(extChartAt IE p).target) :
    fderiv ℝ (f ∘ (extChartAt IE p).symm) y =
      (mfderiv IE IF f ((extChartAt IE p).symm y) : E →L[ℝ] F).comp
      (mfderiv IE IE (extChartAt IE p).symm y : E →L[ℝ] E) := by
  let φ := extChartAt IE p
  have hφ : ContMDiffOn IE IE ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm p
  have hd : MDifferentiableAt IE IE φ.symm y :=
    ((hφ y hy).contMDiffAt (extChartAt_target_mem_nhds' hy)).mdifferentiableAt (by simp)
  rw [←mfderiv_eq_fderiv]
  exact mfderiv_comp y (hf.mdifferentiableAt (by simp)) hd

theorem actual_written_native_fderiv_center
    (f : M → F) (hf : ContMDiff IE IF ∞ f) (p : M) :
    fderiv ℝ (f ∘ (extChartAt IE p).symm) (extChartAt IE p p) = mfderiv IE IF f p := by
  let φ := extChartAt IE p
  have hn : φ.symm (φ p)=p := φ.left_inv (mem_extChartAt_source p)
  have hD : (mfderiv IE IE φ.symm (φ p) : E →L[ℝ] E)=ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_range_extChartAt_symm (I:=IE) (x:=p)
    change (mfderivWithin IE IE φ.symm (range IE) (φ p) : E →L[ℝ]E)=_ at h
    rwa [ModelWithCorners.range_eq_univ IE,mfderivWithin_univ] at h
  have hh := actual_written_native_fderiv_eq_comp f hf p (φ p) (mem_extChartAt_target p)
  change fderiv ℝ (f ∘ φ.symm) (φ p)=
    (mfderiv IE IF f (φ.symm (φ p)) : E →L[ℝ]F).comp (mfderiv IE IE φ.symm (φ p)) at hh
  rw [hn,hD] at hh
  exact hh.trans (ContinuousLinearMap.comp_id (mfderiv IE IF f p : E→L[ℝ]F))

variable [FiniteDimensional ℝ F]

/-- The full-rank source is actually open for this native map. -/
theorem actual_native_regular_source_open
    (f : M → F) (hf : ContMDiff IE IF ∞ f) :
    IsOpen (actualNativeRegularSource (E:=E) f) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let φ := extChartAt IE p
  let g : E → F := f ∘ φ.symm
  have hg : ContDiffOn ℝ ∞ g φ.target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn
  let V := φ.target ∩ {y | Surjective (fderiv ℝ g y)}
  have hV : IsOpen V := actual_fderiv_surjective_locus_open_in_open g φ.target
    (isOpen_extChartAt_target p) hg
  let W := φ.source ∩ φ ⁻¹' V
  have hW : IsOpen W := isOpen_extChartAt_preimage' p hV
  have hpV : φ p∈V := by
    refine ⟨mem_extChartAt_target p,?_⟩
    change Surjective (fderiv ℝ (f ∘ φ.symm) (φ p))
    rw [actual_written_native_fderiv_center f hf p]
    exact hp
  have hpW : p∈W := ⟨mem_extChartAt_source p,hpV⟩
  apply Filter.mem_of_superset (hW.mem_nhds hpW)
  intro q hq
  have hC := actual_written_native_fderiv_eq_comp f hf p (φ q) hq.2.1
  have hxD : Surjective (fderiv ℝ (f ∘ φ.symm) (φ q)) := hq.2.2
  have hEq : φ.symm (φ q)=q := φ.left_inv hq.1
  change fderiv ℝ (f ∘ φ.symm) (φ q) =
    (mfderiv IE IF f (φ.symm (φ q)) : E→L[ℝ] F).comp
      (mfderiv IE IE φ.symm (φ q) : E→L[ℝ]E) at hC
  rw [hC,hEq] at hxD
  change Surjective (show E→L[ℝ]F from mfderiv IE IF f q)
  intro v
  obtain ⟨u,hu⟩ := hxD v
  exact ⟨(mfderiv IE IE φ.symm (φ q) : E→L[ℝ]E) u,hu⟩

variable [MeasurableSpace E] [MeasurableSpace M]

def NativeChartHaarAC (η : Measure M) (κ : Measure E) : Prop :=
  ∀ p : M, ∀ S : Set E, MeasurableSet S → S⊆(chartAt E p).target →
    κ S=0 → η ((chartAt E p).symm '' S)=0

omit [IsManifold 𝓘(ℝ,E) ∞ M] [NormedSpace ℝ E] in
/-- Transit from the literal local density identity, without replacing
the original source measure or importing a full Liouville wrapper. -/
theorem actual_native_chart_haar_ac_of_local_density
    (η : Measure M) (κ : Measure E) (ρ : M → E → ℝ≥0∞)
    (hρ : ∀ p : M, ∀ S : Set E, MeasurableSet S → S⊆(chartAt E p).target →
      η ((chartAt E p).symm '' S) = ∫⁻ y in S, ρ p y ∂κ) :
    NativeChartHaarAC η κ := by
  intro p S hS hSub hNull
  rw [hρ p S hS hSub,Measure.restrict_eq_zero.mpr hNull,lintegral_zero_measure]

variable [FiniteDimensional ℝ E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

/-- Genuine native neighborhood. It uses the original chart source
mass and shows nullity uniformly for all Borel target null sets. -/
theorem actual_native_regular_source_null_preimages_locally
    (f : M → F) (hf : ContMDiff IE IF ∞ f) (p : M)
    (hp : p∈actualNativeRegularSource (E:=E) f)
    (η : Measure M) (κ : Measure E) [Measure.IsAddHaarMeasure κ]
    (hη : NativeChartHaarAC η κ)
    (ν : Measure F) [Measure.IsAddHaarMeasure ν] :
    ∃ W : Set M, IsOpen W ∧ p∈W ∧ ∀ N : Set F, MeasurableSet N → ν N=0 →
      η (W∩f ⁻¹' N)=0 := by
  classical
  let φ := extChartAt IE p
  let c := chartAt E p
  let g : E → F := f ∘ φ.symm
  have hG : ContDiffOn ℝ ∞ g φ.target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn
  have hD : Surjective (fderiv ℝ g (φ p)) := by
    change Surjective (fderiv ℝ (f ∘ φ.symm) (φ p))
    rw [actual_written_native_fderiv_center f hf p]
    exact hp
  obtain ⟨V,hVo,hVp,hVs,hV0⟩ := actual_regular_coordinate_haar_null_preimages_locally g φ.target
    (isOpen_extChartAt_target p) (φ p) (mem_extChartAt_target p) hG hD κ ν
  let W := c.source ∩ φ ⁻¹' V
  have hW : IsOpen W := isOpen_extChartAt_preimage p hVo
  refine ⟨W,hW,⟨mem_chart_source E p,hVp⟩,?_⟩
  intro N hNm hN0
  let S := V ∩ g ⁻¹' N
  let s₀ : E → F := V.piecewise g (fun _ => 0)
  have hM : Measurable s₀ :=
    (hG.continuousOn.mono hVs).measurable_piecewise continuous_const.continuousOn hVo.measurableSet
  have hSm : MeasurableSet S := by
    have ht : S=V ∩ s₀ ⁻¹' N := by
      ext x
      by_cases hx : x∈V
      · simp only [S,mem_inter_iff,hx,true_and,mem_preimage,s₀,piecewise_eq_of_mem _ _ _ hx]
      · simp only [S,mem_inter_iff,hx,false_and]
    rw [ht]
    exact hVo.measurableSet.inter (hM hNm)
  have hEqT : φ.target=c.target := by
    simp only [φ,c,extChartAt_target,modelWithCornersSelf_coe_symm,preimage_id_eq,
      ModelWithCorners.range_eq_univ,inter_univ,id_eq]
  have hSsub : S⊆c.target := fun t ht => hEqT ▸ hVs ht.1
  have hη0 := hη p S hSm hSsub (hV0 N hNm hN0)
  apply measure_mono_null _ hη0
  rintro q ⟨hq,hqN⟩
  have hqS : q∈φ.source := by rw [extChartAt_source]; exact hq.1
  have hEq : φ.symm (φ q)=q := φ.left_inv hqS
  have hNg : g (φ q)∈N := by
    change f (φ.symm (φ q))∈N
    rwa [hEq]
  have hCeq : c.symm (φ q)=q := hEq
  exact ⟨φ q,⟨hq.2,hNg⟩,hCeq⟩

#print axioms actual_written_native_fderiv_eq_comp
#print axioms actual_written_native_fderiv_center
#print axioms actual_native_regular_source_open
#print axioms actual_native_chart_haar_ac_of_local_density
#print axioms actual_native_regular_source_null_preimages_locally
end CannasHarness.Smooth.Ch30DirectRegularSource
