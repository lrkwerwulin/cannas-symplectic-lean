import CannasHarness.Chapter30ActualFiniteSurjectiveSplitChart
import CannasHarness.Chapter30ActualHaarSurjectiveNull
import CannasHarness.CodexAIGCVolume
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Group.Measure

/-! The real submersion lemma in genuine original Liouville measure:
no freeness, quotient, or stabilizer regularity is a premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

variable {n : ℕ} {M F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [TopologicalSpace M] [MeasurableSpace M]
  [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "E" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- A genuine open native neighborhood with the local
Liouville-null preimage property for all measurable null sets. -/
theorem actual_submersion_liouville_preimage_haar_null_locally
    (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
    (ν : Measure F) [Measure.IsAddHaarMeasure ν]
    (f : M→F) (hf : ContMDiff IE IF ∞ f) (p : M)
    (hp : Surjective (mfderiv IE IF f p)) :
    ∃ W : Set M, IsOpen W ∧ p∈W ∧
      ∀ N : Set F, MeasurableSet N → ν N=0 →
        η.measure (W∩f ⁻¹' N)=0 := by
  let c := chartAt E p
  let φ := extChartAt IE p
  let x := φ p
  let g : E→F := f ∘ φ.symm
  have hpC : p∈φ.source := mem_extChartAt_source p
  have hx : x∈φ.target := φ.map_source hpC
  have hpEq : φ.symm x=p := φ.left_inv hpC
  have hO : IsOpen φ.target := isOpen_extChartAt_target p
  have hinv : ContMDiffOn IE IE ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm p
  have hgc : ContDiffOn ℝ ∞ g φ.target := (hf.comp_contMDiffOn hinv).contDiffOn
  have hG : ContDiffAt ℝ ∞ g x := hgc.contDiffAt (hO.mem_nhds hx)
  have hSD : MDifferentiableAt IE IE φ.symm x :=
    ((hinv x hx).contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
  have hDS : mfderiv IE IE φ.symm x=ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_range_extChartAt_symm (I:=IE) (x:=p)
    change (mfderivWithin IE IE φ.symm (range IE) x:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E at h
    rw [show range IE=univ from ModelWithCorners.range_eq_univ IE,mfderivWithin_univ] at h
    exact h
  have hDf : MDifferentiableAt IE IF f (φ.symm x) := hf.mdifferentiableAt (by simp)
  have hgD : fderiv ℝ g x=mfderiv IE IF f p := by
    rw [←mfderiv_eq_fderiv]
    let A : E→L[ℝ]F := mfderiv IE IF f (φ.symm x)
    let J : E→L[ℝ]E := mfderiv IE IE φ.symm x
    have hJ : J=ContinuousLinearMap.id ℝ E := hDS
    have hChain : (mfderiv IE IF (f∘φ.symm) x:E→L[ℝ]F)=A.comp J :=
      mfderiv_comp x hDf hSD
    rw [hChain,hJ,ContinuousLinearMap.comp_id]
    let F : M→(E→L[ℝ]F) := fun z => mfderiv IE IF f z
    change F (φ.symm x)=F p
    rw [hpEq]
  let D := fderiv ℝ g x
  have hDn : Surjective D := by
    change Surjective (fderiv ℝ g x)
    rwa [hgD]
  obtain ⟨a,hax,ha0,hInv,hShape⟩ := actual_submersion_C1_projection_in_same_model g x hG hDn
  obtain ⟨T,hT,hC1⟩ := hInv.contDiffOn (m:=1) le_rfl (by simp)
  obtain ⟨L,hLT,hLo,hL0⟩ := mem_nhds_iff.mp hT
  let Y : Set E := (a.target∩a.symm ⁻¹' c.target)∩L
  have hY : IsOpen Y := (a.isOpen_inter_preimage_symm c.open_target).inter hLo
  have hAY : 0∈a.target := ha0 ▸ a.map_source hax
  have hA0 : a.symm 0=x := ha0 ▸ a.left_inv hax
  have hcx : x∈c.target := c.map_source (mem_chart_source E p)
  have hY0 : 0∈Y := by
    refine ⟨⟨hAY,?_⟩,hL0⟩
    change a.symm 0∈c.target
    rwa [hA0]
  let P : Set E := a.source∩a ⁻¹' Y
  let W : Set M := c.source∩c ⁻¹' P
  have hP : IsOpen P := a.isOpen_inter_preimage hY
  have hW : IsOpen W := c.isOpen_inter_preimage hP
  have hpc : p∈c.source := mem_chart_source E p
  have hxp : c p=x := rfl
  have hpW : p∈W := by
    refine ⟨hpc,?_⟩
    change c p∈P
    rw [hxp]
    exact ⟨hax,show a x∈Y from ha0.symm ▸ hY0⟩
  refine ⟨W,hW,hpW,fun N hNm hN => ?_⟩
  let N₀ : Set F := (fun t : F => g x+t) ⁻¹' N
  have hN₀m : MeasurableSet N₀ := (measurable_const_add (g x)) hNm
  have hN₀ : ν N₀=0 := by
    rw [←Measure.map_apply (measurable_const_add (g x)) hNm,
      (measurePreserving_add_left ν (g x)).map_eq,hN]
  let S : Set E := Y∩D ⁻¹' N₀
  have hSm : MeasurableSet S := hY.measurableSet.inter (D.continuous.measurable hN₀m)
  have hS0 : (volume:Measure E) S=0 :=
    measure_mono_null inter_subset_right (actual_euclidean_surjection_preimage_haar_null D hDn ν N₀ hN₀m hN₀)
  have hInvC1 : ContDiffOn ℝ 1 a.symm Y := hC1.mono (fun _ hy => hLT hy.2)
  have hSDiff (y : E) (hy : y∈S) : HasFDerivWithinAt a.symm (fderiv ℝ a.symm y) S y :=
    ((hInvC1.contDiffAt (hY.mem_nhds hy.1)).differentiableAt_one).hasFDerivAt.hasFDerivWithinAt
  let Z := a.symm '' S
  have hZm : MeasurableSet Z :=
    measurable_image_of_fderivWithin hSm hSDiff (a.symm.injOn.mono (fun _ hy => hy.1.1.1))
  have hZt : Z⊆c.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact hy.1.1.2
  have hZ0 : (volume:Measure E) Z=0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun y hy => (hSDiff y hy).differentiableWithinAt) hS0
  have hMeasure : η.measure (c.symm '' Z)=0 := by
    rw [η.local_density p Z hZm hZt,Measure.restrict_eq_zero.mpr hZ0,lintegral_zero_measure]
  apply measure_mono_null _ hMeasure
  rintro q ⟨hq,hqN⟩
  let y := c q
  have hYs : a y∈Y := hq.2.2
  have hqEq : g y=f q := congrArg f (c.left_inv hq.1)
  have hNq : g x+D (a y)∈N := by rw [←hShape y,hqEq]; exact hqN
  refine ⟨y,⟨a y,⟨hYs,hNq⟩,a.left_inv hq.2.1⟩,c.left_inv hq.1⟩

#print axioms actual_submersion_liouville_preimage_haar_null_locally
end CannasHarness.Smooth.Ch30BookCircle
