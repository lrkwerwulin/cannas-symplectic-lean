import CannasHarness.Chapter30ActualFiniteCyclicFixedChart
import CannasHarness.Chapter30ActualNativeChartHaarRegular
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Compactness.Lindelof

/-! Nullity of the fixed set for a genuinely nonidentity periodic
native map. At each fixed point a TRUE scalar coordinate component
of displacement has nonzero derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30FiniteCyclicNull
open Ch30DirectRegularSource

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [PreconnectedSpace M]
local notation "IE" => 𝓘(ℝ,E)

/-- A real linear functional detects one true nonzero displacement
derivative, with an explicit preimage for every real output,
not a rank assertion from a selected coordinate label. -/
theorem actual_nontrivial_fixed_scalar_chart_displacement_submersion
    (σ : M → M) (hσ : ContMDiff IE IE ∞ σ)
    (n : ℕ) (hn : 0<n) (hper : σ^[n]=id) (hMove : ∃ q,σ q≠q)
    (p : M) (hp : σ p=p) :
    ∃ L : E→L[ℝ]ℝ,
      let f := fun x => L (actualCyclicChartMap (E:=E) σ p x-x)
      ContDiffOn ℝ ∞ f (actualCyclicChartDomain (E:=E) σ p) ∧
        Surjective (fderiv ℝ f (extChartAt IE p p)) := by
  obtain ⟨hVo,hu,hg⟩ := actual_finite_cyclic_chart_window (E:=E) σ hσ p hp
  let V := actualCyclicChartDomain (E:=E) σ p
  let g := actualCyclicChartMap (E:=E) σ p
  let u := extChartAt IE p p
  let D := fderiv ℝ g u-ContinuousLinearMap.id ℝ E
  have hD : D≠0 :=
    sub_ne_zero.mpr (actual_nontrivial_finite_cyclic_fixed_chart_nonidentity_fderiv σ hσ n hn hper hMove p hp)
  have hV : ∃ v : E,D v≠0 := by
    by_contra! hv
    apply hD
    ext v
    exact hv v
  obtain ⟨v,hv⟩ := hV
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hv
  let L : E→L[ℝ]ℝ := l.toContinuousLinearMap
  let f : E→ℝ := L ∘ (g-id)
  have hDiff : ContDiffOn ℝ ∞ f V := L.contDiff.comp_contDiffOn (hg.sub contDiffOn_id)
  have hgD := ((hg.contDiffAt (hVo.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hDer : HasFDerivAt f (L.comp D) u := L.hasFDerivAt.comp u (hgD.sub (hasFDerivAt_id u))
  refine ⟨L,hDiff,?_⟩
  change Surjective (fderiv ℝ f u)
  rw [hDer.fderiv]
  intro a
  refine ⟨a•v,?_⟩
  have h1 : (L.comp D) v=1 := hl
  rw [map_smul,h1,smul_eq_mul,mul_one]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]

theorem actual_nontrivial_finite_cyclic_fixed_haar_null_locally
    (σ : M → M) (hσ : ContMDiff IE IE ∞ σ)
    (n : ℕ) (hn : 0<n) (hper : σ^[n]=id) (hMove : ∃ q,σ q≠q)
    (p : M) (hp : σ p=p)
    (η : Measure M) (κ : Measure E) [Measure.IsAddHaarMeasure κ]
    (hη : NativeChartHaarAC η κ) :
    ∃ W : Set M, IsOpen W ∧ p∈W ∧ η (W ∩ actualNativeFixedPoints σ)=0 := by
  classical
  let φ := extChartAt IE p
  let c := chartAt E p
  let V := actualCyclicChartDomain (E:=E) σ p
  obtain ⟨hVo,hu,_⟩ := actual_finite_cyclic_chart_window σ hσ p hp
  obtain ⟨L,hC,hD⟩ :=
    actual_nontrivial_fixed_scalar_chart_displacement_submersion σ hσ n hn hper hMove p hp
  let f : E→ℝ := fun x => L (actualCyclicChartMap (E:=E) σ p x-x)
  obtain ⟨U,hU,huU,hUV,hNull⟩ := actual_regular_coordinate_haar_null_preimages_locally
    f V hVo (φ p) hu hC hD κ (volume : Measure ℝ)
  let W := φ.source ∩ φ ⁻¹' U
  have hWo : IsOpen W := isOpen_extChartAt_preimage' p hU
  refine ⟨W,hWo,⟨mem_extChartAt_source p,huU⟩,?_⟩
  let Z := U∩f ⁻¹' ({0}:Set ℝ)
  have hZ0 : κ Z=0 := hNull {0} (measurableSet_singleton _) Real.volume_singleton
  let f₀ : E→ℝ := U.piecewise f (fun _ => 0)
  have hfm : Measurable f₀ :=
    (hC.continuousOn.mono hUV).measurable_piecewise continuous_const.continuousOn hU.measurableSet
  have hZm : MeasurableSet Z := by
    have he : Z=U ∩ f₀ ⁻¹' ({0}:Set ℝ) := by
      ext x
      by_cases hx : x∈U
      · simp only [Z,mem_inter_iff,hx,true_and,mem_preimage,f₀,piecewise_eq_of_mem _ _ _ hx]
      · simp only [Z,mem_inter_iff,hx,false_and]
    rw [he]
    exact hU.measurableSet.inter (hfm (measurableSet_singleton _))
  have hEq : φ.target=c.target := by
    simp only [φ,c,extChartAt_target,modelWithCornersSelf_coe_symm,preimage_id_eq,
      ModelWithCorners.range_eq_univ,inter_univ,id_eq]
  have hSub : Z⊆c.target := fun y hy => hEq ▸ (hUV hy.1).1
  have hη0 := hη p Z hZm hSub hZ0
  apply measure_mono_null _ hη0
  rintro q ⟨hqW,hqF⟩
  have hqA : φ.symm (φ q)=q := φ.left_inv hqW.1
  have hq : σ q=q := hqF
  have hf : f (φ q)=0 := by
    change L (φ (σ (φ.symm (φ q)))-φ q)=0
    rw [hqA,hq,sub_self,map_zero]
  exact ⟨φ q,⟨hqW.2,hf⟩,hqA⟩

variable [SecondCountableTopology M]

/-- All actual fixed points of this nontrivial periodic element
have zero mass in the same original chart-Haar-AC source measure. -/
theorem actual_nontrivial_finite_cyclic_fixed_haar_null
    (σ : M → M) (hσ : ContMDiff IE IE ∞ σ)
    (n : ℕ) (hn : 0<n) (hper : σ^[n]=id) (hMove : ∃ q,σ q≠q)
    (η : Measure M) (κ : Measure E) [Measure.IsAddHaarMeasure κ]
    (hη : NativeChartHaarAC η κ) :
    η (actualNativeFixedPoints σ)=0 := by
  classical
  let S := actualNativeFixedPoints σ
  by_cases hS : S.Nonempty
  · letI : Nonempty S := nonempty_subtype.mpr hS
    have hLoc (p : S) :=
      actual_nontrivial_finite_cyclic_fixed_haar_null_locally σ hσ n hn hper hMove p.1 p.2 η κ hη
    choose W hW hMem hNull using hLoc
    have hAll : S⊆⋃ p : S,W p := fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hMem ⟨p,hp⟩⟩
    obtain ⟨g,hg⟩ :=
      (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover W hW hAll
    apply measure_mono_null _ (measure_iUnion_null (fun i => hNull (g i)))
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hg hp)
    exact mem_iUnion.mpr ⟨i,hi,hp⟩
  · rw [show actualNativeFixedPoints σ=∅ from Set.not_nonempty_iff_eq_empty.mp hS,measure_empty]

#print axioms actual_nontrivial_fixed_scalar_chart_displacement_submersion
#print axioms actual_nontrivial_finite_cyclic_fixed_haar_null_locally
#print axioms actual_nontrivial_finite_cyclic_fixed_haar_null
end CannasHarness.Smooth.Ch30FiniteCyclicNull
