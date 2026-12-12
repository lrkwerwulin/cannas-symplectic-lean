import CannasHarness.Chapter30ActualReducedBetaTopDensity

/-! The same normalized exterior coefficient transforms by the
SIGNED Fréchet determinant of the actual native transition in
Euclidean coordinates. Its absolute value transforms by the
absolute determinant even for a reversed coordinate ordering. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Function Topology Filter Module
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualReducedBeta
open Ch30ActualTopWedge

variable {V W M N : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [TopologicalSpace N] [ChartedSpace W N] [IsManifold 𝓘(ℝ,W) ∞ N]
  {m : ℕ}
local notation "EU" => RealCoordinates (2*m)
local notation "IE" => 𝓘(ℝ,EU)
local notation "IV" => 𝓘(ℝ,V)
local notation "IW" => 𝓘(ℝ,W)

section Pointwise
omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ M] in
theorem actual_beta_param_signed_eventuallyEq (β : SymplecticForm W N)
    (j k : EU→N) (x : EU) (h : j=ᶠ[𝓝 x] k) :
    actualBetaParamSigned β j x=actualBetaParamSigned β k x := by
  unfold actualBetaParamSigned Form.pullback
  rw [h.eq_of_nhds,h.mfderiv_eq (I:=IE) (I':=IW)]

theorem actual_beta_param_signed_preserves_pullback
    (α : SymplecticForm V M) (β : SymplecticForm W N)
    (f : M→N) (hF : ContMDiff IV IW ∞ f) (hω : Form.pullback f β.form=α.form)
    (j : EU→M) (x : EU) (hj : ContMDiffAt IE IV ∞ j x) :
    actualBetaParamSigned α j x=actualBetaParamSigned β (f∘j) x := by
  have hc := mfderiv_comp x (hF.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  have h : Form.pullback (E:=EU) (F:=V) j α.form x=
      Form.pullback (E:=EU) (F:=W) (f∘j) β.form x := by
    rw [←hω]
    apply ContinuousAlternatingMap.ext
    intro v
    change β.form (f (j x)) ((mfderiv IV IW f (j x))∘((mfderiv IE IV j x)∘v))=
      β.form (f (j x)) ((mfderiv IE IW (f∘j) x)∘v)
    rw [hc]
    rfl
  unfold actualBetaParamSigned
  rw [h]

omit [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ,V) ∞ M] in
theorem actual_beta_param_signed_linear_jacobian
    (β : SymplecticForm W N) (j : EU→N) (t : EU→EU) (x : EU)
    (ht : ContDiffAt ℝ ∞ t x) (hj : ContMDiffAt IE IW ∞ j (t x)) :
    actualBetaParamSigned β (j∘t) x =
      LinearMap.det (fderiv ℝ t x).toLinearMap * actualBetaParamSigned β j (t x) := by
  have hT : MDifferentiableAt IE IE t x := ht.contMDiffAt.mdifferentiableAt (by simp)
  have hc := mfderiv_comp x (hj.mdifferentiableAt (by simp)) hT
  rw [mfderiv_eq_fderiv] at hc
  have h : (Form.pullback (j∘t) β.form x).toAlternatingMap =
      (Form.pullback j β.form (t x)).toAlternatingMap.compLinearMap (fderiv ℝ t x).toLinearMap := by
    ext v
    change β.form (j (t x)) ((mfderiv IE IW (j∘t) x)∘v)=
      β.form (j (t x)) ((mfderiv IE IW j (t x))∘((fderiv ℝ t x)∘v))
    rw [hc]
    rfl
  unfold actualBetaParamSigned
  rw [h]
  exact actual_normalized_top_exterior_signed_linear_determinant (actualPairedChartOrder m)
    (Form.pullback j β.form (t x)).toAlternatingMap (fderiv ℝ t x).toLinearMap
    (actualLiouvilleOrderedBasis m)
end Pointwise

def actualBetaTransition (a : EU≃L[ℝ]V) (b : EU≃L[ℝ]W) (p : M) (q : N) (f : M→N) : EU→EU :=
  actualBetaChartCoord b q ∘ f ∘ actualBetaChartParam a p

def actualBetaOverlap (a : EU≃L[ℝ]V) (p : M) (q : N) (f : M→N) : Set EU :=
  actualBetaChartDomain a p ∩ (f∘actualBetaChartParam a p)⁻¹'(chartAt W q).source

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ,W) ∞ N] in
theorem actual_beta_overlap_open
    (a : EU≃L[ℝ]V) (p : M) (q : N) (f : M→N) (hf : ContMDiff IV IW ∞ f) :
    IsOpen (actualBetaOverlap (W:=W) a p q f) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hj := actual_beta_chart_param_smooth a p y hy.1
  have hP : ContinuousAt (f∘actualBetaChartParam a p) y := (hf.contMDiffAt.comp y hj).continuousAt
  apply inter_mem ((actual_beta_chart_domain_open a p).mem_nhds hy.1)
  exact hP.preimage_mem_nhds ((chartAt W q).open_source.mem_nhds hy.2)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [IsManifold 𝓘(ℝ,V) ∞ M] [IsManifold 𝓘(ℝ,W) ∞ N] in
theorem actual_beta_transition_maps_to_chart
    (a : EU≃L[ℝ]V) (b : EU≃L[ℝ]W) (p : M) (q : N) (f : M→N)
    (y : EU) (hy : y∈actualBetaOverlap (W:=W) a p q f) :
    actualBetaTransition a b p q f y∈actualBetaChartDomain b q ∧
    actualBetaChartParam b q (actualBetaTransition a b p q f y)=f (actualBetaChartParam a p y) := by
  let c := chartAt W q
  let z := f (actualBetaChartParam a p y)
  have hz : z∈c.source := hy.2
  constructor
  · change b (b.symm (c z))∈c.target
    rw [b.apply_symm_apply]
    exact c.map_source hz
  · change c.symm (b (b.symm (c z)))=z
    rw [b.apply_symm_apply,c.left_inv hz]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem actual_beta_transition_smoothAt
    (a : EU≃L[ℝ]V) (b : EU≃L[ℝ]W) (p : M) (q : N)
    (f : M→N) (hf : ContMDiff IV IW ∞ f) (y : EU) (hy : y∈actualBetaOverlap (W:=W) a p q f) :
    ContDiffAt ℝ ∞ (actualBetaTransition a b p q f) y := by
  let j := actualBetaChartParam a p
  let c := chartAt W q
  have hJ : ContMDiffAt IE IV ∞ j y := actual_beta_chart_param_smooth a p y hy.1
  have hC : ContMDiffAt IW IW ∞ (c : N→W) (f (j y)) :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy.2)
  have hB : ContMDiffAt IW IE ∞ (b.symm : W→EU) (c (f (j y))) :=
    b.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt
  exact (hB.comp y (hC.comp y (hf.contMDiffAt.comp y hJ))).contDiffAt

theorem actual_beta_signed_and_absolute_chart_jacobian
    (α : SymplecticForm V M) (β : SymplecticForm W N) (a : EU≃L[ℝ]V) (b : EU≃L[ℝ]W)
    (p : M) (q : N) (f : M→N) (hf : ContMDiff IV IW ∞ f) (hω : Form.pullback f β.form=α.form)
    (y : EU) (hy : y∈actualBetaOverlap (W:=W) a p q f) :
    let t := actualBetaTransition a b p q f
    let J := LinearMap.det (fderiv ℝ t y).toLinearMap
    actualBetaChartSigned α a p y=J*actualBetaChartSigned β b q (t y) ∧
    actualBetaChartDensity α a p y= |J| * actualBetaChartDensity β b q (t y) ∧ J≠0 := by
  let t := actualBetaTransition a b p q f
  let j := actualBetaChartParam a p
  let k := actualBetaChartParam b q
  have he : k∘t=ᶠ[𝓝 y] f∘j :=
    Filter.eventuallyEq_of_mem ((actual_beta_overlap_open (W:=W) a p q f hf).mem_nhds hy)
      (fun z hz=>(actual_beta_transition_maps_to_chart a b p q f z hz).2)
  have hS := actual_beta_param_signed_preserves_pullback α β f hf hω j y
    (actual_beta_chart_param_smooth a p y hy.1)
  have hk := actual_beta_chart_param_smooth b q (t y)
    (actual_beta_transition_maps_to_chart a b p q f y hy).1
  have hEq := (hS.trans (actual_beta_param_signed_eventuallyEq β _ _ y he).symm).trans
    (actual_beta_param_signed_linear_jacobian β k t y (actual_beta_transition_smoothAt a b p q f hf y hy) hk)
  let J := LinearMap.det (fderiv ℝ t y).toLinearMap
  have ha : actualBetaChartDensity α a p y= |J| * actualBetaChartDensity β b q (t y) := by
    unfold actualBetaChartDensity
    rw [show actualBetaChartSigned α a p y=J*actualBetaChartSigned β b q (t y) from hEq,abs_mul]
  refine ⟨hEq,ha,?_⟩
  intro h
  have hPos := actual_beta_chart_density_positive α a p y hy.1
  rw [ha,show J=0 from h,abs_zero,zero_mul] at hPos
  exact (lt_irrefl _) hPos

#print axioms actual_beta_param_signed_eventuallyEq
#print axioms actual_beta_param_signed_preserves_pullback
#print axioms actual_beta_param_signed_linear_jacobian
#print axioms actual_beta_overlap_open
#print axioms actual_beta_transition_smoothAt
#print axioms actual_beta_signed_and_absolute_chart_jacobian
end CannasHarness.Smooth.Ch30ActualReducedBeta
