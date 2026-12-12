import CannasHarness.Chapter30ActualTopExteriorNaturality

/-! Native signed coordinate Jacobian for the actual `ω^n/n!`.
This is distinct from the earlier Liouville measure's absolute
Jacobian. It detects orientation-reversing transitions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Function Filter Module Topology Manifold MeasureTheory
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualTopWedge
open Ch30LiteralLiouville

def actualLiouvilleOrderedBasis (n : ℕ) : Basis (Fin (2*n)) ℝ (RealCoordinates (2*n)) :=
  (EuclideanSpace.basisFun (Fin (2*n)) ℝ).toBasis

theorem actual_liouville_ordered_basis_apply (n : ℕ) (i : Fin (2*n)) :
    actualLiouvilleOrderedBasis n i=EuclideanSpace.single i (1:ℝ) :=
  EuclideanSpace.basisFun_apply (Fin (2*n)) ℝ i

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)

def actualSignedLiouvilleInCoordinates (w : SymplecticForm ES M) (e : ES→M) (y : ES) : ℝ :=
  actualNormalizedTopExterior (V:=ES) (actualPairedChartOrder n) (Form.pullback e w.form y).toAlternatingMap
    (actualLiouvilleOrderedBasis n)

def actualSignedLiouvilleInChart (w : SymplecticForm ES M) (p : M) (y : ES) : ℝ :=
  actualSignedLiouvilleInCoordinates w (chartAt ES p).symm y

theorem actual_signed_liouville_chart_abs (w : SymplecticForm ES M) (p : M) (y : ES)
    (hy : y∈(chartAt ES p).target) :
    |actualSignedLiouvilleInChart w p y|=liouvilleDensity w p y := by
  have hB : (actualLiouvilleOrderedBasis n : Fin (2*n)→ES)=fun i => EuclideanSpace.single i 1 :=
    funext (actual_liouville_ordered_basis_apply n)
  unfold actualSignedLiouvilleInChart actualSignedLiouvilleInCoordinates
  rw [hB]
  exact (actual_original_liouvilleDensity_eq_abs_chart_normalized_top_exterior
    (actualPairedChartOrder n) w p y hy).symm

theorem actual_signed_liouville_chart_ne_zero (w : SymplecticForm ES M) (p : M) (y : ES)
    (hy : y∈(chartAt ES p).target) :
    actualSignedLiouvilleInChart w p y≠0 := by
  intro hz
  have h := actual_signed_liouville_chart_abs w p y hy
  rw [hz,abs_zero] at h
  exact (actual_original_liouvilleDensity_pos w p y hy).ne' h.symm

theorem actual_signed_liouville_chart_continuousOn
    (w : SymplecticForm ES M) (p : M) :
    ContinuousOn (actualSignedLiouvilleInChart w p) (chartAt ES p).target := by
  let X := (chartAt ES p).target
  let v : (Fin n×Bool)→ES := (actualLiouvilleOrderedBasis n) ∘ (actualPairedChartOrder n)
  let A : ES→ES [⋀^Fin 2]→L[ℝ]ℝ := Form.inChart w.form p
  let c : ℝ := (((2:ℝ)^(Fintype.card (Fin n))) * (Nat.factorial (Fintype.card (Fin n)) : ℝ))⁻¹
  have h (y : ES) : actualSignedLiouvilleInChart w p y =
      c * ∑ σ : Equiv.Perm (Fin n×Bool), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin n, A y ![v (σ (i,false)),v (σ (i,true))] := by
    change actualNormalizedPairedTopWedge (actualAlternatingTwoBilin (A y).toAlternatingMap) v=_
    rw [actual_normalized_paired_top_wedge_sum]
    simp only [c,actual_alternating_two_bilin_apply,Units.smul_def,zsmul_eq_mul]
    rfl
  rw [funext h]
  apply continuousOn_const.mul
  refine continuousOn_finsetSum _ (fun σ _ => continuousOn_const.mul
    (continuousOn_finsetProd _ (fun i _ => ?_)))
  exact (continuous_eval_const ![v (σ (i,false)),v (σ (i,true))]).comp_continuousOn
    (w.isSymplectic.1 p).continuousOn

/-- The true signed determinant of an actual smooth local coordinate
map. The signed factors are native normalized alternating tensors,
not the old nonnegative density. -/
theorem actual_signed_liouville_coordinate_jacobian
    (w : SymplecticForm ES M) (p : M) (e : ES→M) (y : ES)
    (he : ContMDiffAt IE IE ∞ e y) (hy : e y∈(chartAt ES p).source) :
    actualSignedLiouvilleInCoordinates w e y =
      LinearMap.det (fderiv ℝ ((chartAt ES p)∘e) y).toLinearMap *
        actualSignedLiouvilleInChart w p ((chartAt ES p) (e y)) := by
  let c := chartAt ES p
  let t : ES→ES := c∘e
  let D : ES→L[ℝ]ES := fderiv ℝ t y
  have hC : ContMDiffOn IE IE ∞ c c.source := contMDiffOn_chart
  have hCi : ContMDiffOn IE IE ∞ c.symm c.target := contMDiffOn_chart_symm
  have ht := (hC.contMDiffAt (c.open_source.mem_nhds hy)).comp y he
  have hi := hCi.contMDiffAt (c.open_target.mem_nhds (c.map_source hy))
  have hEq : (c.symm : ES→M)∘t =ᶠ[𝓝 y] e := by
    filter_upwards [he.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hy)] with z hz
    exact c.left_inv hz
  have hChain := mfderiv_comp y (hi.mdifferentiableAt (by simp)) (ht.mdifferentiableAt (by simp))
  change mfderiv IE IE ((c.symm : ES→M)∘t) y=_ at hChain
  rw [hEq.mfderiv_eq,mfderiv_eq_fderiv] at hChain
  have hPull : (Form.pullback e w.form y).toAlternatingMap =
      (Form.inChart w.form p (t y)).toAlternatingMap.compLinearMap D.toLinearMap := by
    ext v
    change w.form (e y) (mfderiv IE IE e y ∘ v)=
      w.form (c.symm (t y)) ((mfderiv IE IE c.symm (t y)) ∘ (D ∘ v))
    rw [show c.symm (t y)=e y from c.left_inv hy,hChain]
    rfl
  unfold actualSignedLiouvilleInCoordinates
  rw [hPull]
  exact actual_normalized_top_exterior_signed_linear_determinant (V:=ES)
    (actualPairedChartOrder n) (Form.inChart w.form p (t y)).toAlternatingMap
    D.toLinearMap (actualLiouvilleOrderedBasis n)

theorem actual_signed_native_chart_overlap_jacobian
    (w : SymplecticForm ES M) (p q : M) (y : ES)
    (hy : y∈(chartAt ES p).target) (hq : (chartAt ES p).symm y∈(chartAt ES q).source) :
    actualSignedLiouvilleInChart w p y =
      LinearMap.det (fderiv ℝ ((chartAt ES q) ∘ (chartAt ES p).symm) y).toLinearMap *
        actualSignedLiouvilleInChart w q ((chartAt ES q) ((chartAt ES p).symm y)) :=
  actual_signed_liouville_coordinate_jacobian w q _ y
    (contMDiffOn_chart_symm.contMDiffAt ((chartAt ES p).open_target.mem_nhds hy)) hq

theorem actual_native_oriented_chart_overlap_positive_jacobian
    (w : SymplecticForm ES M) (p q : M) (y : ES)
    (hy : y∈(chartAt ES p).target) (hq : (chartAt ES p).symm y∈(chartAt ES q).source)
    (hp : 0<actualSignedLiouvilleInChart w p y)
    (hQ : 0<actualSignedLiouvilleInChart w q ((chartAt ES q) ((chartAt ES p).symm y))) :
    0<LinearMap.det (fderiv ℝ ((chartAt ES q) ∘ (chartAt ES p).symm) y).toLinearMap := by
  have h := actual_signed_native_chart_overlap_jacobian w p q y hy hq
  rw [h,mul_pos_iff_of_pos_right hQ] at hp
  exact hp

#print axioms actual_signed_liouville_chart_ne_zero
#print axioms actual_signed_liouville_chart_continuousOn
#print axioms actual_signed_liouville_coordinate_jacobian
#print axioms actual_native_oriented_chart_overlap_positive_jacobian
end CannasHarness.Smooth.Ch30ActualTopWedge
