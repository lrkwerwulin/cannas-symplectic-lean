import CannasHarness.Chapter30ActualSymplecticTangentOrientation

/-! The actual intrinsic normalized exterior tensor is assembled
as a genuine smooth nowhere-zero native differential form. Its
chart expression uses the signed coefficient already proved to be
the same one as in the intrinsic orientation and signed Jacobian. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open Set Function Filter Module Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30ActualTopWedge

def actualLiouvilleDetCAM (n : ℕ) : (RealCoordinates (2*n)) [⋀^Fin (2*n)]→L[ℝ]ℝ := by
  let b := actualLiouvilleOrderedBasis n
  refine { b.det with cont := ?_ }
  change Continuous (fun v => Matrix.det (b.toMatrix v))
  have h : Continuous (b.toMatrix : (Fin (2*n)→RealCoordinates (2*n))→Matrix (Fin (2*n)) (Fin (2*n)) ℝ) :=
    continuous_pi (fun i => continuous_pi (fun j =>
      (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)))
  exact continuous_id.matrix_det.comp h

@[simp] theorem actual_liouville_det_cam_to_alternating (n : ℕ) :
    (actualLiouvilleDetCAM n).toAlternatingMap=(actualLiouvilleOrderedBasis n).det := rfl

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "SlotsTop" => (Fin (2*n))

def actualOriginalSmoothSymplecticVolume (w : SymplecticForm ES M) : Form ES M (2*n) :=
  fun x => actualIntrinsicSymplecticTopExterior w x (actualLiouvilleOrderedBasis n) • actualLiouvilleDetCAM n

theorem actual_original_symplectic_volume_exact_intrinsic
    (w : SymplecticForm ES M) (x : M) :
    (actualOriginalSmoothSymplecticVolume w x).toAlternatingMap =
      actualIntrinsicSymplecticTopExterior w x := by
  change actualIntrinsicSymplecticTopExterior w x (actualLiouvilleOrderedBasis n) •
      (actualLiouvilleOrderedBasis n).det=actualIntrinsicSymplecticTopExterior w x
  exact ((actualIntrinsicSymplecticTopExterior w x).eq_smul_basis_det
    (actualLiouvilleOrderedBasis n)).symm

theorem actual_original_symplectic_volume_ne_zero (w : SymplecticForm ES M) (x : M) :
    actualOriginalSmoothSymplecticVolume w x≠0 := by
  intro hz
  apply actual_intrinsic_symplectic_top_exterior_ne_zero w x
  rw [←actual_original_symplectic_volume_exact_intrinsic,hz]
  rfl

theorem actual_original_symplectic_volume_chart_exact
    (w : SymplecticForm ES M) (p : M) (y : ES) (hy : y∈(chartAt ES p).target) :
    Form.inChart (actualOriginalSmoothSymplecticVolume w) p y =
      actualSignedLiouvilleInChart w p y • actualLiouvilleDetCAM n := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  let c := chartAt ES p
  let x := c.symm y
  have hx : x∈c.source := c.map_target hy
  have hcy : c x=y := c.right_inv hy
  let B : ES→L[ℝ]ES := mfderiv IE IE c.symm y
  have hL : (actualLiouvilleChartTangentEquiv p x hx).symm.toLinearMap=B.toLinearMap := by
    apply LinearMap.ext
    intro v
    rw [LinearEquiv.coe_toLinearMap,actual_liouville_chart_tangent_equiv_symm,hcy]
    rfl
  have hT := actual_symplectic_top_exterior_chart_transport w p x hx
  change (actualIntrinsicSymplecticTopExterior w x).compLinearMap
      (actualLiouvilleChartTangentEquiv p x hx).symm.toLinearMap =
    actualChartNormalizedTopExterior (actualPairedChartOrder n) w p (c x) at hT
  rw [hL,hcy] at hT
  change ((actualOriginalSmoothSymplecticVolume w x).toAlternatingMap).compLinearMap B.toLinearMap =
    actualSignedLiouvilleInChart w p y • (actualLiouvilleOrderedBasis n).det
  rw [actual_original_symplectic_volume_exact_intrinsic,hT]
  exact (actualChartNormalizedTopExterior (actualPairedChartOrder n) w p y).eq_smul_basis_det
    (actualLiouvilleOrderedBasis n)

private theorem real_finset_product_contDiffOn {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Finset I) {U : Set V} {f : I→V→ℝ}
    (h : ∀ i∈s, ContDiffOn ℝ ∞ (f i) U) :
    ContDiffOn ℝ ∞ (fun x => ∏ i∈s,f i x) U := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.prod_empty] using contDiffOn_const
  | cons i s hi IH =>
    simp only [Finset.prod_cons]
    exact (h i (Finset.mem_cons_self _ _)).mul
      (IH fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem actual_signed_liouville_chart_contDiffOn (w : SymplecticForm ES M) (p : M) :
    ContDiffOn ℝ ∞ (actualSignedLiouvilleInChart w p) (chartAt ES p).target := by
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
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  apply real_finset_product_contDiffOn _
  intro i _
  let t : Fin 2→ES := ![v (σ (i,false)),v (σ (i,true))]
  let ev : (ES [⋀^Fin 2]→L[ℝ]ℝ)→L[ℝ]ℝ :=
    ⟨{ toFun := fun a => a t, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      continuous_eval_const t⟩
  exact ev.contDiff.comp_contDiffOn (w.isSymplectic.1 p)

theorem actual_original_symplectic_volume_smooth
    (w : SymplecticForm ES M) :
    (actualOriginalSmoothSymplecticVolume w).IsSmooth := by
  intro p
  have h : ContDiffOn ℝ ∞
      (fun y : ES => actualSignedLiouvilleInChart w p y • actualLiouvilleDetCAM n)
      (chartAt ES p).target :=
    (actual_signed_liouville_chart_contDiffOn w p).smul contDiffOn_const
  exact h.congr (fun y hy => actual_original_symplectic_volume_chart_exact w p y hy)

theorem actual_intrinsic_symplectic_chart_standard_orientation_iff_positive
    (w : SymplecticForm ES M) (p x : M) (hx : x∈(chartAt ES p).source) :
    Orientation.map SlotsTop (actualLiouvilleChartTangentEquiv p x hx)
      (actualIntrinsicSymplecticOrientation w x)=(actualLiouvilleOrderedBasis n).orientation ↔
        0<actualSignedLiouvilleInChart w p ((chartAt ES p) x) := by
  let b := actualLiouvilleOrderedBasis n
  let z := (chartAt ES p) x
  let A := actualChartNormalizedTopExterior (actualPairedChartOrder n) w p z
  have hn : A≠0 := actual_symplectic_chart_top_exterior_ne_zero w p z ((chartAt ES p).map_source hx)
  rw [actual_intrinsic_symplectic_orientation_chart_readout w p x hx,Basis.orientation,ray_eq_iff]
  change SameRay ℝ A b.det ↔ 0<A b
  have hA : A b≠0 := (A.map_basis_ne_zero_iff b).mpr hn
  calc
    SameRay ℝ A b.det ↔ SameRay ℝ (A b • b.det) b.det := by
      rw [←A.eq_smul_basis_det b]
    _ ↔ 0<A b := sameRay_smul_left_iff_of_ne b.det_ne_zero hA

/-- Actual chart transitions between positive charts, characterized
by equality of their genuine transported tangent orientation with
the original fixed Euclidean basis orientation. -/
theorem actual_intrinsic_orientation_aligned_overlap_positive_jacobian
    (w : SymplecticForm ES M) (p q x : M)
    (hp : x∈(chartAt ES p).source) (hq : x∈(chartAt ES q).source)
    (hP : Orientation.map SlotsTop (actualLiouvilleChartTangentEquiv p x hp)
      (actualIntrinsicSymplecticOrientation w x)=(actualLiouvilleOrderedBasis n).orientation)
    (hQ : Orientation.map SlotsTop (actualLiouvilleChartTangentEquiv q x hq)
      (actualIntrinsicSymplecticOrientation w x)=(actualLiouvilleOrderedBasis n).orientation) :
    0<LinearMap.det (fderiv ℝ ((chartAt ES q) ∘ (chartAt ES p).symm) ((chartAt ES p) x)).toLinearMap := by
  let c := chartAt ES p
  have hx : c.symm (c x)=x := c.left_inv hp
  exact actual_native_oriented_chart_overlap_positive_jacobian w p q (c x)
    (c.map_source hp) (hx.symm ▸ hq)
    ((actual_intrinsic_symplectic_chart_standard_orientation_iff_positive w p x hp).mp hP)
    (hx.symm ▸ (actual_intrinsic_symplectic_chart_standard_orientation_iff_positive w q x hq).mp hQ)

#print axioms actual_original_symplectic_volume_exact_intrinsic
#print axioms actual_original_symplectic_volume_ne_zero
#print axioms actual_original_symplectic_volume_chart_exact
#print axioms actual_signed_liouville_chart_contDiffOn
#print axioms actual_original_symplectic_volume_smooth
#print axioms actual_intrinsic_symplectic_chart_standard_orientation_iff_positive
#print axioms actual_intrinsic_orientation_aligned_overlap_positive_jacobian
end CannasHarness.Smooth.Ch30ActualTopWedge
