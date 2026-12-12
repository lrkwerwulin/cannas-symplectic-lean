import CannasHarness.Chapter30ActualSignedLiouvilleTransition
import Mathlib.LinearAlgebra.Orientation

/-! Genuine Mathlib orientations of the original tangent fibres,
induced by the actually constructed normalized top exterior
tensor. They are locally constant under the actual chart derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function Filter Module Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualTopWedge
open Ch30LiteralLiouville

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "SlotsTop" => (Fin (2*n))

def actualLiouvilleChartTangentEquiv (p x : M) (hx : x∈(chartAt ES p).source) :
    TangentSpace IE x ≃ₗ[ℝ]ES :=
  (LinearEquiv.ofBijective
    (show ES→L[ℝ]ES from mfderiv IE IE (chartAt ES p).symm ((chartAt ES p) x)).toLinearMap
    (actual_original_inverse_chart_derivative_bijective p ((chartAt ES p) x)
      ((chartAt ES p).map_source hx))).symm

@[simp] theorem actual_liouville_chart_tangent_equiv_symm (p x : M) (hx : x∈(chartAt ES p).source) (v : ES) :
    (actualLiouvilleChartTangentEquiv p x hx).symm v =
      mfderiv IE IE (chartAt ES p).symm ((chartAt ES p) x) v := rfl

theorem actual_liouville_chart_tangent_equiv_forward (p x : M) (hx : x∈(chartAt ES p).source)
    (v : TangentSpace IE x) :
    actualLiouvilleChartTangentEquiv p x hx v=mfderiv IE IE (chartAt ES p) x v := by
  let c := chartAt ES p
  let L := actualLiouvilleChartTangentEquiv p x hx
  let B : ES→L[ℝ]ES := mfderiv IE IE c.symm (c x)
  let F : ES→L[ℝ]ES := mfderiv IE IE c x
  have hMd : c.MDifferentiable IE IE := mdifferentiable_chart (I:=IE) p
  have hy : c x∈c.target := c.map_source hx
  have hCh := mfderiv_comp (c x)
    (hMd.mdifferentiableAt (c.map_target hy)) (hMd.mdifferentiableAt_symm hy)
  change mfderiv IE IE (c ∘ c.symm) (c x) = (mfderiv IE IE c (c.symm (c x)) : ES→L[ℝ]ES).comp B at hCh
  rw [c.left_inv hx] at hCh
  have hE : c ∘ c.symm =ᶠ[𝓝 (c x)] (id : ES→ES) := by
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    exact c.right_inv hz
  have h0 : F.comp B=ContinuousLinearMap.id ℝ ES := by
    rw [←hCh,hE.mfderiv_eq (I:=IE) (I':=IE),mfderiv_id]
    rfl
  have h := DFunLike.congr_fun h0 (L v)
  change F (B (L v))=L v at h
  change F (L.symm (L v))=L v at h
  rw [L.symm_apply_apply] at h
  exact h.symm

def actualIntrinsicSymplecticTopExterior (w : SymplecticForm ES M) (x : M) :
    (TangentSpace IE x) [⋀^SlotsTop]→ₗ[ℝ]ℝ :=
  actualNormalizedTopExterior (V:=ES) (actualPairedChartOrder n) (w.form x).toAlternatingMap

theorem actual_symplectic_top_exterior_chart_transport
    (w : SymplecticForm ES M) (p x : M) (hx : x∈(chartAt ES p).source) :
    (actualIntrinsicSymplecticTopExterior w x).compLinearMap
        (actualLiouvilleChartTangentEquiv p x hx).symm.toLinearMap =
      actualChartNormalizedTopExterior (actualPairedChartOrder n) w p ((chartAt ES p) x) := by
  let c := chartAt ES p
  let L : ES→ₗ[ℝ]ES := (actualLiouvilleChartTangentEquiv p x hx).symm.toLinearMap
  have hA : (Form.inChart w.form p (c x)).toAlternatingMap =
      (w.form x).toAlternatingMap.compLinearMap L := by
    ext v
    change w.form (c.symm (c x)) ((mfderiv IE IE c.symm (c x)) ∘ v) = w.form x (L ∘ v)
    rw [c.left_inv hx]
    rfl
  change (actualNormalizedTopExterior (V:=ES) (actualPairedChartOrder n) (w.form x).toAlternatingMap).compLinearMap L =
    actualNormalizedTopExterior (V:=ES) (actualPairedChartOrder n) (Form.inChart w.form p (c x)).toAlternatingMap
  rw [hA,actual_normalized_top_exterior_pullback]

theorem actual_symplectic_chart_top_exterior_ne_zero
    (w : SymplecticForm ES M) (p : M) (y : ES) (hy : y∈(chartAt ES p).target) :
    actualChartNormalizedTopExterior (actualPairedChartOrder n) w p y≠0 := by
  intro h
  apply actual_signed_liouville_chart_ne_zero w p y hy
  change actualChartNormalizedTopExterior (actualPairedChartOrder n) w p y (actualLiouvilleOrderedBasis n)=0
  rw [h,AlternatingMap.zero_apply]

theorem actual_intrinsic_symplectic_top_exterior_ne_zero (w : SymplecticForm ES M) (x : M) :
    actualIntrinsicSymplecticTopExterior w x≠0 := by
  intro h
  let c := chartAt ES x
  have hx : x∈c.source := mem_chart_source ES x
  have hT := actual_symplectic_top_exterior_chart_transport w x x hx
  rw [h,AlternatingMap.zero_compLinearMap] at hT
  exact actual_symplectic_chart_top_exterior_ne_zero w x (c x) (c.map_source hx) hT.symm

def actualIntrinsicSymplecticOrientation (w : SymplecticForm ES M) (x : M) :
    Orientation ℝ (TangentSpace IE x) SlotsTop :=
  rayOfNeZero ℝ (actualIntrinsicSymplecticTopExterior w x)
    (actual_intrinsic_symplectic_top_exterior_ne_zero w x)

theorem actual_intrinsic_symplectic_orientation_chart_readout
    (w : SymplecticForm ES M) (p x : M) (hx : x∈(chartAt ES p).source) :
    Orientation.map SlotsTop (actualLiouvilleChartTangentEquiv p x hx)
        (actualIntrinsicSymplecticOrientation w x) =
      rayOfNeZero ℝ
        (actualChartNormalizedTopExterior (actualPairedChartOrder n) w p ((chartAt ES p) x))
        (actual_symplectic_chart_top_exterior_ne_zero w p _ ((chartAt ES p).map_source hx)) := by
  rw [actualIntrinsicSymplecticOrientation,Orientation.map_apply]
  congr 1
  exact actual_symplectic_top_exterior_chart_transport w p x hx

private theorem actual_chart_top_wedge_same_sign_same_ray
    (A C : ES [⋀^SlotsTop]→ₗ[ℝ]ℝ) (hA : A≠0) (hC : C≠0)
    (hPos : 0<A (actualLiouvilleOrderedBasis n) * C (actualLiouvilleOrderedBasis n)) :
    rayOfNeZero ℝ A hA=rayOfNeZero ℝ C hC := by
  let b := actualLiouvilleOrderedBasis n
  have hP : 0 < A b / C b := div_pos_iff.mpr (mul_pos_iff.mp hPos)
  have hCn : C b≠0 := right_ne_zero_of_mul hPos.ne'
  have hEq : A = (A b / C b) • C := by
    calc
      A = A b • b.det := A.eq_smul_basis_det b
      _ = (A b / C b) • (C b • b.det) := by rw [smul_smul,div_mul_cancel₀ _ hCn]
      _ = (A b / C b) • C :=
        congrArg (fun k : ES [⋀^SlotsTop]→ₗ[ℝ]ℝ => (A b / C b) • k) (C.eq_smul_basis_det b).symm
  apply (ray_eq_iff hA hC).mpr
  rw [hEq]
  exact SameRay.sameRay_pos_smul_left C hP

/-- Native tangent orientations with genuine chart coherence; no
orientation is supplied for either the manifold or a chart. -/
theorem actual_intrinsic_symplectic_orientation_chart_locally_constant
    (w : SymplecticForm ES M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p∈U ∧ ∃ hU : U⊆(chartAt ES p).source,
      ∃ o : Orientation ℝ ES SlotsTop, ∀ x (hx : x∈U),
        Orientation.map SlotsTop (actualLiouvilleChartTangentEquiv p x (hU hx))
          (actualIntrinsicSymplecticOrientation w x)=o := by
  let c := chartAt ES p
  let C := actualSignedLiouvilleInChart w p
  have hp : p∈c.source := mem_chart_source ES p
  have hy : c p∈c.target := c.map_source hp
  have hρ : ContinuousAt (fun x : M => C (c x)) p :=
    ((actual_signed_liouville_chart_continuousOn w p).continuousAt (c.open_target.mem_nhds hy)).comp
      ((c.continuousOn p hp).continuousAt (c.open_source.mem_nhds hp))
  have hC : C (c p)≠0 := actual_signed_liouville_chart_ne_zero w p _ hy
  have hP : {x : M | 0 < C (c x) * C (c p)}∈𝓝 p :=
    (hρ.mul continuousAt_const).preimage_mem_nhds (Ioi_mem_nhds (mul_self_pos.mpr hC))
  obtain ⟨U,hSub,hOpen,hIn⟩ := mem_nhds_iff.mp (inter_mem (c.open_source.mem_nhds hp) hP)
  let hU : U⊆c.source := fun x hx => (hSub hx).1
  refine ⟨U,hOpen,hIn,hU,
    rayOfNeZero ℝ (actualChartNormalizedTopExterior (actualPairedChartOrder n) w p (c p))
      (actual_symplectic_chart_top_exterior_ne_zero w p (c p) hy),?_⟩
  intro x hx
  rw [actual_intrinsic_symplectic_orientation_chart_readout w p x (hU hx)]
  exact actual_chart_top_wedge_same_sign_same_ray _ _ _ _ (hSub hx).2

#print axioms actual_liouville_chart_tangent_equiv_forward
#print axioms actual_symplectic_top_exterior_chart_transport
#print axioms actual_intrinsic_symplectic_top_exterior_ne_zero
#print axioms actual_intrinsic_symplectic_orientation_chart_readout
#print axioms actual_intrinsic_symplectic_orientation_chart_locally_constant
end CannasHarness.Smooth.Ch30ActualTopWedge
