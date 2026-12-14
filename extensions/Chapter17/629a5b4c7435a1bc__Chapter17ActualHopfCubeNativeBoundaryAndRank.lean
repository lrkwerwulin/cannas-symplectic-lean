import CannasHarness.Chapter17ActualHopfSphereCubeInteriorJet
import CannasHarness.Chapter17ActualHopfClockTangentInverse

/-! Native derivatives of the actual Hopf cube: full rank inside, a
rank-at-most-one tangential trace on all spatial faces, and identical
time faces under the true period-one quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology BigOperators

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local notation "I₀" => 𝓘(ℝ,HopfClockPlane)
local notation "Iₚ" => hopfRealProductModel

def hopfCubeNorthClockJet (x : X3) : HopfClockPlane →L[ℝ] HopfClockPlane :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (hopfCubeNorthJet x)

theorem hopfCubeNorthClockJet_apply (z : HopfClockPlane) (x : X3) :
    hopfCubeNorthClockJet x z = (z.1,hopfCubeNorthJet x z.2) := rfl

theorem hopfCubeNorthClock_hasFDerivAt {z : HopfClockPlane} (hφ : hopfCubePhi z.2 ≠ 0) :
    HasFDerivAt (Prod.map id hopfCubeNorthCoordinate) (hopfCubeNorthClockJet z.2) z :=
  HasFDerivAt.prodMap z (hasFDerivAt_id (𝕜:=ℝ) z.1) (hopfCubeNorthCoordinate_hasFDerivAt hφ)

theorem hopfCompactifiedCubeMap_native_north_jet {z : HopfClockPlane} (hφ : hopfCubePhi z.2 ≠ 0) :
    (mfderiv I₀ Iₚ hopfCompactifiedCubeMap z : HopfClockPlane →L[ℝ] HopfClockPlane) =
      (hopfClockTangent 1 actualNorthSign (z.1,hopfCubeNorthCoordinate z.2)).comp
        (hopfCubeNorthClockJet z.2) := by
  let G := hopfClockSheet 1 actualNorthSign
  let E : HopfClockPlane → HopfClockPlane := Prod.map id hopfCubeNorthCoordinate
  have hE := hopfCubeNorthClock_hasFDerivAt hφ
  have hG : MDifferentiableAt I₀ Iₚ G (E z) :=
    (hopfClockSheet_contMDiff 1 actualNorthSign).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp z hG hE.differentiableAt.mdifferentiableAt
  rw [← (hopfCompactifiedCubeMap_north_eventually hφ).mfderiv_eq (I:=I₀) (I':=Iₚ),
    mfderiv_eq_fderiv,hE.fderiv] at h
  exact h

theorem hopfCompactifiedCubeMap_native_bijective_interior {z : HopfClockPlane}
    (hz : z.2 ∈ HopfSpatialOpenCube) :
    Bijective (mfderiv I₀ Iₚ hopfCompactifiedCubeMap z) := by
  change Bijective (show HopfClockPlane →L[ℝ] HopfClockPlane from mfderiv I₀ Iₚ hopfCompactifiedCubeMap z)
  rw [hopfCompactifiedCubeMap_native_north_jet (hopfCubePhi_pos hz).ne']
  have h : Bijective (hopfCubeNorthClockJet z.2) :=
    Function.bijective_id.prodMap (hopfCubeNorthJet_bijective hz)
  exact (hopfClockNativeTangentEquiv 1 actualNorthSign
    (z.1,hopfCubeNorthCoordinate z.2)).bijective.comp h

theorem hopfCompactifiedCubeMap_true_north_readout_jet {z : HopfClockPlane}
    (hφ : hopfCubePhi z.2 ≠ 0) :
    HasFDerivAt (hopfClockChartReadout z.1 1 actualNorthSign ∘ hopfCompactifiedCubeMap)
      (hopfCubeNorthClockJet z.2) z := by
  let E : HopfClockPlane → HopfClockPlane := Prod.map id hopfCubeNorthCoordinate
  let e := hopfRealProductChart z.1 1 actualNorthSign
  have he : E z ∈ e.target := hopfClockSheet_mem_matching_target 1 actualNorthSign (E z)
  have hE : HasFDerivAt E (hopfCubeNorthClockJet z.2) z :=
    hopfCubeNorthClock_hasFDerivAt hφ
  apply hE.congr_of_eventuallyEq
  have ht : ∀ᶠ v in 𝓝 z, E v ∈ e.target :=
    hE.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds he)
  filter_upwards [ht,hopfCompactifiedCubeMap_north_eventually hφ] with v hv hq
  change hopfClockChartReadout z.1 1 actualNorthSign (hopfCompactifiedCubeMap v) = E v
  change hopfCompactifiedCubeMap v = hopfClockSheet 1 actualNorthSign (E v) at hq
  rw [hq]
  exact e.right_inv hv

def hopfCubeClockBasis (j : Fin 4) : HopfClockPlane :=
  Fin.cases (1,0) (fun i : Fin 3 => (0,Pi.single i (1:ℝ))) j

def hopfCubeClockMatrix (L : HopfClockPlane →L[ℝ] HopfClockPlane) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => Fin.cases (L (hopfCubeClockBasis j)).1 (L (hopfCubeClockBasis j)).2 i

theorem hopfCubeClockMatrix_north_det {x : X3} (hφ : hopfCubePhi x ≠ 0) :
    Matrix.det (hopfCubeClockMatrix (hopfCubeNorthClockJet x)) =
      Matrix.det (hopfCubeNorthDerivativeMatrix x) := by
  let M := hopfCubeClockMatrix (hopfCubeNorthClockJet x)
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hM0 : M 0 0 = 1 := rfl
  have hM1 (j : Fin 3) : M 0 j.succ = 0 := rfl
  have hsub : M.submatrix Fin.succ Fin.succ = hopfCubeNorthDerivativeMatrix x := by
    ext i j
    change hopfCubeNorthJet x (Pi.single j (1:ℝ)) i =
      fderiv ℝ hopfCubeNorthCoordinate x (Pi.single j (1:ℝ)) i
    rw [(hopfCubeNorthCoordinate_hasFDerivAt hφ).fderiv]
  change (-1:ℝ)^((0:Fin 4):ℕ) * M 0 0 * Matrix.det (M.submatrix Fin.succ (0:Fin 4).succAbove) +
    (∑ j : Fin 3, (-1:ℝ)^(j.succ:ℕ) * M 0 j.succ * Matrix.det (M.submatrix Fin.succ j.succ.succAbove)) =
      Matrix.det (hopfCubeNorthDerivativeMatrix x)
  simp [hM0,hM1,hsub]

theorem hopfCompactifiedCubeMap_true_clock_north_det {z : HopfClockPlane}
    (hz : z.2 ∈ HopfSpatialOpenCube) :
    0 < Matrix.det (hopfCubeClockMatrix (fderiv ℝ
      (hopfClockChartReadout z.1 1 actualNorthSign ∘ hopfCompactifiedCubeMap) z)) := by
  have hφ := (hopfCubePhi_pos hz).ne'
  rw [(hopfCompactifiedCubeMap_true_north_readout_jet hφ).fderiv,hopfCubeClockMatrix_north_det hφ]
  exact hopfCubeNorthDerivativeMatrix_det_pos hz

/-- Every genuine spatial tangent to the selected face is killed.
The proof differentiates the original map along the whole affine
line in that face, not an extrapolation from vertex values. -/
theorem hopfCompactifiedCubeMap_face_spatial_mfderiv_zero
    (t : ℝ) (x v : X3) (i : Fin 3) (hx : (x i)^2 = 1) (hv : v i = 0) :
    mfderiv I₀ Iₚ hopfCompactifiedCubeMap (t,x) (0,v) = 0 := by
  let V : ℝ →L[ℝ] HopfClockPlane :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (0,v)
  let L : ℝ → HopfClockPlane := fun r => V r + (t,x)
  have hL : HasFDerivAt L V 0 := V.hasFDerivAt.add_const (t,x)
  have h0 : L 0 = (t,x) := by simp only [L,map_zero,zero_add]
  have hs : hopfCompactifiedCubeMap ∘ L =
      fun _ : ℝ => ((t:HopfUnitCircle),actualPole 1 actualNorthSign) := by
    funext r
    have hr : ((r • v + x) i)^2 = 1 := by
      simpa only [Pi.add_apply,Pi.smul_apply,hv,smul_zero,zero_add] using hx
    have he : L r = (t,r • v + x) := by
      change (r*0+t,r • v + x) = (t,r • v + x)
      rw [mul_zero,zero_add]
    change hopfCompactifiedCubeMap (L r) = _
    rw [he]
    exact hopfCompactifiedCubeMap_collapses_spatial_face t i (r • v + x) hr
  have hP := hopfCompactifiedCubeMap_contMDiff.contMDiffAt (x := L 0)
  have h := mfderiv_comp (0:ℝ) (hP.mdifferentiableAt (by simp))
    hL.differentiableAt.mdifferentiableAt
  rw [hs,mfderiv_const,mfderiv_eq_fderiv,hL.fderiv] at h
  let D (z : HopfClockPlane) : HopfClockPlane →L[ℝ] HopfClockPlane :=
    mfderiv I₀ Iₚ hopfCompactifiedCubeMap z
  change (0 : ℝ →L[ℝ] HopfClockPlane) = (D (L 0)).comp V at h
  rw [h0] at h
  have hm := congrArg (fun W : ℝ →L[ℝ] HopfClockPlane => W 1) h
  have hV : V 1 = (0,v) := by simp [V]
  change 0 = D (t,x) (V 1) at hm
  rw [hV] at hm
  exact hm.symm

theorem hopfCompactifiedCubeMap_face_tangent_rank_one
    (t b : ℝ) (x v : X3) (i : Fin 3) (hx : (x i)^2=1) (hv : v i=0) :
    mfderiv I₀ Iₚ hopfCompactifiedCubeMap (t,x) (b,v) =
      b • mfderiv I₀ Iₚ hopfCompactifiedCubeMap (t,x) (1,0) := by
  let D : HopfClockPlane →L[ℝ] HopfClockPlane := mfderiv I₀ Iₚ hopfCompactifiedCubeMap (t,x)
  have he : ((b,v) : HopfClockPlane) = b • ((1,0):HopfClockPlane) + (0,v) := by simp
  have h0 : D (0,v) = 0 := hopfCompactifiedCubeMap_face_spatial_mfderiv_zero t x v i hx hv
  change D (b,v) = b • D (1,0)
  rw [he,map_add,map_smul,h0,add_zero]

theorem hopfCompactifiedCubeMap_native_periodOne (z : HopfClockPlane) :
    (mfderiv I₀ Iₚ hopfCompactifiedCubeMap (hopfClockShift z) : HopfClockPlane →L[ℝ] HopfClockPlane) =
      mfderiv I₀ Iₚ hopfCompactifiedCubeMap z := by
  have hS : HasFDerivAt hopfClockShift (ContinuousLinearMap.id ℝ HopfClockPlane) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).add_const ((1 : ℝ),(0 : X3))
  have hG := hopfCompactifiedCubeMap_contMDiff.contMDiffAt (x := hopfClockShift z)
  have h := mfderiv_comp z (hG.mdifferentiableAt (by simp)) hS.differentiableAt.mdifferentiableAt
  rw [show hopfCompactifiedCubeMap ∘ hopfClockShift = hopfCompactifiedCubeMap
    from funext hopfCompactifiedCubeMap_periodOne,mfderiv_eq_fderiv,hS.fderiv] at h
  let D (p : HopfClockPlane) : HopfClockPlane →L[ℝ] HopfClockPlane :=
    mfderiv I₀ Iₚ hopfCompactifiedCubeMap p
  change D z = (D (hopfClockShift z)).comp (ContinuousLinearMap.id ℝ HopfClockPlane) at h
  rwa [ContinuousLinearMap.comp_id,eq_comm] at h

#print axioms hopfCompactifiedCubeMap_native_north_jet
#print axioms hopfCompactifiedCubeMap_native_bijective_interior
#print axioms hopfCompactifiedCubeMap_true_north_readout_jet
#print axioms hopfCubeClockMatrix_north_det
#print axioms hopfCompactifiedCubeMap_true_clock_north_det
#print axioms hopfCompactifiedCubeMap_face_spatial_mfderiv_zero
#print axioms hopfCompactifiedCubeMap_face_tangent_rank_one
#print axioms hopfCompactifiedCubeMap_native_periodOne

end CannasHarness.Ch17ActualHopf
