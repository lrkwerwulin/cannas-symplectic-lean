import CannasHarness.Chapter28CompactFixedBochnerChart
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualCenteredBochnerNativeJet
open CannasHarness.Smooth
open CannasHarness.Chapter28CompactFixedCoordinateWindow
open CannasHarness.Chapter28CompactFixedBochnerChart

variable {D E G M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
variable (ψ : SmoothAction D G E M) (p : M)

 /-- The chosen centered-and-restricted original chart has the
 literal original inverse native first jet at zero; the translation
 of its chart center does not alter the tangent marking. -/
theorem actualWindowChart_symm_native_mfderiv_zero :
    (mfderiv IM IM (originalWindowChart ψ p).symm 0 : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := by
  let c := chartAt E p
  let t : E→E := fun x↦x+c p
  have hS : c p∈c.target := c.map_source (mem_chart_source E p)
  have ht0 : t 0=c p := zero_add _
  have ht : HasMFDerivAt IM IM t 0 (ContinuousLinearMap.id ℝ E) :=
    ((hasFDerivAt_id (0:E)).add_const (c p)).hasMFDerivAt
  have hc : ContMDiffAt IM IM ∞ c.symm (t 0) := by
    rw [ht0]
    exact (contMDiffOn_chart_symm (I:=IM) (n:=∞) (x:=p)).contMDiffAt (c.open_target.mem_nhds hS)
  have hJ : (mfderiv IM IM c.symm (c p) : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_range_extChartAt_symm (I:=IM) (x:=p)
    change (mfderivWithin IM IM c.symm (range (fun x : E↦x)) (c p) : E→L[ℝ]E) =
      ContinuousLinearMap.id ℝ E at h
    have hu : range (fun x:E↦x)=(univ:Set E) := range_eq_univ.mpr surjective_id
    rwa [hu,mfderivWithin_univ] at h
  have hV := mfderiv_comp (0:E) (hc.mdifferentiableAt (by simp)) ht.mdifferentiableAt
  change (mfderiv IM IM (c.symm ∘ t) 0 : E→L[ℝ]E)=
    (mfderiv IM IM c.symm (t 0) : E→L[ℝ]E).comp (mfderiv IM IM t 0 : E→L[ℝ]E) at hV
  have hg : ((originalWindowChart ψ p).symm:E→M)=c.symm ∘ t :=
    funext (originalWindowChart_symm_apply ψ p)
  rw [hg]
  have hJT : (mfderiv IM IM c.symm (t 0) : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := ht0.symm ▸ hJ
  have htD : (mfderiv IM IM t 0 : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := ht.mfderiv
  exact hV.trans ((congrArg₂ (fun X Y : E→L[ℝ]E↦X.comp Y) hJT htD).trans
    (ContinuousLinearMap.comp_id _))

variable (hp : ∀ u : G,ψ.action u p=p)

include hp in
/-- The exact Haar chart normalization in centered coordinates gives
the ordinary native tangent identity on the actual inverse chart.
This translates the historical coordinate statement without changing
the original manifold chart or its tangent model. -/
theorem actualBochnerInverse_native_mfderiv_zero
    (e : OpenPartialHomeomorph M E) (he : p∈e.source) (he0 : e p=0)
    (hf : ContMDiffOn IM IM ∞ e e.source) (hg : ContMDiffOn IM IM ∞ e.symm e.target)
    (hD : HasFDerivAt (fun x : E↦e ((originalWindowChart ψ p).symm x))
      (ContinuousLinearMap.id ℝ E) 0) :
    (mfderiv IM IM e.symm 0 : E→L[ℝ]E)=ContinuousLinearMap.id ℝ E := by
  let κ := originalWindowChart ψ p
  let A : E→L[ℝ]E := ContinuousLinearMap.id ℝ E
  have hκ0 : κ.symm 0=p := originalWindowChart_symm_zero ψ p hp
  have hκM : MDifferentiableAt IM IM κ.symm 0 :=
    ((originalWindowChart_symm_contMDiffOn ψ p).contMDiffAt
      (κ.open_target.mem_nhds (originalWindowChart_zero_target ψ p hp))).mdifferentiableAt (by simp)
  have heM : MDifferentiableAt IM IM e (κ.symm 0) := by
    rw [hκ0]
    exact (hf.contMDiffAt (e.open_source.mem_nhds he)).mdifferentiableAt (by simp)
  have hC := mfderiv_comp (0:E) heM hκM
  change (mfderiv IM IM (e ∘ κ.symm) 0 : E→L[ℝ]E)=
    (mfderiv IM IM e (κ.symm 0) : E→L[ℝ]E).comp (mfderiv IM IM κ.symm 0 : E→L[ℝ]E) at hC
  have hB : (mfderiv IM IM (e ∘ κ.symm) 0 : E→L[ℝ]E)=A := hD.hasMFDerivAt.mfderiv
  have hκJ : (mfderiv IM IM κ.symm 0 : E→L[ℝ]E)=A := actualWindowChart_symm_native_mfderiv_zero ψ p
  have hEqJ : (mfderiv IM IM e p : E→L[ℝ]E)=A := by
    have h1 : (mfderiv IM IM e (κ.symm 0) : E→L[ℝ]E).comp A=A :=
      (congrArg (fun L : E→L[ℝ]E↦(mfderiv IM IM e (κ.symm 0) : E→L[ℝ]E).comp L) hκJ).symm.trans
        (hC.symm.trans hB)
    change (mfderiv IM IM e (κ.symm 0) : E→L[ℝ]E).comp (ContinuousLinearMap.id ℝ E)=A at h1
    rw [ContinuousLinearMap.comp_id] at h1
    exact hκ0 ▸ h1
  have h0 : (0:E)∈e.target := he0 ▸ e.map_source he
  have hS : e.symm 0=p := he0 ▸ e.left_inv he
  have hiM : MDifferentiableAt IM IM e.symm 0 :=
    (hg.contMDiffAt (e.open_target.mem_nhds h0)).mdifferentiableAt (by simp)
  have hFs : MDifferentiableAt IM IM e (e.symm 0) := by
    rw [hS]
    exact (hf.contMDiffAt (e.open_source.mem_nhds he)).mdifferentiableAt (by simp)
  have hC' := mfderiv_comp (0:E) hFs hiM
  have hRel : (e ∘ e.symm : E→E) =ᶠ[𝓝 (0:E)] id := by
    filter_upwards [e.open_target.mem_nhds h0] with x hx
    exact e.right_inv hx
  have hEnd : (mfderiv IM IM (e ∘ e.symm) 0 : E→L[ℝ]E)=A :=
    (hRel.mfderiv_eq (I:=IM) (I':=IM)).trans (mfderiv_id (I:=IM))
  let L : E→L[ℝ]E := mfderiv IM IM e.symm 0
  have hLeft : (mfderiv IM IM e (e.symm 0) : E→L[ℝ]E)=A := hS.symm ▸ hEqJ
  have hComp : (mfderiv IM IM (e ∘ e.symm) 0 : E→L[ℝ]E)=
    (mfderiv IM IM e (e.symm 0) : E→L[ℝ]E).comp L := hC'
  have hZ : A.comp L=A :=
    (congrArg (fun B : E→L[ℝ]E↦B.comp L) hLeft).symm.trans (hComp.symm.trans hEnd)
  change (ContinuousLinearMap.id ℝ E).comp L=A at hZ
  rwa [ContinuousLinearMap.id_comp] at hZ

end CannasHarness.Chapter28ActualCenteredBochnerNativeJet
