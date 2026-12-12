import CannasHarness.Chapter11HoferNativeWholePlaneLogPolarMap
import CannasHarness.Chapter11HoferNativeLogPolarChangeOfVariables
import CannasHarness.Chapter11HoferNativePeriodicStripFlux

/-! Exact orientation-sensitive cutoff pullback and finite energy
of the actual log-polar lift, from the original Cartesian energy. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5300000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Function Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch16LocalExteriorCalculus Ch27ActualPullback Ch11HoferHalfStrip
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

theorem native_plane_alternating_ordered_columns_det
    (B : P [⋀^Fin 2]→L[ℝ]ℝ) (L : P→L[ℝ]P) :
    B ![L domainS,L domainT]=L.det*B ![domainS,domainT] := by
  let e := Module.Basis.finTwoProd ℝ
  have he : (e : Fin 2→P)=![domainS,domainT] := by
    funext i
    fin_cases i <;> simp [e,domainS,domainT]
  have hLe : (L ∘ e : Fin 2→P)=![L domainS,L domainT] := by
    rw [he]
    funext i
    fin_cases i <;> rfl
  let A := B.toAlternatingMap
  have hD := A.eq_smul_basis_det e
  have hv := congrArg (fun W : P [⋀^Fin 2]→ₗ[ℝ]ℝ=>W (L ∘ e)) hD
  change B (L ∘ e)=(B e)*e.det (L.toLinearMap ∘ e) at hv
  rw [Module.Basis.det_comp,Module.Basis.det_self,mul_one,hLe,he,mul_comm] at hv
  exact hv

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_hofer_native_log_polar_cutoff_density
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (J : M→E→E) (F : NativeWholePlaneCRMap α R J)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (z : P) :
    actualHoferDensity α (F.u∘nativeHoferLogPolar) (F.a∘nativeHoferLogPolar) φ z=
      nativeHoferLogJacobian z*actualHoferDensity α F.u F.a φ (nativeHoferLogPolar z) := by
  let W : Form P P 1 := actualCutoffPullback α F.u F.a φ
  have hW : ContDiff ℝ ∞ (fun x : P=>(show P [⋀^Fin 1]→L[ℝ]ℝ from W x)) := by
    have hB : ContDiff ℝ ∞ (fun x : P=>
        (show P [⋀^Fin 1]→L[ℝ]ℝ from Form.pullback (E:=P) F.u α x)) :=
      contDiff_iff_contDiffAt.mpr (fun x=>actual_local_pullback_contDiffAt α hα F.u
        isOpen_univ F.smooth_u.contMDiffOn x (mem_univ x))
    exact (hφ.comp F.smooth_a).smul hB
  have hWS : W.IsSmooth := by
    intro p
    rw [inChart_model]
    exact hW.contDiffOn
  have hPull : actualCutoffPullback α (F.u∘nativeHoferLogPolar) (F.a∘nativeHoferLogPolar) φ =
      Form.pullback nativeHoferLogPolar W := by
    funext x
    have hDU := (actual_native_whole_plane_log_polar_derivatives α R J F x).1
    have hχ := (native_hofer_log_polar_hasFDerivAt x).hasMFDerivAt.mfderiv
    unfold W actualCutoffPullback Form.pullback
    rw [hDU,hχ]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  have hD := exteriorDerivative_pullback_onOpen nativeHoferLogPolar isOpen_univ
    native_hofer_log_polar_smooth.contMDiff.contMDiffOn W hWS z (mem_univ z)
  have hχ := (native_hofer_log_polar_hasFDerivAt z).hasMFDerivAt.mfderiv
  unfold actualHoferDensity
  rw [hPull]
  change (Form.exteriorDerivative (Form.pullback nativeHoferLogPolar W) z) (![domainS,domainT] : Fin 2→P)=
    nativeHoferLogJacobian z*(Form.exteriorDerivative W (nativeHoferLogPolar z)) ![domainS,domainT]
  rw [hD,hχ,←native_hofer_log_polar_det]
  change (Form.exteriorDerivative W (nativeHoferLogPolar z))
       (fun i=>nativeHoferLogPolarDerivative z (![domainS,domainT] i)) =
    (nativeHoferLogPolarDerivative z).det*(Form.exteriorDerivative W (nativeHoferLogPolar z)) ![domainS,domainT]
  have he : (fun i=>nativeHoferLogPolarDerivative z (![domainS,domainT] i))=
      ![nativeHoferLogPolarDerivative z domainS,nativeHoferLogPolarDerivative z domainT] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact native_plane_alternating_ordered_columns_det _ _

theorem actual_hofer_native_outer_log_polar_energy_le_plane
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (J : M→E→E) (F : NativeWholePlaneCRMap α R J) :
    actualOpenDomainHoferEnergy α (F.u∘nativeHoferLogPolar) (F.a∘nativeHoferLogPolar) halfStripBand≤
      actualOpenDomainHoferEnergy α F.u F.a univ := by
  apply iSup_le
  intro c
  have he : (∫⁻ z in halfStripBand,
      ENNReal.ofReal (actualHoferDensity α (F.u∘nativeHoferLogPolar)
        (F.a∘nativeHoferLogPolar) c.toFun z) ∂volume)=
      ∫⁻ z in halfStripBand,ENNReal.ofReal (nativeHoferLogJacobian z)*
        ENNReal.ofReal (actualHoferDensity α F.u F.a c.toFun (nativeHoferLogPolar z)) ∂volume := by
    apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioc)
    intro z _
    exact (congrArg ENNReal.ofReal (actual_hofer_native_log_polar_cutoff_density α hα R J F
      c.toFun c.smooth z)).trans (ENNReal.ofReal_mul (native_hofer_log_Jacobian_pos z).le)
  rw [he]
  exact (native_hofer_log_polar_lintegral_outer_end_le (fun q=>ENNReal.ofReal
    (actualHoferDensity α F.u F.a c.toFun q))).trans
      ((setLIntegral_univ _).ge.trans (le_iSup (fun c : AdmissibleHoferCutoff=>
        ∫⁻ q in (univ:Set P),ENNReal.ofReal (actualHoferDensity α F.u F.a c.toFun q) ∂volume) c))

#print axioms native_plane_alternating_ordered_columns_det
#print axioms actual_hofer_native_log_polar_cutoff_density
#print axioms actual_hofer_native_outer_log_polar_energy_le_plane
end CannasHarness.Smooth.Ch11HoferEnergy
