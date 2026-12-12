import CannasHarness.Chapter11HoferNativeLogPolarPositiveFlux
import CannasHarness.Chapter11HoferNativePositiveActionLineOrbit

/-! A given smooth entire finite-energy plane with a nonzero true
horizontal-area patch yields a genuine positive-action outer end
and a native nonconstant Reeb orbit. The plane is not constructed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Function Filter Manifold Bundle MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

theorem actual_finite_hofer_native_plane_outer_signed_end
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ2 : ∀ (p : M) (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v))
    (hJ : ∀ p (v : E),Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (univ:Set P)<(∞ : ℝ≥0∞))
    (hPatch : ∃ q : P,0<nativeHalfHorizontalDensity α R (fun p v=>J p v) F.u q) :
    let G := nativeWholePlaneOuterLogCylinder α R hR J hJ2 F
    actualOpenDomainHoferEnergy α G.u G.a halfStripBand<(∞ : ℝ≥0∞) ∧
      (∀ s>0,G.u (s,1)=G.u (s,0)) ∧
      (∀ s>0,Function.Periodic (fun t : ℝ=>G.a (s,t)) 1) ∧
      (∃ r>0,0<nativeHalfSliceAction α G.u r) := by
  refine ⟨(actual_hofer_native_outer_log_polar_energy_le_plane α hα R (fun p v=>J p v) F).trans_lt hE,
    ?_,fun s _=>native_hofer_log_polar_seam F.a s,
    actual_native_log_polar_outer_positive_signed_action α hα R hR J hJ2 F hJ hPatch⟩
  intro s _
  change F.u (nativeHoferLogPolar (s,1))=F.u (nativeHoferLogPolar (s,0))
  simpa only [zero_add] using native_hofer_log_polar_seam F.u s 0

theorem actual_finite_hofer_native_given_plane_horizontal_patch_reeb_orbit
    [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    (hJ2 : ∀ (p : M) (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (hJPos : ∀ (p : M) (v : E),Form.eval₁ α p v=0→v≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (univ:Set P)<(∞ : ℝ≥0∞))
    (hPatch : ∃ q : P,0<nativeHalfHorizontalDensity α R (fun p v=>J p v) F.u q) :
    ∃ (L : ℝ) (η : ℝ→M),0<L ∧
      Tendsto (nativeHalfSliceAction α (F.u∘nativeHoferLogPolar)) atTop (𝓝 L) ∧
      IsMIntegralCurve (I:=IE) η R.atPoint ∧ Function.Periodic η L ∧ (∃ t,η t≠η 0) := by
  let G := nativeWholePlaneOuterLogCylinder α R hR J hJ2 F
  obtain ⟨hEG,hS,hP,r,hr,hA⟩ := actual_finite_hofer_native_plane_outer_signed_end α hα R hR J hJ2 F
    (native_horizontal_strict_J_nonnegative α J hJPos) hE hPatch
  obtain ⟨L,η,hLp,_,hAct,hη,hPer,hNon⟩ :=
    actual_finite_hofer_strict_J_one_positive_action_row_exact_orbit α hα R hR J hJC hJPos G
      hS hP hEG r hr hA
  exact ⟨L,η,hLp,hAct,hη,hPer,hNon⟩

#print axioms actual_finite_hofer_native_plane_outer_signed_end
#print axioms actual_finite_hofer_native_given_plane_horizontal_patch_reeb_orbit
end CannasHarness.Smooth.Ch11HoferEnergy
