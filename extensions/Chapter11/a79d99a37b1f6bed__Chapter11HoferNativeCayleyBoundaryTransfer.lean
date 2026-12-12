import CannasHarness.Chapter11HoferNativeCayleyConformalDerivatives
import CannasHarness.Chapter11HoferNativeWholePlaneLogPolarMap

/-! Genuine transfer of the characteristic boundary trace, and
separately pointwise CR invariance under the true conformal chart
wherever original CR is given. Interior CR is not replaced by
boundary values or by an analytic compactness assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 480000
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)

theorem actual_native_cayley_boundary_trace {M : Type*} {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ)
    (q : ℂ) (hq : ‖q‖=1) (u ι : P→M) (v : P→P) (a : P→ℝ) (height shift : ℝ)
    (K : Set P) (hK : MapsTo v (nativeHoferRoundClosedDisk r) K)
    (ha : ∀ w∈nativeRoundBoundary r,a w=height)
    (hu : ∀ w∈nativeRoundBoundary r,u w=ι (v w))
    (z : P) (hz : z.1=0) :
    let T := nativeCayleyDiskChart r ρ q
    T z∈nativeRoundBoundary r ∧
      a (T z)-shift=height-shift ∧ u (T z)=ι (v (T z)) ∧ v (T z)∈K := by
  have hCircle := ((native_cayley_cartesian_bijective_boundary hr hρ q hq).1 hz).1
  exact ⟨hCircle,congrArg (fun t : ℝ=>t-shift) (ha _ hCircle),hu _ hCircle,
    hK (show nativeHoferRadiusSq (nativeCayleyDiskChart r ρ q z)≤r^2 from
      (show nativeHoferRadiusSq (nativeCayleyDiskChart r ρ q z)=r^2 from hCircle).le)⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_native_cayley_chart_true_CRAt
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E) (hJ2 : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (u : P→M) (a : P→ℝ) {W : Set P} (hW : IsOpen W)
    (hu : ContMDiffOn IP IE ∞ u W) (ha : ContDiffOn ℝ ∞ a W)
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q : ℂ) (shift : ℝ) (z : P) (hz : z.1≤0)
    (hTZ : nativeCayleyDiskChart r ρ q z∈W)
    (hCR : CylindricalCRAt α R (J (u (nativeCayleyDiskChart r ρ q z))) u a
      (nativeCayleyDiskChart r ρ q z)) :
    CylindricalCRAt α R (J (u (nativeCayleyDiskChart r ρ q z)))
      (u∘nativeCayleyDiskChart r ρ q) (fun w=>a (nativeCayleyDiskChart r ρ q w)-shift) z := by
  let T := nativeCayleyDiskChart r ρ q
  let c := nativeCayleyWorldDeriv r ρ q (Complex.equivRealProdCLM.symm z)
  let L := nativeCayleyProdMultiplier c
  have hPole : nativeCayleyDenom (nativeCayleyScale r ρ) (Complex.equivRealProdCLM.symm z)≠0 :=
    native_cayley_denominator_ne_zero (native_cayley_scale_pos hr hρ).le hz
  have hT : HasFDerivAt T L z := native_cayley_cartesian_chart_hasFDerivAt hr q z hPole
  have hUD := ((hu _ hTZ).contMDiffAt (hW.mem_nhds hTZ)).mdifferentiableAt (by simp)
  have hAD := ((ha _ hTZ).contDiffAt (hW.mem_nhds hTZ)).differentiableAt (by simp)
  let DU : P→L[ℝ]E := mfderiv IP IE (u∘T) z
  let DU₀ : P→L[ℝ]E := mfderiv IP IE u (T z)
  have hDu : DU=DU₀.comp L := (hUD.hasMFDerivAt.comp z hT.hasMFDerivAt).mfderiv
  have hUS : DU domainS=DU₀ (L domainS) :=
    congrArg (fun F : P→L[ℝ]E=>F domainS) hDu
  have hUT : DU domainT=DU₀ (L domainT) :=
    congrArg (fun F : P→L[ℝ]E=>F domainT) hDu
  have hDa : fderiv ℝ (fun w=>a (T w)-shift) z=(fderiv ℝ a (T z)).comp L :=
    ((hAD.hasFDerivAt.comp z hT).sub_const shift).fderiv
  have hRot : L domainT=nativeHoferQuarterTurn (L domainS) :=
    (native_cayley_prod_multiplier_columns c).2
  obtain ⟨hS,hT',hH⟩ := actual_native_CR_rotated_direction_equations α R hR J hJ2 u a (T z) hCR (L domainS)
  rw [←hRot] at hS hT' hH
  change CylindricalCRAt α R (J (u (T z))) (u∘T) (fun w=>a (T w)-shift) z
  constructor
  · change fderiv ℝ (fun w=>a (T w)-shift) z domainS=Form.eval₁ α (u (T z)) (DU domainT)
    rw [hDa,hUT]
    exact hS
  · change fderiv ℝ (fun w=>a (T w)-shift) z domainT= -Form.eval₁ α (u (T z)) (DU domainS)
    rw [hDa,hUS]
    exact hT'
  · change reebProjection α R (u (T z)) (DU domainT)=J (u (T z))
      (reebProjection α R (u (T z)) (DU domainS))
    rw [hUS,hUT]
    exact hH

theorem actual_native_cayley_chart_interior_CR
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (J : M→E→L[ℝ]E) (hJ2 : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (u : P→M) (a : P→ℝ) {W : Set P} (hW : IsOpen W)
    (hu : ContMDiffOn IP IE ∞ u W) (ha : ContDiffOn ℝ ∞ a W)
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q : ℂ) (hq : ‖q‖=1) (shift : ℝ)
    (hCover : nativeHoferRoundClosedDisk r⊆W)
    (hCR : ∀ z∈nativeHoferRoundDisk r,CylindricalCRAt α R (J (u z)) u a z) :
    ∀ z : P,z.1<0→
      CylindricalCRAt α R (J (u (nativeCayleyDiskChart r ρ q z)))
        (u∘nativeCayleyDiskChart r ρ q) (fun w=>a (nativeCayleyDiskChart r ρ q w)-shift) z := by
  intro z hz
  have hZ := (native_cayley_cartesian_bijective_open hr hρ q hq).1 hz
  exact actual_native_cayley_chart_true_CRAt α R hR J hJ2 u a hW hu ha hr hρ q shift z hz.le
    (hCover (native_hofer_round_disk_subset_closed r hZ)) (hCR _ hZ)

#print axioms actual_native_cayley_boundary_trace
#print axioms actual_native_cayley_chart_true_CRAt
#print axioms actual_native_cayley_chart_interior_CR
end CannasHarness.Smooth.Ch11HoferNativeBubble
