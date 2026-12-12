import CannasHarness.Chapter28NativeGlobalTangentCurve
import CannasHarness.Chapter28NativeInvariantPotentialHamiltonian

/-! A true native product isotopy from an ACTUALLY constructed smooth
group curve, with exact original infinitesimal action and coframe
calibration. No exponential or generator-flow witness is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeGroupCurveIsotopy
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch06NativeCartan
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28NativeProductLeftInvariance
open CannasHarness.Chapter28NativeGlobalTangentCurve
variable {D S G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IS" => 𝓘(ℝ,S)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "X" => D×S
local notation "IX" => 𝓘(ℝ,X)
local instance productCharts : ChartedSpace X (G×S) := nativeProductChartedSpace
local instance productManifold : IsManifold IX ∞ (G×S) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := ID) (I' := IS) G S

/-- Genuine left-translation product isotopy with actual smooth inverse. -/
def nativeProductCurveIsotopy (gamma : ℝ→G) (hg : ContMDiff IR ID ∞ gamma) (h0 : gamma 0=1) :
    Isotopy X (G×S) where
  atTime t := {
    toFun := nativeProductLeftMap (S := S) (gamma t)
    invFun := nativeProductLeftMap (S := S) (gamma t)⁻¹
    left_inv := by
      intro z
      apply Prod.ext
      · change (gamma t)⁻¹*(gamma t*z.1)=z.1
        rw [←mul_assoc,inv_mul_cancel,one_mul]
      · rfl
    right_inv := by
      intro z
      apply Prod.ext
      · change gamma t*((gamma t)⁻¹*z.1)=z.1
        rw [←mul_assoc,mul_inv_cancel,one_mul]
      · rfl
    contMDiff_toFun := nativeProductLeftMap_smooth (D := D) (S := S) (gamma t)
    contMDiff_invFun := nativeProductLeftMap_smooth (D := D) (S := S) (gamma t)⁻¹ }
  starts z := by
    apply Prod.ext
    · change gamma 0*z.1=z.1
      rw [h0,one_mul]
    · rfl
  smooth := by
    have hG : ContMDiff (((ID).prod IS).prod IR) ID ∞
        (fun z : (G×S)×ℝ ↦ gamma z.2*z.1.1) :=
      (hg.comp contMDiff_snd).mul contMDiff_fst.fst
    have hS : ContMDiff (((ID).prod IS).prod IR) IS ∞ (fun z : (G×S)×ℝ ↦ z.1.2) := contMDiff_fst.snd
    have h := hG.prodMk hS
    convert! h using 1 <;> rw [modelWithCornersSelf_prod]

/-- Literal native time-zero vector of the actually constructed isotopy. -/
theorem nativeProductCurveIsotopy_velocity (gamma : ℝ→G) (hg : ContMDiff IR ID ∞ gamma)
    (h0 : gamma 0=1) (a : D) (hJet : mfderiv IR ID gamma 0 (1 : ℝ)=a) (z : G×S) :
    velocity (nativeProductCurveIsotopy (S := S) gamma hg h0) z=
      (mfderiv ID ID (fun h : G ↦ h*z.1) 1 a,0) := by
  let R : G→G := fun h ↦ h*z.1
  have hR : ContMDiff ID ID ∞ R := contMDiff_id.mul contMDiff_const
  have hGroup := mfderiv_comp (0 : ℝ) (hR.mdifferentiableAt (x := gamma 0) (by simp))
    (hg.mdifferentiableAt (x := 0) (by simp))
  rw [h0] at hGroup
  have hVal := congrArg (fun L : ℝ→L[ℝ]D ↦ L (1 : ℝ)) hGroup
  change mfderiv IR ID (R ∘ gamma) 0 (1 : ℝ)=
    (mfderiv ID ID R 1 : D→L[ℝ]D) (mfderiv IR ID gamma 0 (1 : ℝ)) at hVal
  have hG := hVal.trans (congrArg (mfderiv ID ID R 1 : D→L[ℝ]D) hJet)
  have hPair := mfderiv_prodMk ((hR.comp hg).mdifferentiableAt (x := 0) (by simp))
    (mdifferentiableAt_const : MDifferentiableAt IR IS (fun _ : ℝ ↦ z.2) 0)
  have hPairVal := congrArg (fun L : ℝ→L[ℝ]X ↦ L (1 : ℝ)) hPair
  change velocity (nativeProductCurveIsotopy (S := S) gamma hg h0) z=
    (mfderiv IR ID (R ∘ gamma) 0 (1 : ℝ),(mfderiv IR IS (fun _ : ℝ ↦ z.2) 0 : ℝ→L[ℝ]S) (1 : ℝ)) at hPairVal
  rw [mfderiv_const] at hPairVal
  exact hPairVal.trans (Prod.ext hG rfl)

/-- Actual coframe calibration for the original abelian action. -/
theorem nativeProductCurveIsotopy_coframe [IsMulCommutative G]
    (gamma : ℝ→G) (hg : ContMDiff IR ID ∞ gamma) (h0 : gamma 0=1)
    (a : D) (hJet : mfderiv IR ID gamma 0 (1 : ℝ)=a) (z : G×S) :
    nativeLeftCoframe (D := D) z.1 (velocity (nativeProductCurveIsotopy (S := S) gamma hg h0) z).1=a := by
  rw [nativeProductCurveIsotopy_velocity gamma hg h0 a hJet z]
  have h := congrArg (fun L : D→L[ℝ]D ↦ L a) (nativeLeftCoframe_right_translation (D := D) (1 : G) z.1)
  rw [one_mul,nativeLeftCoframe_one] at h
  exact h

end CannasHarness.Chapter28NativeGroupCurveIsotopy
