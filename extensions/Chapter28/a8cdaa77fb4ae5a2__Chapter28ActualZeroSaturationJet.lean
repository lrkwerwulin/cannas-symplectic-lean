import CannasHarness.Chapter28CanonicalZeroFrame
import CannasHarness.CodexAIGCChapter23NativeOrbitConstantRank

/-! Actual native derivative of the ORIGINAL saturation map on its
whole zero-orbit source fiber, using the SAME original chart jet.
No derivative matching or nonlinear normal form is a hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualZeroSaturationJet
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Chapter28ActualNativeLeftCoframe
open CannasHarness.Chapter28CanonicalZeroFrame
open CannasHarness.Chapter28NativeProductCoframePotential
open CannasHarness.Chapter28NativeProductZeroSection
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualTopologicalAssociatedTube
open CannasHarness.Chapter28ActualAssociatedSmoothAtlas
open CannasHarness.Chapter28OpenProductInclusion
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

/-- Original orbit derivative at g written through the actual left
coframe, using the exact old native translation bridge. -/
theorem actualOrbit_native_left_coframe (ψ : SmoothAction D G E M) (p : M) (g : G) (u : D) :
    mfderiv ID IE (fun h : G ↦ ψ.action h p) g u =
      mfderiv IE IE (ψ.action g) p
        (originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g u)) := by
  obtain ⟨L,A,hL,hA,hJet⟩ := nativeOrbitDifferential_translation ψ p g
  change L.toContinuousLinearMap = nativeLeftTangent (D := D) g at hL
  change A.toContinuousLinearMap = mfderiv IE IE (ψ.action g) p at hA
  have hLU : L (nativeLeftCoframe (D := D) g u) = u := by
    have h1 := congrArg (fun B : D →L[ℝ] D ↦ B (nativeLeftCoframe (D := D) g u)) hL
    have h2 := congrArg (fun B : D →L[ℝ] D ↦ B u) (nativeLeftTangent_coframe (D := D) g)
    exact h1.trans h2
  have h := hJet (nativeLeftCoframe (D := D) g u)
  rw [hLU] at h
  exact h.trans (congrArg (fun B : E →L[ℝ] E ↦ B
    (originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g u))) hA)

variable {ψ : SmoothAction D G E M} {p : M} {L N : Submodule ℝ E}
  (C : ActualStabilizerTransverseChart ψ p L N)
local notation "IN" => 𝓘(ℝ,N)
local notation "Y" => D×N
local notation "IP" => ModelWithCorners.prod ID IN
local instance ambientCharts : ChartedSpace Y (G×N) := nativeProductChartedSpace

/-- Literal original saturation with the original chart, before
restricting to the true smaller tube source. -/
def rawSaturation (z : G×N) : M := ψ.action z.1 (C.chart.symm z.2.val)

/-- Actual ambient native full derivative at (g,0), including group,
transverse momentum and symplectic slice directions. -/
theorem rawSaturation_zero_native_jet (g : G) (u : D) (n : N) :
    (mfderiv IP IE (rawSaturation C) (g,0) : Y →L[ℝ] E) (u,n) =
      mfderiv IE IE (ψ.action g) p
        (originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g u) + n.val) := by
  let sigma : N → M := fun v ↦ C.chart.symm v.val
  have hSigma : ContMDiffAt IN IE ∞ sigma 0 :=
    (C.slice_smooth 0 C.slice_domain_zero).contMDiffAt
      (C.slice_domain_open.mem_nhds C.slice_domain_zero)
  have hSigma0 : sigma 0 = p := C.inverse_center
  have hSnd : ContMDiffAt IP IN ∞ (Prod.snd : G×N → N) (g,0) := contMDiffAt_snd
  have hFst : ContMDiffAt IP ID ∞ (Prod.fst : G×N → G) (g,0) := contMDiffAt_fst
  have hSecond : ContMDiffAt IP IE ∞ (fun z : G×N ↦ sigma z.2) (g,0) := hSigma.comp (g := sigma) (f := (Prod.snd : G×N → N)) (g,0) hSnd
  have hPair : ContMDiffAt IP ((ID).prod IE) ∞ (fun z : G×N ↦ (z.1,sigma z.2)) (g,0) :=
    hFst.prodMk hSecond
  have hF : ContMDiffAt IP IE ∞ (rawSaturation C) (g,0) := ψ.smooth.contMDiffAt.comp (g,0) hPair
  have hFdiff := hF.mdifferentiableAt (by simp)
  let il : G → G×N := fun h ↦ (h,0)
  let ir : N → G×N := fun v ↦ (g,v)
  have hl : ContMDiff ID IP ∞ il := contMDiff_id.prodMk contMDiff_const
  have hr : ContMDiff IN IP ∞ ir := contMDiff_const.prodMk contMDiff_id
  have hlJet : (mfderiv ID IP il g : D →L[ℝ] Y) = ContinuousLinearMap.inl ℝ D N :=
    nativeZeroGroup_jet (D := D) (S := N) g
  have hrJet : (mfderiv IN IP ir 0 : N →L[ℝ] Y) = ContinuousLinearMap.inr ℝ D N := by
    have hc : MDifferentiableAt IN ID (fun _ : N ↦ g) 0 := mdifferentiableAt_const
    have hi : MDifferentiableAt IN IN (fun v : N ↦ v) 0 := mdifferentiableAt_id
    have h := mfderiv_prodMk hc hi
    have h0 : (mfderiv IN ID (fun _ : N ↦ g) 0 : N →L[ℝ] D) = 0 := mfderiv_const
    have h1 : (mfderiv IN IN (fun v : N ↦ v) 0 : N →L[ℝ] N) = ContinuousLinearMap.id ℝ N := mfderiv_id
    exact h.trans (by rw [h0,h1];rfl)
  have hL := mfderiv_comp g hFdiff (hl.mdifferentiableAt (by simp))
  have hLFun : rawSaturation C ∘ il = (fun h : G ↦ ψ.action h p) := by
    funext h
    exact congrArg (ψ.action h) hSigma0
  rw [hLFun] at hL
  have hLeft : (mfderiv IP IE (rawSaturation C) (g,0) : Y →L[ℝ] E) (u,0) =
      mfderiv ID IE (fun h : G ↦ ψ.action h p) g u := by
    have h := congrArg (fun A : D →L[ℝ] E ↦ A u) hL
    have hj := congrArg (fun A : D →L[ℝ] Y ↦ A u) hlJet
    exact (congrArg (mfderiv IP IE (rawSaturation C) (g,0)) hj).symm.trans h.symm
  have hR := mfderiv_comp (0 : N) hFdiff (hr.mdifferentiableAt (by simp))
  have hAction : ContMDiff IE IE ∞ (ψ.action g) := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hA := mfderiv_comp (0 : N) (hAction.mdifferentiableAt (by simp))
    (hSigma.mdifferentiableAt (by simp))
  have hSigmaJet : (mfderiv IN IE sigma 0 : N →L[ℝ] E) = N.subtypeL := C.slice_native_derivative
  change (mfderiv IN IE (rawSaturation C ∘ ir) 0 : N →L[ℝ] E) =
    (mfderiv IE IE (ψ.action g) (sigma 0)).comp (mfderiv IN IE sigma 0) at hA
  have hRight : (mfderiv IP IE (rawSaturation C) (g,0) : Y →L[ℝ] E) (0,n) =
      mfderiv IE IE (ψ.action g) p n.val := by
    have h := congrArg (fun A : N →L[ℝ] E ↦ A n) (hR.symm.trans hA)
    have hj := congrArg (fun A : N →L[ℝ] Y ↦ A n) hrJet
    have hs := congrArg (fun A : N →L[ℝ] E ↦ A n) hSigmaJet
    have hRvalue : (mfderiv IP IE (rawSaturation C) (g,0)) (0,n) =
      mfderiv IE IE (ψ.action g) (sigma 0) n.val :=
      (congrArg (mfderiv IP IE (rawSaturation C) (g,0)) hj).symm.trans
        (h.trans (congrArg (mfderiv IE IE (ψ.action g) (sigma 0)) hs))
    exact hRvalue.trans (congrArg (fun q : M ↦ mfderiv IE IE (ψ.action g) q n.val) hSigma0)
  have hSplit : (u,n) = (u,0)+(0,n) := by ext <;> simp
  calc
    (mfderiv IP IE (rawSaturation C) (g,0) : Y →L[ℝ] E) (u,n) =
        mfderiv IP IE (rawSaturation C) (g,0) (u,0) + mfderiv IP IE (rawSaturation C) (g,0) (0,n) := by
      rw [hSplit,map_add]
    _ = _ := by
      rw [hLeft,hRight,actualOrbit_native_left_coframe ψ p g u,map_add]

variable (T : ActualTopologicalAssociatedTube ψ p C)
local instance sourceCharts : ChartedSpace Y (G×normalOpen T) :=
  inferInstanceAs (ChartedSpace (ModelProd D N) (G×normalOpen T))

/-- Actual true source restriction has the SAME full native zero jet;
the inverse-chart open restriction contributes the identity derivative. -/
theorem actualSaturationMap_zero_native_jet (g : G) (u : Y) :
    (mfderiv IP IE (actualSaturationMap T) (g,⟨0,T.normal_zero⟩) : Y →L[ℝ] E) u =
      mfderiv IE IE (ψ.action g) p
        (originalOrbitTangent ψ p (nativeLeftCoframe (D := D) g u.1) + u.2.val) := by
  let z : G×normalOpen T := (g,⟨0,T.normal_zero⟩)
  have hSigma : ContMDiffAt IN IE ∞ (fun v : N ↦ C.chart.symm v.val) 0 :=
    (C.slice_smooth 0 C.slice_domain_zero).contMDiffAt (C.slice_domain_open.mem_nhds C.slice_domain_zero)
  have hSnd : ContMDiffAt IP IN ∞ (Prod.snd : G×N → N) (g,0) := contMDiffAt_snd
  have hFst : ContMDiffAt IP ID ∞ (Prod.fst : G×N → G) (g,0) := contMDiffAt_fst
  have hSecond : ContMDiffAt IP IE ∞ (fun q : G×N ↦ C.chart.symm q.2.val) (g,0) := hSigma.comp (g := (fun v : N ↦ C.chart.symm v.val)) (f := (Prod.snd : G×N → N)) (g,0) hSnd
  have hPair : ContMDiffAt IP ((ID).prod IE) ∞
      (fun q : G×N ↦ (q.1,C.chart.symm q.2.val)) (g,0) := hFst.prodMk hSecond
  have hF : ContMDiffAt IP IE ∞ (rawSaturation C) (g,0) := ψ.smooth.contMDiffAt.comp (g,0) hPair
  have hi := openProductInclusion_smooth (D := D) (V := N) (G := G) (normalOpen T)
  have hComp := mfderiv_comp z (hF.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  have hJet := openProductInclusion_jet (D := D) (V := N) (G := G) (normalOpen T) z
  have h := congrArg (fun A : Y →L[ℝ] E ↦ A u) hComp
  have hj := congrArg (fun A : Y →L[ℝ] Y ↦ A u) hJet
  exact h.trans ((congrArg (mfderiv IP IE (rawSaturation C) (g,0)) hj).trans
    (rawSaturation_zero_native_jet C g u.1 u.2))

end CannasHarness.Chapter28ActualZeroSaturationJet
