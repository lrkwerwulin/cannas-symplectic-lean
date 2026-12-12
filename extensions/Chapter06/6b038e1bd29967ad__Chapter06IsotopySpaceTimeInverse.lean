import CannasHarness.Chapter06OriginalTimeFieldIsotopy
import CannasHarness.Chapter06RiemannianSmoothLocalIFT

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
noncomputable section

open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06ActualTimeFlow
open Ch06RiemannianCoordinates

private theorem actual_time_triangular_invertible {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (D : (E×ℝ)→L[ℝ](E×ℝ)) (A : E ≃L[ℝ] E)
    (hS : ∀ v : E×ℝ, (D v).2=v.2) (hA : ∀ u : E, (D (u,0)).1=A u) :
    D.IsInvertible := by
  have hI : Function.Injective D := by
    intro v w he
    have h2 : v.2=w.2 := by
      rw [←hS v,←hS w,he]
    have hD : D (v-w)=0 := by rw [D.map_sub,he,sub_self]
    have hvw : (v-w : E×ℝ)=(v.1-w.1,0) :=
      Prod.ext rfl (sub_eq_zero.mpr h2)
    have h0 : A (v.1-w.1)=0 := by rw [←hA,←hvw,hD]; rfl
    have h1 : v.1=w.1 := sub_eq_zero.mp (A.injective (h0.trans A.map_zero.symm))
    exact Prod.ext h1 h2
  have hU : Function.Surjective D := by
    intro v
    let w : E×ℝ := (0,v.2)
    obtain ⟨z,hz⟩ := A.surjective (v.1-(D w).1)
    refine ⟨(z,0)+w,?_⟩
    rw [D.map_add]
    apply Prod.ext
    · change (D (z,0)).1+(D w).1=v.1
      rw [hA,hz,sub_add_cancel]
    · change (D (z,0)).2+(D w).2=v.2
      rw [hS,hS]
      exact zero_add _
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hI)
    (LinearMap.range_eq_top.mpr hU),rfl⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,E×ℝ)
local notation "IP" => ModelWithCorners.prod IE IR

omit [IsManifold IE ∞ M] in
def nativeIsotopySpaceTime (ρ : Isotopy E M) (q : M×ℝ) : M×ℝ :=
  (ρ.atTime q.2 q.1,q.2)

omit [IsManifold IE ∞ M] in
def nativeIsotopySpaceTimeInv (ρ : Isotopy E M) (q : M×ℝ) : M×ℝ :=
  ((ρ.atTime q.2).symm q.1,q.2)

omit [IsManifold IE ∞ M] in
theorem nativeIsotopySpaceTime_left (ρ : Isotopy E M) (q : M×ℝ) :
    nativeIsotopySpaceTimeInv ρ (nativeIsotopySpaceTime ρ q)=q :=
  Prod.ext ((ρ.atTime q.2).symm_apply_apply q.1) rfl

omit [IsManifold IE ∞ M] in
theorem nativeIsotopySpaceTime_right (ρ : Isotopy E M) (q : M×ℝ) :
    nativeIsotopySpaceTime ρ (nativeIsotopySpaceTimeInv ρ q)=q :=
  Prod.ext ((ρ.atTime q.2).apply_symm_apply q.1) rfl

omit [IsManifold IE ∞ M] in
theorem nativeIsotopySpaceTime_smooth (ρ : Isotopy E M) :
    ContMDiff IF IF ∞ (nativeIsotopySpaceTime ρ) := by
  rw [modelWithCornersSelf_prod]
  exact ρ.smooth.prodMk contMDiff_snd

variable [CompleteSpace E]

omit [IsManifold IE ∞ M] in
theorem nativeIsotopySpaceTime_derivative_invertible (ρ : Isotopy E M) (p : M×ℝ) :
    (mfderiv IF IF (nativeIsotopySpaceTime ρ) p).IsInvertible := by
  let G := nativeIsotopySpaceTime ρ
  let D : (E×ℝ)→L[ℝ](E×ℝ) := mfderiv IF IF G p
  let A : E ≃L[ℝ] E := (ρ.atTime p.2).mfderivToContinuousLinearEquiv (by simp) p.1
  have hD : HasMFDerivAt IF IF G p D :=
    ((nativeIsotopySpaceTime_smooth ρ).mdifferentiableAt (by simp)).hasMFDerivAt
  have hS (q : M×ℝ) : HasMFDerivAt IF IR (Prod.snd : M×ℝ→ℝ) q
      (ContinuousLinearMap.snd ℝ E ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_snd q
  have hF (q : M×ℝ) : HasMFDerivAt IF IE (Prod.fst : M×ℝ→M) q
      (ContinuousLinearMap.fst ℝ E ℝ) := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_fst q
  have hT : (ContinuousLinearMap.snd ℝ E ℝ).comp D=ContinuousLinearMap.snd ℝ E ℝ :=
    ((hS (G p)).comp p hD).mfderiv.symm.trans (hS p).mfderiv
  let B : E→L[ℝ](E×ℝ) := (ContinuousLinearMap.id ℝ E).prod 0
  have hB : HasMFDerivAt IE IF (fun x : M => (x,p.2)) p.1 B := by
    rw [modelWithCornersSelf_prod]
    exact (hasMFDerivAt_id (I:=IE) (x:=p.1)).prodMk (hasMFDerivAt_const (I:=IE) (I':=IR) p.2 p.1)
  have hC : A.toContinuousLinearMap = (show E→L[ℝ]E from
      mfderiv IE IE (ρ.atTime p.2 : M→M) p.1) := rfl
  have hZ : ((ContinuousLinearMap.fst ℝ E ℝ).comp D).comp B=A.toContinuousLinearMap :=
    (((hF (G p)).comp p hD).comp p.1 hB).mfderiv.symm.trans hC.symm
  exact actual_time_triangular_invertible D A
    (fun v => congrArg (fun L : (E×ℝ)→L[ℝ]ℝ => L v) hT)
    (fun u => congrArg (fun L : E→L[ℝ]E => L u) hZ)

theorem nativeIsotopySpaceTime_isLocalDiffeomorphAt (ρ : Isotopy E M) (p : M×ℝ) :
    IsLocalDiffeomorphAt IF IF ∞ (nativeIsotopySpaceTime ρ) p := by
  let G := nativeIsotopySpaceTime ρ
  have hf : ContMDiff IF IF ∞ G := nativeIsotopySpaceTime_smooth ρ
  apply real_manifold_localDiffeomorph_from_chart G isOpen_univ hf.contMDiffOn (mem_univ p)
  have hD := (hf.mdifferentiableAt (x:=p) (by simp)).hasMFDerivAt
  have hC := hD.2
  rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ] at hC
  change (fderiv ℝ (writtenInExtChartAt IF IF p G) ((extChartAt IF p) p)).IsInvertible
  rw [hC.fderiv]
  exact nativeIsotopySpaceTime_derivative_invertible ρ p

theorem nativeIsotopySpaceTimeInv_smooth (ρ : Isotopy E M) :
    ContMDiff IF IF ∞ (nativeIsotopySpaceTimeInv ρ) := by
  intro y
  let p := nativeIsotopySpaceTimeInv ρ y
  have hp : nativeIsotopySpaceTime ρ p=y := nativeIsotopySpaceTime_right ρ y
  let h := nativeIsotopySpaceTime_isLocalDiffeomorphAt ρ p
  have hL := h.localInverse_contMDiffAt
  rw [hp] at hL
  have hy : y∈h.localInverse.source := hp ▸ h.localInverse_mem_source
  have he : nativeIsotopySpaceTimeInv ρ =ᶠ[𝓝 y] h.localInverse := by
    filter_upwards [h.localInverse_open_source.mem_nhds hy] with q hq
    have hq' := congrArg (nativeIsotopySpaceTimeInv ρ) (h.localInverse_right_inv hq)
    rw [nativeIsotopySpaceTime_left] at hq'
    exact hq'.symm
  exact hL.congr_of_eventuallyEq he

#print axioms nativeIsotopySpaceTime_derivative_invertible
#print axioms nativeIsotopySpaceTime_isLocalDiffeomorphAt
#print axioms nativeIsotopySpaceTimeInv_smooth
end CannasHarness.Smooth.Ch06ActualTimeFlow
