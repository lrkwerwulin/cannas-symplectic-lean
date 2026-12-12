import CannasHarness.Chapter28NativeLeftCurveStabilizer
import CannasHarness.Chapter28ActualIsotropyExtensionAtStabilizer
import Mathlib.Analysis.Calculus.MeanValue

/-! Genuine native infinitesimal faithfulness, derived using an actual
original left-invariant trajectory, its proved stabilizer membership,
and the original full-H representation. No H Lie atlas, exponential,
infinitesimal injection or character rank is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeInfinitesimalFaithfulness
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28CompactActionNativeJetRigidity
open CannasHarness.Chapter28NativeLeftInvariantGroupCurve
open CannasHarness.Chapter28NativeLeftCurveStabilizer
open CannasHarness.Chapter28ActualIsotropyExtensionAtStabilizer
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {psi : SmoothAction D G E M} {p : M}
  (F : ActualOrbitLocalFactorization psi p)
local notation "K" => nativeOrbitKernel (ψ := psi) (p := p)
local notation "rho" => stabilizerRepresentation psi p

/-- Actual derivative along a genuine native left-velocity H-curve,
computed from a CONSTRUCTED ambient original-G extension at its value. -/
theorem actual_isotropy_left_curve_hasFDerivAt (b : K)
    (gammaH : ℝ→↥(psi.stabilizer p)) (t : ℝ) (v : E)
    (hG : HasMFDerivAt IR ID (fun s ↦ (gammaH s).val) t
      ((1 : ℝ→L[ℝ]ℝ).smulRight (mfderiv ID ID (fun g : G ↦ (gammaH t).val*g) 1 b.val))) :
    HasFDerivAt (fun s ↦ rho (gammaH s) v)
      ((1 : ℝ→L[ℝ]ℝ).smulRight (rho (gammaH t) (actualKernelIsotropyDerivative F b v))) t := by
  obtain ⟨f,hf,hEq,hJet⟩ := exists_actual_isotropy_extension_at_stabilizer F (gammaH t) v
  have hd := (hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hG
  have hMap : (mfderiv ID IE f (gammaH t).val).comp
      ((1 : ℝ→L[ℝ]ℝ).smulRight (mfderiv ID ID (fun g : G ↦ (gammaH t).val*g) 1 b.val))=
      (1 : ℝ→L[ℝ]ℝ).smulRight (rho (gammaH t) (actualKernelIsotropyDerivative F b v)) := by
    apply ContinuousLinearMap.ext
    intro r
    change mfderiv ID IE f (gammaH t).val (r•mfderiv ID ID (fun g : G ↦ (gammaH t).val*g) 1 b.val)=_
    rw [map_smul,hJet]
    rfl
  rw [hMap] at hd
  have hMatch : (fun s ↦ rho (gammaH s) v)=ᶠ[𝓝 t] (f ∘ (fun s ↦ (gammaH s).val)) :=
    Filter.Eventually.of_forall (fun s ↦ (hEq (gammaH s)).symm)
  exact (hd.congr_of_eventuallyEq hMatch).hasFDerivAt

/-- TRUE original infinitesimal kernel triviality. Native original G
flow is constructed; actual membership in H, represented-curve ODE,
faithfulness and original initial tangent all participate in the proof. -/
theorem actual_native_isotropy_infinitesimal_kernel_trivial
    [FiniteDimensional ℝ D] [PreconnectedSpace M]
    (hEff : ∀g : G,(∀q : M,psi.action g q=q)→g=1)
    (b : K) (hA : actualKernelIsotropyDerivative F b=0) : b=0 := by
  classical
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨eps,gamma,hEps,hUnit,_hSmooth,hCurve,hInitial⟩ :=
    exists_native_leftInvariant_group_curve (G := G) b.val
  have h0 : (0 : ℝ)∈Ioo (-eps) eps := ⟨neg_lt_zero.mpr hEps,hEps⟩
  have hFix := original_leftInvariant_curve_fixes_kernel_point psi p b.val b.property eps hEps gamma hUnit hCurve
  let gammaH : ℝ→↥(psi.stabilizer p) := fun t ↦
    if ht : t∈Ioo (-eps) eps then ⟨gamma t,hFix t ht⟩ else 1
  have hVal (t : ℝ) (ht : t∈Ioo (-eps) eps) : (gammaH t).val=gamma t := by
    dsimp [gammaH]
    rw [dif_pos ht]
  have hHUnit : gammaH 0=1 := by
    apply Subtype.ext
    rw [hVal 0 h0,hUnit]
    rfl
  have hD (v : E) (t : ℝ) (ht : t∈Ioo (-eps) eps) :
      HasFDerivAt (fun s ↦ rho (gammaH s) v) (0 : ℝ→L[ℝ]E) t := by
    have hG := (hCurve t ht).hasMFDerivAt (isOpen_Ioo.mem_nhds ht)
    have he : (fun s ↦ (gammaH s).val)=ᶠ[𝓝 t] gamma := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hVal s hs
    have hd := hG.congr_of_eventuallyEq he
    rw [← hVal t ht] at hd
    have hRate : rho (gammaH t) (actualKernelIsotropyDerivative F b v)=0 := by
      rw [hA]
      exact map_zero (rho (gammaH t))
    have hr := actual_isotropy_left_curve_hasFDerivAt F b gammaH t v hd
    rw [hRate] at hr
    convert! hr using 1
    apply ContinuousLinearMap.ext
    intro r
    simp
  have hConst (v : E) (t : ℝ) (ht : t∈Ioo (-eps) eps) : rho (gammaH t) v=rho (gammaH 0) v := by
    apply (convex_Ioo (-eps) eps).is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hD v s hs).differentiableAt.differentiableWithinAt) _ ht h0
    intro s hs
    exact (hD v s hs).hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffOn s hs)
  have hHOne (t : ℝ) (ht : t∈Ioo (-eps) eps) : gammaH t=1 := by
    apply actual_effective_stabilizerRepresentation_injective psi hEff p
    rw [map_one]
    apply ContinuousLinearEquiv.ext
    funext v
    have hv := hConst v t ht
    rw [hHUnit,map_one] at hv
    exact hv
  have hGerm : gamma=ᶠ[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : G)) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    exact (hVal t ht).symm.trans (congrArg Subtype.val (hHOne t ht))
  have hJet : (mfderiv IR ID gamma 0 : ℝ→L[ℝ]D)=mfderiv IR ID (fun _ : ℝ ↦ (1 : G)) 0 :=
    Filter.EventuallyEq.mfderiv_eq hGerm
  rw [mfderiv_const] at hJet
  have hb := congrArg (fun L : ℝ→L[ℝ]D ↦ L (1 : ℝ)) hJet
  have hInitialTyped : (mfderiv IR ID gamma 0 : ℝ→L[ℝ]D) (1 : ℝ)=b.val := hInitial
  have hbTyped : (mfderiv IR ID gamma 0 : ℝ→L[ℝ]D) (1 : ℝ)=(0 : D) := hb
  exact Subtype.ext (hInitialTyped.symm.trans hbTyped)

end CannasHarness.Chapter28NativeInfinitesimalFaithfulness
