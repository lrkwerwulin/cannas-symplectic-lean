import CannasHarness.Chapter30ActualEquivariantSmoothMomentTube
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Actual derivative identities for the native smooth moment tube:
zero inclusion, original moment projection, and the circle
fundamental generator. These use actual jets and the two open
subtypes, not a chosen linear splitting or a formal product witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {E M F Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The actual open subset inclusion has the identity derivative in
its stock inherited chart. A narrow recovery of the chart proof,
without importing the old large Ch30 coupling-form closure. -/
theorem actual_moment_open_subtype_val_mfderiv (U : Opens M) (p : U) :
    (show E →L[ℝ] E from mfderiv IE IE (Subtype.val : U → M) p)=ContinuousLinearMap.id ℝ E := by
  let c := chartAt E p.val
  let d := chartAt E p
  have hmd : MDifferentiableAt IE IE (Subtype.val : U→M) p :=
    (contMDiff_subtype_val (I:=IE) (U:=U) (n:=∞)).mdifferentiableAt (by simp)
  have hT : c p.val∈c.target := c.map_source (mem_chart_source E p.val)
  have h := U.chartAt_subtype_val_symm_eventuallyEq (H:=E) (x:=p)
  have hEq : writtenInExtChartAt IE IE p (Subtype.val : U → M) =ᶠ[𝓝 (c p.val)] id := by
    filter_upwards [h,c.open_target.mem_nhds hT] with y hy hy'
    change c ((d.symm y).val)=y
    exact (congrArg c hy.symm).trans (c.right_inv hy')
  have hC : (extChartAt IE p) p=c p.val := rfl
  have hR : range (IE : E → E)=univ := by simp
  simp only [mfderiv,hmd,if_pos,hR,fderivWithin_univ,hC]
  change fderiv ℝ (writtenInExtChartAt IE IE p (Subtype.val : U → M)) (c p.val)=_
  rw [hEq.fderiv_eq,fderiv_id]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ Z] in
/-- Actual moment differential of the actual moment-preserving
tube equals literal projection to the time factor on every fibre. -/
theorem actual_smooth_moment_tube_mderiv_second
    (δ : ℝ) (f : Z × nativeMomentInterval δ → M)
    (hf : ContMDiff IZ IE ∞ f)
    (μ : M→ℝ) (hμ : ContMDiff IE IR ∞ μ)
    (hMoment : ∀ (z : Z) (t : nativeMomentInterval δ), μ (f (z,t))=(t:ℝ))
    (q : Z × nativeMomentInterval δ) (v : F×ℝ) :
    (show E →L[ℝ] ℝ from mfderiv IE IR μ (f q))
      ((show (F×ℝ) →L[ℝ] E from mfderiv IZ IE f q) v)=v.2 := by
  let A := nativeMomentInterval δ
  let π : Z×A → ℝ := (Subtype.val : A→ℝ) ∘ Prod.snd
  have hEq : μ ∘ f=π := funext fun z => hMoment z.1 z.2
  let C : (F×ℝ) →L[ℝ] ℝ := mfderiv IZ IR π q
  let D₁ : ℝ →L[ℝ] ℝ := mfderiv IR IR (Subtype.val : A→ℝ) q.2
  let D₂ : (F×ℝ) →L[ℝ] ℝ := mfderiv IZ IR (Prod.snd : Z×A→A) q
  have hCC : C=D₁.comp D₂ := mfderiv_comp q
    ((contMDiff_subtype_val (I:=IR) (U:=A) (n:=∞)).mdifferentiableAt (by simp))
    (mdifferentiableAt_snd (I:=IF) (I':=IR))
  have hD₁ : D₁=ContinuousLinearMap.id ℝ ℝ := actual_moment_open_subtype_val_mfderiv A q.2
  have hD₂ : D₂=ContinuousLinearMap.snd ℝ F ℝ := mfderiv_snd
  have hπ : C=ContinuousLinearMap.snd ℝ F ℝ := by
    rw [hCC,hD₁,hD₂,ContinuousLinearMap.id_comp]
  let B : E →L[ℝ] ℝ := mfderiv IE IR μ (f q)
  let T : (F×ℝ) →L[ℝ] E := mfderiv IZ IE f q
  have hChain := mfderiv_comp_apply q (hμ.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) v
  rw [hEq] at hChain
  change C v=B (T v) at hChain
  rw [hπ] at hChain
  exact hChain.symm

/-- The original actual zero-slice inclusion differentiates to the
tangent component of the tube, with exact zero clock tangent. -/
theorem actual_smooth_moment_tube_mderiv_zero_tangent
    (δ : ℝ) (t₀ : nativeMomentInterval δ) (f : Z × nativeMomentInterval δ → M)
    (hf : ContMDiff IZ IE ∞ f) (i : ClosedSubmanifold F Z E M)
    (hZero : ∀ z, f (z,t₀)=i.inclusion z)
    (z : Z) (u : F) :
    (show (F×ℝ) →L[ℝ] E from mfderiv IZ IE f (z,t₀)) (u,0)=
      (show F →L[ℝ] E from mfderiv IF IE i.inclusion z) u := by
  let j : Z → Z × nativeMomentInterval δ := fun q => (q,t₀)
  have hJ : ContMDiff IF IZ ∞ j := contMDiff_id.prodMk contMDiff_const
  let D : F →L[ℝ] (F×ℝ) := mfderiv IF IZ j z
  let D₁ : F →L[ℝ] F := mfderiv IF IF (id : Z→Z) z
  let D₂ : F →L[ℝ] ℝ := mfderiv IF IR (fun _ : Z => t₀) z
  have hD : D=D₁.prod D₂ := mfderiv_prodMk
    (mdifferentiableAt_id (I:=IF)) (mdifferentiableAt_const (I:=IF) (I':=IR))
  have hD₁ : D₁=ContinuousLinearMap.id ℝ F := mfderiv_id
  have hD₂ : D₂=0 := mfderiv_const
  have hJv : D u=(u,0) := by rw [hD,hD₁,hD₂]; rfl
  have hEq : f ∘ j=i.inclusion := funext hZero
  let A : F →L[ℝ] E := mfderiv IF IE i.inclusion z
  let T : (F×ℝ) →L[ℝ] E := mfderiv IZ IE f (z,t₀)
  have hF := mfderiv_comp_apply z (hf.mdifferentiableAt (by simp))
    (hJ.mdifferentiableAt (by simp)) u
  rw [hEq] at hF
  change A u=T (D u) at hF
  rw [hJv] at hF
  exact hF.symm

variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ Z] in
/-- Equivariance of the true tube differentiates the original
circle fundamental vector, with no assumed moment-coordinate jet. -/
theorem actual_smooth_moment_tube_mderiv_fundamental
    (δ : ℝ) (f : Z × nativeMomentInterval δ → M)
    (hf : ContMDiff IZ IE ∞ f)
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (hEq : ∀ g z t, f (φ.action g z,t)=ψ.action g (f (z,t)))
    (z : Z) (t : nativeMomentInterval δ) (X : ℝ) :
    (show (F×ℝ) →L[ℝ] E from mfderiv IZ IE f (z,t)) (φ.fundamental X z,0)=
      ψ.fundamental X (f (z,t)) := by
  let j : G → Z × nativeMomentInterval δ := fun g => (φ.action g z,t)
  let a : G → Z := fun g => φ.action g z
  let b : G → M := fun g => ψ.action g (f (z,t))
  have ha : ContMDiff IR IF ∞ a := φ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hj : ContMDiff IR IZ ∞ j := ha.prodMk contMDiff_const
  have hJ1 : j 1=(z,t) := congrArg (fun x : Z => (x,t)) (φ.one z)
  have hJX : (show ℝ →L[ℝ] (F×ℝ) from mfderiv IR IZ j 1) X=(φ.fundamental X z,0) := by
    rw [show mfderiv IR IZ j 1=_ from mfderiv_prodMk
      (ha.mdifferentiableAt (by simp)) (mdifferentiableAt_const (I:=IR) (I':=IR)),mfderiv_const]
    rfl
  have hF : f ∘ j=b := funext fun g => hEq g z t
  have hD := mfderiv_comp_apply_of_eq (x:=(1:G)) (v:=X)
    (hf.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp)) hJ1
  rw [hF] at hD
  let J : ℝ →L[ℝ] (F×ℝ) := mfderiv IR IZ j 1
  let T : (F×ℝ) →L[ℝ] E := mfderiv IZ IE f (z,t)
  let B : ℝ →L[ℝ] E := mfderiv IR IE b 1
  change B X=T (J X) at hD
  have hX : J X=(φ.fundamental X z,0) := hJX
  rw [hX] at hD
  exact hD.symm

#print axioms actual_moment_open_subtype_val_mfderiv
#print axioms actual_smooth_moment_tube_mderiv_second
#print axioms actual_smooth_moment_tube_mderiv_zero_tangent
#print axioms actual_smooth_moment_tube_mderiv_fundamental
end CannasHarness.Smooth.Ch30ActualCircleCoupling
