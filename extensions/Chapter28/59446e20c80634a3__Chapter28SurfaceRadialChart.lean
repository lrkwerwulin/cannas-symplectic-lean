import CannasHarness.Chapter28SurfaceRadialStraightening
import CannasHarness.CodexAIGCChapter23SliceSmoothInverse

/-! Native local chart for arbitrary positive plane density, obtained by
an actual radial integral and the genuine native inverse function theorem.
Circle equivariance is a derived property when the INPUT density is invariant.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28SurfaceRadialChart
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23ProperSlice
open CannasHarness.Chapter28SurfaceRadialAverage
open CannasHarness.Chapter28SurfaceRadialStraightening
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalGlobalSymplectic

theorem exists_smooth_radialChart_of_lower_bound (f : ℂ → ℝ) (r m : ℝ)
    (hr : 0 < r) (hf : ContDiffOn ℝ ∞ f (ball 0 r)) (hm : 0 < m)
    (hbound : ∀ z ∈ ball 0 r, m ≤ f z) :
    ∃ (δ : ℝ) (_ : 0 < δ) (e : OpenPartialHomeomorph ℂ ℂ),
      e.source = ball 0 δ ∧ e.source ⊆ ball 0 r ∧
      e 0 = 0 ∧ EqOn e (straighten f) e.source ∧
      ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e.symm e.target := by
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hf0 : 0 < f 0 := hm.trans_le (hbound 0 h0)
  have hs : Real.sqrt (f 0) ≠ 0 := (Real.sqrt_pos.mpr hf0).ne'
  let A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.smulOfNeZero ℝ ℂ (Real.sqrt (f 0)) hs).toContinuousLinearEquiv
  have hC := ((straighten_contDiffOn f r m hf hm hbound) 0 h0).contDiffAt
    (isOpen_ball.mem_nhds h0)
  have hDf : fderiv ℝ (straighten f) 0 = A.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    rw [straighten_fderiv f r m hf hm hbound h0]
    simp only [mul_zero,zero_add,radialFactor_zero]
    rfl
  have hDer : HasFDerivAt (straighten f) A.toContinuousLinearMap 0 := by
    rw [← hDf]
    exact (hC.differentiableAt (by simp)).hasFDerivAt
  let a₀ := hC.toOpenPartialHomeomorph (straighten f) hDer (by simp)
  let a := a₀.restrOpen (ball 0 r) isOpen_ball
  have ha : (0 : ℂ) ∈ a.source := ⟨hC.mem_toOpenPartialHomeomorph_source hDer (by simp),h0⟩
  have hAF : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ a a.source :=
    ((straighten_contDiffOn f r m hf hm hbound).mono (fun _ hx ↦ hx.2)).contMDiffOn
  have hAD : A.toContinuousLinearMap = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) a 0 := by
    rw [mfderiv_eq_fderiv]
    exact hDf.symm
  obtain ⟨b,hb,hba,hEq,hF,hI⟩ := exists_smooth_inverse_shrink a 0 ha hAF A hAD
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp b.open_source 0 hb
  let e := b.restrOpen (ball 0 δ) isOpen_ball
  have heSource : e.source = ball 0 δ := by
    change b.source ∩ ball 0 δ = ball 0 δ
    exact inter_eq_right.mpr hball
  have hsub : e.source ⊆ ball 0 r := fun _ hx ↦ (hba hx.1).2
  have heq : EqOn e (straighten f) e.source := fun _ hx ↦ hEq hx.1
  have he0 : (0 : ℂ) ∈ e.source := heSource ▸ mem_ball_self hδ
  refine ⟨δ,hδ,e,heSource,hsub,(heq he0).trans (straighten_zero f),heq,
    hF.mono (fun _ hx ↦ hx.1),hI.mono (fun _ hy ↦ hy.1)⟩

/-- Only ordinary C∞ density and strict positivity at the original fixed
point are inputs. The lower bound, actual integral map, invertible
center differential, common ball, and smooth inverse are all derived. -/
theorem exists_smooth_radialChart (f : ℂ → ℝ) (r : ℝ) (hr : 0 < r)
    (hf : ContDiffOn ℝ ∞ f (ball 0 r)) (hf0 : 0 < f 0) :
    ∃ (δ : ℝ) (_ : 0 < δ) (e : OpenPartialHomeomorph ℂ ℂ),
      e.source = ball 0 δ ∧ e.source ⊆ ball 0 r ∧
      e 0 = 0 ∧ EqOn e (straighten f) e.source ∧
      ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e.symm e.target ∧
      (∀ z ∈ e.source, Form.pullback (E := ℂ) (M := ℂ) e (fun _ ↦ planeAlternating) z = f z • planeAlternating) ∧
      (∀ _hInv : ∀ (u : Circle) (z : ℂ), z ∈ ball 0 r → f ((u : ℂ)*z) = f z,
        ∀ (u : Circle) (z : ℂ), z ∈ e.source →
          (u : ℂ)*z ∈ e.source ∧ e ((u : ℂ)*z) = (u : ℂ)*e z) := by
  have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hc := ((hf 0 h0).contDiffAt (isOpen_ball.mem_nhds h0)).continuousAt
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), f 0/2 < f z := hc.eventually (Ioi_mem_nhds (half_lt_self hf0))
  have hset : ball (0 : ℂ) r ∩ {z | f 0/2 < f z} ∈ 𝓝 (0 : ℂ) :=
    inter_mem (isOpen_ball.mem_nhds h0) hev
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hset
  have hsf : ContDiffOn ℝ ∞ f (ball 0 s) := hf.mono (fun _ hz ↦ (hsub hz).1)
  have hbound : ∀ z ∈ ball 0 s, f 0/2 ≤ f z := fun _ hz ↦ (hsub hz).2.le
  obtain ⟨δ,hδ,e,hSrc,hSub,hE0,hEq,hF,hI⟩ :=
    exists_smooth_radialChart_of_lower_bound f s (f 0/2) hs hsf (half_pos hf0) hbound
  have hSubR : e.source ⊆ ball 0 r := fun _ hz ↦ (hsub (hSub hz)).1
  refine ⟨δ,hδ,e,hSrc,hSubR,hE0,hEq,hF,hI,?_,?_⟩
  · intro z hz
    have hder : fderiv ℝ e z = fderiv ℝ (straighten f) z :=
      (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hz) hEq).fderiv_eq
    apply ContinuousAlternatingMap.ext
    intro v
    change planeArea (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) e z (v 0))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) e z (v 1)) = f z*planeArea (v 0) (v 1)
    rw [mfderiv_eq_fderiv,hder]
    exact straighten_standardForm f s (f 0/2) hsf (half_pos hf0) hbound (hSub hz) (v 0) (v 1)
  · intro hInv u z hz
    have huz : (u : ℂ)*z ∈ e.source := by
      rw [hSrc,mem_ball,dist_zero_right] at hz ⊢
      simpa only [norm_mul,Circle.norm_coe,one_mul] using hz
    refine ⟨huz,?_⟩
    rw [hEq huz,hEq hz]
    exact straighten_mul_unit f r hInv u (hSubR hz)

end CannasHarness.Chapter28SurfaceRadialChart
