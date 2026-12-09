import CannasHarness.NativeGlobalScalarMinimum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.NativeHessianMinimum

private theorem localMin_nonneg_deriv2 {g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    {x : ℝ} (hx : x ∈ U) (hg : ContDiffOn ℝ 2 g U) (hm : IsLocalMin g x) :
    0 ≤ deriv (deriv g) x := by
  by_contra! hneg
  have hd1 := hg.deriv_of_isOpen hU (m := 1) (by norm_num)
  have hd2 := hd1.deriv_of_isOpen hU (m := 0) (by norm_num)
  have hcont : ContinuousAt (deriv (deriv g)) x :=
    (hd2.continuousOn x hx).continuousAt (hU.mem_nhds hx)
  have he : ∀ᶠ y in 𝓝 x, deriv (deriv g) y < 0 :=
    hcont.eventually_lt continuousAt_const hneg
  have hboth : ∀ᶠ y in 𝓝 x, (y ∈ U ∧ deriv (deriv g) y < 0) ∧ g x ≤ g y :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).and (he.and hm) |>.mono (fun _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
  obtain ⟨l,r,⟨hl,hr⟩,hh⟩ := hboth.exists_Ioo_subset
  let t := (x+r)/2
  have hxt : x < t := by dsimp [t]; linarith
  have htr : t < r := by dsimp [t]; linarith
  have hsub : Icc x t ⊆ Ioo l r := fun y hy => ⟨hl.trans_le hy.1, hy.2.trans_lt htr⟩
  have h0 : deriv g x = 0 := hm.deriv_eq_zero
  have ha1 : StrictAntiOn (deriv g) (Icc x t) :=
    strictAntiOn_of_deriv_neg (convex_Icc x t)
      (hd1.continuousOn.mono (fun y hy => (hh (hsub hy)).1.1))
      (fun y hy => (hh (hsub (interior_subset hy))).1.2)
  have ha2 : StrictAntiOn g (Icc x t) :=
    strictAntiOn_of_deriv_neg (convex_Icc x t)
      (hg.continuousOn.mono (fun y hy => (hh (hsub hy)).1.1)) (by
        intro y hy
        have hy' : y ∈ Ioo x t := by rwa [interior_Icc] at hy
        rw [← h0]
        exact ha1 ⟨le_rfl,hxt.le⟩ ⟨hy'.1.le,hy'.2.le⟩ hy'.1)
  exact (not_lt_of_ge (hh (hsub ⟨hxt.le,le_rfl⟩)).2)
    (ha2 ⟨le_rfl,hxt.le⟩ ⟨hxt.le,le_rfl⟩ hxt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At an actual local minimum, each repeated-direction Hessian coefficient
in an open coordinate domain is nonnegative. The proof uses the actual
affine line, not a postulated second-order test on higher dimension. -/
theorem localMin_hessian_nonnegative (f : E → ℝ) {U : Set E} (hU : IsOpen U)
    {x : E} (hx : x ∈ U) (hf : ContDiffOn ℝ 2 f U) (hm : IsLocalMin f x) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  let l := fun t : ℝ => x + t • v
  let D := l ⁻¹' U
  have hl : ContDiff ℝ 2 l := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hD : IsOpen D := hU.preimage hl.continuous
  have hl0 : l 0 = x := by simp [l]
  have h0 : (0 : ℝ) ∈ D := by change l 0 ∈ U; rwa [hl0]
  have hg : ContDiffOn ℝ 2 (f ∘ l) D := hf.comp hl.contDiffOn (fun _ hy => hy)
  have hmin : IsLocalMin (f ∘ l) 0 :=
    (show IsLocalMin f (l 0) by rwa [hl0]).comp_continuous hl.continuous.continuousAt
  have hder : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (f ∘ l) t = fderiv ℝ f (l t) v := by
    filter_upwards [hD.mem_nhds h0] with t ht
    have hlt : HasDerivAt l v t := by
      simpa [l] using ((hasDerivAt_id t).smul_const v).const_add x
    have hd : DifferentiableAt ℝ f (l t) :=
      ((hf (l t) ht).contDiffAt (hU.mem_nhds ht)).differentiableAt (by decide)
    exact (HasFDerivAt.comp_hasDerivAt t hd.hasFDerivAt hlt).deriv
  let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hdiff := ((hfd x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hlt : HasDerivAt l v 0 := by
    simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have heq : deriv (fun t => fderiv ℝ f (l t) v) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
    have he := (ev.hasFDerivAt.comp x hdiff.hasFDerivAt)
    have he' := HasFDerivAt.comp_hasDerivAt_of_eq 0 he hlt hl0.symm
    exact he'.deriv
  exact ((Filter.EventuallyEq.deriv_eq hder).trans heq) ▸ localMin_nonneg_deriv2 hD h0 hg hmin

/-- Relative closedness of the local minima follows if every nonminimum
in the chart admits first-order or strictly negative second-order
detection. This does not assume that all critical points are minima. -/
theorem isClosed_minLocus_of_hessian_detection
    (f : E → ℝ) (hf : ContDiff ℝ 2 f)
    (hdetect : ∀ x, ¬ IsLocalMin f x →
      fderiv ℝ f x ≠ 0 ∨ ∃ v : E, fderiv ℝ (fderiv ℝ f) x v v < 0) :
    IsClosed {x : E | IsLocalMin f x} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hd1 := hf.fderiv_right (m := 1) (by norm_num)
  have hd2 := hd1.fderiv_right (m := 0) (by norm_num)
  rcases hdetect x hx with hd | ⟨v,hv⟩
  · have hN : ∀ᶠ y in 𝓝 x, fderiv ℝ f y ≠ 0 :=
      hd1.continuous.continuousAt.eventually_ne hd
    exact hN.mono fun y hy hmin => hy hmin.fderiv_eq_zero
  · have hcont : Continuous fun y => fderiv ℝ (fderiv ℝ f) y v v :=
      (hd2.continuous.clm_apply continuous_const).clm_apply continuous_const
    have hN := hcont.continuousAt.eventually_lt (x₀ := x) continuousAt_const hv
    exact hN.mono fun y hy hymin =>
      (not_lt_of_ge (localMin_hessian_nonnegative f isOpen_univ (mem_univ y)
        hf.contDiffOn hymin v)) hy

theorem isClosed_level_minLocus_of_hessian_detection
    (f : E → ℝ) (hf : ContDiff ℝ 2 f)
    (hdetect : ∀ x, ¬ IsLocalMin f x →
      fderiv ℝ f x ≠ 0 ∨ ∃ v : E, fderiv ℝ (fderiv ℝ f) x v v < 0) (a : ℝ) :
    IsClosed (NativeGlobalScalarMinimum.minLocusOnLevel f a) := by
  convert (isClosed_minLocus_of_hessian_detection f hf hdetect).preimage
    (continuous_subtype_val : Continuous (Subtype.val : f ⁻¹' ({a} : Set ℝ) → E)) using 1
  ext ⟨x,hx⟩
  have hh : f x = a := hx
  change x ∈ interior (f ⁻¹' Ici a) ↔ IsLocalMin f x
  rw [mem_interior_iff_mem_nhds, ← hh]
  rfl


theorem eventually_not_localMin_chart (f : E → ℝ) {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : x ∈ U)
    (hdetect : fderiv ℝ f x ≠ 0 ∨ ∃ v : E, fderiv ℝ (fderiv ℝ f) x v v < 0) :
    ∀ᶠ y in 𝓝 x, ¬ IsLocalMin f y := by
  have hd1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hd2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ f)) U := hd1.fderiv_of_isOpen hU (by norm_num)
  rcases hdetect with hd | ⟨v,hv⟩
  · have hc := (hd1.continuousOn x hx).continuousAt (hU.mem_nhds hx)
    exact (hc.eventually_ne hd).mono fun y hy hmin => hy hmin.fderiv_eq_zero
  · have hcont : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ f) y v v) U :=
      (hd2.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
    have hN := ((hcont x hx).continuousAt (hU.mem_nhds hx)).eventually_lt continuousAt_const hv
    filter_upwards [hN, hU.mem_nhds hx] with y hy hyU
    intro hymin
    exact (not_lt_of_ge (localMin_hessian_nonnegative f hU hyU hf hymin v)) hy

variable {M : Type*} [TopologicalSpace M]

omit [NormedSpace ℝ E] in
/-- A genuine chart detects the same local minima as the original function. -/
theorem localMin_chart_iff (f : M → ℝ) (e : OpenPartialHomeomorph M E)
    {x : M} (hx : x ∈ e.source) :
    IsLocalMin (f ∘ e.symm) (e x) ↔ IsLocalMin f x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (h.comp_continuous (e.continuousAt hx)).congr ?_
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact congrArg f (e.left_inv hy)
  · exact (show IsLocalMin f (e.symm (e x)) by rwa [e.left_inv hx]).comp_continuous
      (e.continuousAt_symm (e.map_source hx))

/-- Use one genuine open chart at each nonminimum point; no global
coordinate system is needed. The detection assumption is the remaining
geometric bridge from the flattened critical-locus/Hessian theorem. -/
theorem closed_localMin_of_native_charts (f : M → ℝ)
    (hchart : ∀ x, ¬ IsLocalMin f x →
      ∃ e : OpenPartialHomeomorph M E, x ∈ e.source ∧
        ContDiffOn ℝ 2 (f ∘ e.symm) e.target ∧
        (fderiv ℝ (f ∘ e.symm) (e x) ≠ 0 ∨
          ∃ v : E, fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e x) v v < 0)) :
    IsClosed {x : M | IsLocalMin f x} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨e,he,hs,hdet⟩ := hchart x hx
  have hn := eventually_not_localMin_chart (f ∘ e.symm) e.open_target hs (e.map_source he) hdet
  filter_upwards [(e.continuousAt he).eventually hn, e.open_source.mem_nhds he] with y hy hyE
  exact fun hm => hy ((localMin_chart_iff f e hyE).2 hm)

theorem global_min_of_native_hessian_detection [PreconnectedSpace M] (f : M → ℝ)
    (hf : Continuous f)
    (hconn : ∀ a, IsPreconnected (f ⁻¹' ({a} : Set ℝ)))
    (hchart : ∀ x, ¬ IsLocalMin f x →
      ∃ e : OpenPartialHomeomorph M E, x ∈ e.source ∧
        ContDiffOn ℝ 2 (f ∘ e.symm) e.target ∧
        (fderiv ℝ (f ∘ e.symm) (e x) ≠ 0 ∨
          ∃ v : E, fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e x) v v < 0))
    (x : M) (hx : IsLocalMin f x) : ∀ y, f x ≤ f y := by
  apply NativeGlobalScalarMinimum.global_min_of_fibers f hf hconn _ x hx
  intro a
  convert (closed_localMin_of_native_charts f hchart).preimage
    (continuous_subtype_val : Continuous (Subtype.val : f ⁻¹' ({a} : Set ℝ) → M)) using 1
  ext ⟨z,hz⟩
  have hh : f z = a := hz
  change z ∈ interior (f ⁻¹' Ici a) ↔ IsLocalMin f z
  rw [mem_interior_iff_mem_nhds, ← hh]
  rfl

end CannasHarness.NativeHessianMinimum
