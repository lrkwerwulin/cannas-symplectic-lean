import CannasHarness.Chapter06RiemannianCoordinateKoszul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The true geodesic spray changes under a chart change by the
ordinary chain rule for actual first and second Fréchet derivatives. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 720000
set_option maxSynthPendingDepth 5
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U V : Set E} {g k : E → Gram E} {φ : E → E}

theorem metric_pullback_derivative (hg : IsSmoothChartMetric U g) (hk : IsSmoothChartMetric V k)
    (hφ : ContDiffOn ℝ ∞ φ U) (hφV : MapsTo φ U V)
    (hP : ∀ x ∈ U, ∀ u v, g x u v = k (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v))
    {x : E} (hx : x ∈ U) (d u v : E) :
    fderiv ℝ g x d u v =
      fderiv ℝ k (φ x) (fderiv ℝ φ x d) (fderiv ℝ φ x u) (fderiv ℝ φ x v) +
      k (φ x) (fderiv ℝ (fderiv ℝ φ) x d u) (fderiv ℝ φ x v) +
      k (φ x) (fderiv ℝ φ x u) (fderiv ℝ (fderiv ℝ φ) x d v) := by
  let D := fderiv ℝ φ
  let B := fderiv ℝ D x
  let t : E → Gram E := k ∘ φ
  have hUD := hg.open_target.mem_nhds hx
  have hKg : DifferentiableAt ℝ k (φ x) :=
    (hk.smooth.contDiffAt (hk.open_target.mem_nhds (hφV hx))).differentiableAt (by simp)
  have hφg : DifferentiableAt ℝ φ x := (hφ.contDiffAt hUD).differentiableAt (by simp)
  have hK : HasFDerivAt t ((fderiv ℝ k (φ x)).comp (D x)) x :=
    hKg.hasFDerivAt.comp x hφg.hasFDerivAt
  have hG : HasFDerivAt g (fderiv ℝ g x) x :=
    ((hg.smooth.contDiffAt hUD).differentiableAt (by simp)).hasFDerivAt
  have hDinf : ContDiffOn ℝ ∞ D U := hφ.fderiv_of_isOpen hg.open_target (by simp)
  have hD : HasFDerivAt D B x := ((hDinf.contDiffAt hUD).differentiableAt (by simp)).hasFDerivAt
  let L : ℝ → E := fun s => x + s • d
  have hLd : HasDerivAt (fun s : ℝ => s • d) d 0 := by
    simpa only [one_smul,id_eq] using (hasDerivAt_id (0:ℝ)).smul_const d
  have hL : HasDerivAt L d 0 := hLd.const_add x
  have hLx : L 0 = x := by simp [L]
  have hA := hG.comp_hasDerivAt_of_eq 0 hL hLx.symm
  have hC := hK.comp_hasDerivAt_of_eq 0 hL hLx.symm
  have hB := hD.comp_hasDerivAt_of_eq 0 hL hLx.symm
  have hdg : HasDerivAt (fun s => g (L s) u v) (fderiv ℝ g x d u v) 0 := by
    simpa only [map_zero,add_zero,Function.comp_apply] using ((hA.clm_apply (hasDerivAt_const 0 u)).clm_apply
      (hasDerivAt_const 0 v))
  have hB1 (w : E) : HasDerivAt (fun s => D (L s) w) (B d w) 0 := by
    simpa only [map_zero,add_zero,Function.comp_apply] using hB.clm_apply (hasDerivAt_const 0 w)
  have hdk1 : HasDerivAt (fun s => t (L s) (D (L s) u))
      (fderiv ℝ k (φ x) (D x d) (D x u) + k (φ x) (B d u)) 0 := by
    simpa only [Function.comp_apply,hLx,ContinuousLinearMap.comp_apply,t] using hC.clm_apply (hB1 u)
  have hdk2 : HasDerivAt (fun s => t (L s) (D (L s) u) (D (L s) v))
      ((fderiv ℝ k (φ x) (D x d) (D x u) + k (φ x) (B d u)) (D x v) +
        k (φ x) (D x u) (B d v)) 0 := by
    simpa only [hLx,Function.comp_apply,t] using hdk1.clm_apply (hB1 v)
  have heq : (fun s => g (L s) u v) =ᶠ[𝓝 (0:ℝ)] (fun s => t (L s) (D (L s) u) (D (L s) v)) := by
    filter_upwards [hL.continuousAt.preimage_mem_nhds (hLx.symm ▸ hUD)] with s hs
    exact hP (L s) hs u v
  have he := (hdg.congr_of_eventuallyEq heq.symm).unique hdk2
  simpa only [add_apply] using he

/-- Actual Christoffel acceleration is compatible with the derivative
of the chart change, with the inhomogeneous second-derivative term. -/
theorem christoffel_coordinate_change [FiniteDimensional ℝ E]
    (hg : IsSmoothChartMetric U g) (hk : IsSmoothChartMetric V k)
    (hφ : ContDiffOn ℝ ∞ φ U) (hφV : MapsTo φ U V)
    (hP : ∀ x ∈ U, ∀ u v, g x u v = k (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v))
    {x : E} (hx : x ∈ U) (honto : Function.Surjective (fderiv ℝ φ x)) (u v : E) :
    fderiv ℝ φ x (christoffel g x u v) =
      christoffel k (φ x) (fderiv ℝ φ x u) (fderiv ℝ φ x v) +
        fderiv ℝ (fderiv ℝ φ) x u v := by
  let A := fderiv ℝ φ x
  let B := fderiv ℝ (fderiv ℝ φ) x
  have hφ' := hφ.contDiffAt (hg.open_target.mem_nhds hx)
  have hle : (2 : ℕ∞ω) ≤ ∞ := by
    change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top
  have h2 : ContDiffAt ℝ 2 φ x := hφ'.of_le hle
  have hs := h2.isSymmSndFDerivAt (by simp)
  have hB (b c : E) : B b c = B c b := hs.eq b c
  have hv : φ x ∈ V := hφV hx
  have hi := chartGram_isInvertible hk hv
  rcases hi with ⟨L,hL⟩
  have hInj : Function.Injective (k (φ x)) := by rw [← hL]; exact L.injective
  apply hInj
  ext w
  obtain ⟨t,rfl⟩ := honto w
  change k (φ x) (A (christoffel g x u v)) (A t) =
    k (φ x) (christoffel k (φ x) (A u) (A v) + B u v) (A t)
  rw [← hP x hx (christoffel g x u v) t,christoffel_koszul hg hx u v t,map_add,add_apply,
    christoffel_koszul hk hv (A u) (A v) (A t)]
  have hdu : fderiv ℝ g x u v t =
    fderiv ℝ k (φ x) (A u) (A v) (A t) + k (φ x) (B u v) (A t) + k (φ x) (A v) (B u t) :=
      metric_pullback_derivative hg hk hφ hφV hP hx u v t
  have hdv : fderiv ℝ g x v u t =
    fderiv ℝ k (φ x) (A v) (A u) (A t) + k (φ x) (B v u) (A t) + k (φ x) (A u) (B v t) :=
      metric_pullback_derivative hg hk hφ hφV hP hx v u t
  have hdt : fderiv ℝ g x t u v =
    fderiv ℝ k (φ x) (A t) (A u) (A v) + k (φ x) (B t u) (A v) + k (φ x) (A u) (B t v) :=
      metric_pullback_derivative hg hk hφ hφV hP hx t u v
  rw [hdu,hdv,hdt,hB v u,hB t u,hB t v,hk.symmetric _ hv (B u t) (A v)]
  ring

#print axioms metric_pullback_derivative
#print axioms christoffel_coordinate_change
end CannasHarness.Smooth.Ch06RiemannianCoordinates
