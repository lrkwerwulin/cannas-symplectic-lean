import CannasHarness.Chapter28OriginalWeightedTransport

/-! Actual original Hamiltonian Circle SURFACE normal form near an
isolated fixed point. All ordinary charts, oriented weights, transformed
forms and Hamiltonians are CONSTRUCTED and transported natively.
No equivariant/symplectic chart, frame, radial density or quadratic
Hamiltonian is an input. This is a two-dimensional local result, not
arbitrary-dimensional Delzant uniqueness or global gluing.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalSurfaceBoundaryNormal
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter28NativeWeightedCircleBoundary
open CannasHarness.Chapter28OriginalWeightedCircleChart
open CannasHarness.Chapter28OriginalSurfaceFormTransport
open CannasHarness.Chapter28OriginalWeightedTransport
open CannasHarness.Chapter29IntervalGlobalSymplectic
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := Complex.finrank_real_complex_fact
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
local notation "MI" => 𝓘(ℝ,ℂ)
local notation "RI" => 𝓘(ℝ,ℝ)

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
/-- Isolated ORIGINAL fixed-point geometry excludes weight zero; this
is derived through the actual constructed original weighted chart. -/
theorem isolated_fixedPoint_weight_ne_zero (ψ : SmoothAction CircleModel Circle ℂ M)
    (p : M) (k : ℤ) (a : OpenPartialHomeomorph M ℂ) (hpa : p ∈ a.source) (ha0 : a p = 0)
    (haInv : ∀ (u : Circle) (q : M), ψ.action u q ∈ a.source ↔ q ∈ a.source)
    (haEq : ∀ (u : Circle) (q : M), q ∈ a.source → a (ψ.action u q) = (weightedCircleAction k).action u (a q))
    (hIso : ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, (∀ u : Circle, ψ.action u q = q) → q = p) : k ≠ 0 := by
  intro hk
  obtain ⟨W,hW,hpW,hIso⟩ := hIso
  have h0 : (0 : ℂ) ∈ a.target := by simpa only [ha0] using a.map_source hpa
  have hi0 : a.symm 0 = p := by rw [← ha0,a.left_inv hpa]
  have hc : ContinuousAt a.symm 0 := a.continuousOn_symm.continuousAt (a.open_target.mem_nhds h0)
  have hW0 : W ∈ 𝓝 (a.symm 0) := by rw [hi0];exact hW.mem_nhds hpW
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ a.target ∧ a.symm z ∈ W :=
    (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ a.target from a.open_target.mem_nhds h0).and (hc.eventually hW0)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
  let z : ℂ := (r/2 : ℝ)
  have hz : z ∈ ball 0 r := by
    rw [mem_ball,dist_zero_right]
    change ‖((r/2 : ℝ) : ℂ)‖ < r
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    linarith
  have hzt : z ∈ a.target := (hball hz).1
  have hq := a.map_target hzt
  have hfix (u : Circle) : ψ.action u (a.symm z) = a.symm z := by
    apply a.injOn ((haInv u _).mpr hq) hq
    rw [haEq u _ hq,hk]
    simp [weightedCircleAction]
  have hqp := hIso (a.symm z) (hball hz).2 hfix
  have he : z = 0 := (a.right_inv hzt).symm.trans (by rw [hqp,ha0])
  have hnz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hr).ne'
  exact hnz he

/-- ORIGINAL local Hamiltonian Circle-surface normal form, with explicit
period-one sign/convention and exact native symplectic pullback.
The only geometric specialization beyond a symplectic Circle action is
that p is an isolated common fixed point. The integer weight is not
assumed, and nonzero weight is a derived conclusion. -/
theorem exists_original_surface_boundaryNormal
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (p : M) (hp : ∀ u : Circle, ψ.action u p = p)
    (hη : ∀ u : Circle, Form.pullback (ψ.action u) η.form = η.form)
    (H : M → ℝ) (hH : ContMDiff MI RI 1 H)
    (hHam : ∀ (q : M) (v : ℂ), mfderiv MI RI H q v = η.form q ![ψ.fundamental unitPeriodGenerator q,v])
    (hIso : ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, (∀ u : Circle, ψ.action u q = q) → q = p) :
    ∃ (k : ℤ) (_ : k ≠ 0) (e : OpenPartialHomeomorph M ℂ),
      p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn MI MI ∞ e e.source ∧ ContMDiffOn MI MI ∞ e.symm e.target ∧
      (∀ (u : Circle) (q : M), ψ.action u q ∈ e.source ↔ q ∈ e.source) ∧
      (∀ (u : Circle) (q : M), q ∈ e.source → e (ψ.action u q) = (weightedCircleAction k).action u (e q)) ∧
      (∀ q ∈ e.source, Form.pullback e (fun _ ↦ planeAlternating) q = η.form q) ∧
      ∀ q ∈ e.source, H q = H p-Real.pi*(k : ℝ)*‖e q‖^2 := by
  obtain ⟨L,k,a,hpa,ha0,haF,haI,haInv,haEq,haD,hPos⟩ := exists_original_weighted_chart ψ η p hp hη
  have hk := isolated_fixedPoint_weight_ne_zero ψ p k a hpa ha0 haInv haEq hIso
  have h0 : (0 : ℂ) ∈ a.target := by simpa only [ha0] using a.map_source hpa
  have hi0 : a.symm 0 = p := by rw [← ha0,a.left_inv hpa]
  let θ : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ := fun z ↦ Form.pullback (E := ℂ) a.symm η.form z
  let G : ℂ → ℝ := H ∘ a.symm
  have hDinv : mfderiv MI MI a.symm 0 = L.symm.toContinuousLinearMap := by
    have he := chart_inverse_differential a haF haI h0
    rw [hi0,haD] at he
    have he' : L.toContinuousLinearMap.comp (show ℂ →L[ℝ] ℂ from mfderiv MI MI a.symm 0) = ContinuousLinearMap.id ℝ ℂ := by
      convert! he using 1
    apply ContinuousLinearMap.ext
    intro v
    apply L.injective
    change L (mfderiv MI MI a.symm 0 v) = L (L.symm v)
    rw [L.apply_symm_apply]
    have hh := congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T v) he'
    convert! hh using 1
  have hθ0 : 0 < θ 0 ![1,Complex.I] := by
    change 0 < (η.form (a.symm 0)).compContinuousLinearMap (mfderiv MI MI a.symm 0) ![(1 : ℂ),Complex.I]
    rw [hi0,hDinv]
    exact hPos
  have hθ : ContDiffOn ℝ ∞ θ a.target := native_plane_pullback_contDiffOn η.form η.isSymplectic.1 a.symm a.open_target haI
  have hG : ContDiffOn ℝ 1 G a.target :=
    (hH.comp_contMDiffOn (haI.of_le (by norm_num))).contDiffOn
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp a.open_target 0 h0
  have hθInv (u : Circle) (z : ℂ) (hz : z ∈ ball 0 r) :
      Form.pullback ((weightedCircleAction k).action u) θ z = θ z :=
    inverse_form_invariant ψ k a haI haInv haEq η.form hη (hball hz) u
  have hGHam (z : ℂ) (hz : z ∈ ball 0 r) (v : ℂ) :
      mfderiv MI RI G z v = θ z ![(weightedCircleAction k).fundamental unitPeriodGenerator z,v] :=
    inverse_hamiltonian_equation ψ k a haF haI haEq η.form H hH hHam (hball hz) v
  obtain ⟨δ,hδ,b,hbSrc,hbSub,hb0,hbF,hbI,hbForm,hbEq,hbMoment⟩ :=
    exists_native_weightedCircle_boundaryNormal θ G r hr (hθ.mono hball) hθ0 k hk hθInv (hG.mono hball) hGHam
  let e := a.trans b
  have heP : p ∈ e.source := ⟨hpa,by change a p ∈ b.source;rw [ha0,hbSrc];exact mem_ball_self hδ⟩
  have heF : ContMDiffOn MI MI ∞ e e.source :=
    hbF.comp (haF.mono (fun _ hq ↦ hq.1)) (fun _ hq ↦ hq.2)
  have heI : ContMDiffOn MI MI ∞ e.symm e.target :=
    haI.comp (hbI.mono (fun _ hy ↦ hy.1)) (fun _ hy ↦ hy.2)
  have hePres (u : Circle) (q : M) (hq : q ∈ e.source) : ψ.action u q ∈ e.source := by
    refine ⟨(haInv u q).mpr hq.1,?_⟩
    change a (ψ.action u q) ∈ b.source
    rw [haEq u q hq.1]
    exact (hbEq u (a q) hq.2).1
  refine ⟨k,hk,e,heP,?_,heF,heI,?_,?_,?_,?_⟩
  · change b (a p) = 0
    rw [ha0,hb0]
  · intro u q
    refine ⟨fun hq ↦ ?_,hePres u q⟩
    have hh := hePres u⁻¹ (ψ.action u q) hq
    have heq : ψ.action u⁻¹ (ψ.action u q) = q := by rw [← ψ.mul,inv_mul_cancel,ψ.one]
    rwa [heq] at hh
  · intro u q hq
    change b (a (ψ.action u q)) = (weightedCircleAction k).action u (b (a q))
    rw [haEq u q hq.1]
    exact (hbEq u (a q) hq.2).2
  · intro q hq
    have hB := hbForm (a q) hq.2
    have hd := mfderiv_comp q
      (((hbF (a q) hq.2).contMDiffAt (b.open_source.mem_nhds hq.2)).mdifferentiableAt (by simp))
      (((haF q hq.1).contMDiffAt (a.open_source.mem_nhds hq.1)).mdifferentiableAt (by simp))
    change planeAlternating.compContinuousLinearMap (mfderiv MI MI (b ∘ a) q) = η.form q
    rw [hd]
    change (planeAlternating.compContinuousLinearMap (mfderiv MI MI b (a q))).compContinuousLinearMap (mfderiv MI MI a q) = _
    change planeAlternating.compContinuousLinearMap (mfderiv MI MI b (a q)) = θ (a q) at hB
    rw [hB]
    exact inverse_pullback_cancel a haF haI η.form hq.1
  · intro q hq
    have hm := hbMoment (a q) hq.2
    change H (a.symm (a q)) = H (a.symm 0)-Real.pi*(k : ℝ)*‖b (a q)‖^2 at hm
    rw [a.left_inv hq.1,hi0] at hm
    exact hm

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] [ChartedSpace ℂ M] in
/-- The constructed ORIGINAL normal form gives strict extrema at every
other point of its actual original source, not merely a Hessian test. -/
theorem constructed_original_normal_strict_extremum (H : M → ℝ) (p : M) (k : ℤ)
    (e : OpenPartialHomeomorph M ℂ) (hp : p ∈ e.source) (he0 : e p = 0)
    (hNormal : ∀ q ∈ e.source, H q = H p-Real.pi*(k : ℝ)*‖e q‖^2)
    {q : M} (hq : q ∈ e.source) (hne : q ≠ p) :
    (0 < k → H q < H p) ∧ (k < 0 → H p < H q) := by
  have hneq : e q ≠ 0 := by
    intro hzero
    exact hne (e.injOn hq hp (hzero.trans he0.symm))
  have hn : 0 < ‖e q‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hneq)
  rw [hNormal q hq]
  constructor
  · intro hk
    have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hh := mul_pos (mul_pos Real.pi_pos hk') hn
    linarith
  · intro hk
    have hk' : (k : ℝ) < 0 := by exact_mod_cast hk
    have hh := mul_pos (mul_pos Real.pi_pos (neg_pos.mpr hk')) hn
    nlinarith

end CannasHarness.Chapter28OriginalSurfaceBoundaryNormal
