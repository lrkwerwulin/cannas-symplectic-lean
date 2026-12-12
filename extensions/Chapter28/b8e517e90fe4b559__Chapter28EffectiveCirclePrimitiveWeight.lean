import CannasHarness.Chapter28OriginalSurfaceBoundaryNormal
import CannasHarness.NativeTorsionTangentKernel
import CannasHarness.CodexAIGCToric
import Mathlib.Algebra.Group.Int.Units

/-! Actual original effectiveness and connected propagation force the
local weight to be primitive. The accepted finite-order tangent germ
propagation theorem is REUSED by exact source hash, not reproved.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28EffectiveCirclePrimitiveWeight
open CannasHarness.Smooth
open CannasHarness.NativeDelzant
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter28NativeWeightedCircleBoundary
open CannasHarness.Chapter28OriginalSurfaceBoundaryNormal
open CannasHarness.Chapter28OriginalWeightedCircleChart
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := Complex.finrank_real_complex_fact
local notation "MI" => 𝓘(ℝ,ℂ)

/-- A genuine standard Circle power character has trivial kernel only
at the primitive integer weights ±1. The actual exponential supplies a
kernel element; no abstract lattice/torus comparison is assumed. -/
theorem circle_trivial_power_kernel_primitive (k : ℤ) (hk : k ≠ 0)
    (hker : ∀ u : Circle, u^k = 1 → u = 1) : k = 1 ∨ k = -1 := by
  let u := Circle.exp (2*Real.pi/(k : ℝ))
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hu : u^k = 1 := by
    rw [← Circle.exp_zsmul]
    rw [zsmul_eq_mul]
    change Circle.exp ((k : ℝ)*(2*Real.pi/(k : ℝ))) = 1
    rw [mul_div_cancel₀ _ hkR,Circle.exp_two_pi]
  have hu1 := hker u hu
  obtain ⟨m,hm⟩ := Circle.exp_eq_one.mp hu1
  have he := congrArg (fun t : ℝ ↦ t*(k : ℝ)) hm
  rw [div_mul_cancel₀ _ hkR] at he
  have hkmR : (k : ℝ)*(m : ℝ) = 1 := by
    have hp : 0 < (2*Real.pi : ℝ) := by positivity
    have hprod : ((k : ℝ)*(m : ℝ))*(2*Real.pi) = 1*(2*Real.pi) := by nlinarith [he]
    exact mul_right_cancel₀ hp.ne' hprod
  have hkm : k*m = 1 := by exact_mod_cast hkmR
  exact Int.eq_one_or_neg_one_of_mul_eq_one hkm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold MI ∞ M]
  [T2Space M] [PreconnectedSpace M]

/-- Exact old finite-order connected propagation, applied to an ACTUAL
original open identity neighborhood. Arbitrary non-finite-order smooth
maps are NOT incorrectly inferred globally trivial from one open set. -/
theorem effective_finiteOrder_eq_one_of_local_identity
    (ψ : SmoothAction CircleModel Circle ℂ M) (hEff : ψ.IsEffective)
    (p : M) (U : Set M) (hU : IsOpen U) (hp : p ∈ U)
    (u : Circle) (hu : IsOfFinOrder u) (hFix : ∀ q ∈ U, ψ.action u q = q) : u = 1 := by
  letI : MulAction Circle M := ψ.toMulAction
  letI : FaithfulSMul Circle M := faithfulSMul_iff.mpr hEff
  letI : IsManifold MI 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hs (g : Circle) : ContMDiff MI MI 1 (fun q : M ↦ g • q) :=
    (ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)
  have hlocal : (fun q : M ↦ u • q) =ᶠ[𝓝 p] id :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hp) hFix
  have ht (v : TangentSpace MI p) : tangentMap MI MI (fun q : M ↦ u • q)
      (⟨p,v⟩ : TangentBundle MI M) = ⟨p,v⟩ :=
    tangent_fixed_over_closure_of_local_identity (hs u) (subset_closure hlocal) v
  exact eq_one_of_finiteOrder_trivial_tangent_action hs u hu ht

/-- A kernel root of the actual nonzero local weight acts identically on
an ORIGINAL open neighborhood and has finite order, hence is identity. -/
theorem original_weight_kernel_trivial (ψ : SmoothAction CircleModel Circle ℂ M)
    (hEff : ψ.IsEffective) (p : M) (k : ℤ) (hk : k ≠ 0)
    (e : OpenPartialHomeomorph M ℂ) (hep : p ∈ e.source)
    (hSrc : ∀ (u : Circle) (q : M), ψ.action u q ∈ e.source ↔ q ∈ e.source)
    (hEquiv : ∀ (u : Circle) (q : M), q ∈ e.source →
      e (ψ.action u q) = (weightedCircleAction k).action u (e q))
    (u : Circle) (hu : u^k = 1) : u = 1 := by
  apply effective_finiteOrder_eq_one_of_local_identity ψ hEff p e.source e.open_source hep u
    (isOfFinOrder_iff_zpow_eq_one.mpr ⟨k,hk,hu⟩)
  intro q hq
  apply e.injOn ((hSrc u q).mpr hq) hq
  rw [hEquiv u q hq]
  simp only [weightedCircleAction,hu,Circle.coe_one,one_mul]

/-- Weight zero is itself ruled out by original effectiveness, using
ONLY the finite-order element -1 and connected propagation. No original
isolation assumption is used. -/
theorem original_effective_local_weight_ne_zero
    (ψ : SmoothAction CircleModel Circle ℂ M) (hEff : ψ.IsEffective) (p : M) (k : ℤ)
    (e : OpenPartialHomeomorph M ℂ) (hep : p ∈ e.source)
    (hSrc : ∀ (u : Circle) (q : M), ψ.action u q ∈ e.source ↔ q ∈ e.source)
    (hEquiv : ∀ (u : Circle) (q : M), q ∈ e.source →
      e (ψ.action u q) = (weightedCircleAction k).action u (e q)) : k ≠ 0 := by
  intro hk
  have hOrder : IsOfFinOrder (-1 : Circle) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by norm_num,by simp⟩
  have hId : (-1 : Circle) = 1 := effective_finiteOrder_eq_one_of_local_identity
    ψ hEff p e.source e.open_source hep (-1) hOrder (fun q hq ↦ by
      apply e.injOn ((hSrc (-1) q).mpr hq) hq
      rw [hEquiv (-1) q hq,hk]
      simp [weightedCircleAction])
  have hh := congrArg (fun u : Circle ↦ (u : ℂ)) hId
  norm_num at hh

/-- Actual original connected effective Circle surface action forces
ANY constructed nonzero local weighted chart to have weight ±1. -/
theorem original_effective_weight_primitive (ψ : SmoothAction CircleModel Circle ℂ M)
    (hEff : ψ.IsEffective) (p : M) (k : ℤ) (hk : k ≠ 0)
    (e : OpenPartialHomeomorph M ℂ) (hep : p ∈ e.source)
    (hSrc : ∀ (u : Circle) (q : M), ψ.action u q ∈ e.source ↔ q ∈ e.source)
    (hEquiv : ∀ (u : Circle) (q : M), q ∈ e.source →
      e (ψ.action u q) = (weightedCircleAction k).action u (e q)) : k = 1 ∨ k = -1 :=
  circle_trivial_power_kernel_primitive k hk (fun u hu ↦
    original_weight_kernel_trivial ψ hEff p k hk e hep hSrc hEquiv u hu)

/-- At ANY common fixed point of the ORIGINAL effective connected
symplectic Circle surface action, isolation is DERIVED. It is not a
hypothesis of the effective original-surface pole comparison. -/
theorem original_effective_fixedPoint_isolated
    (ψ : SmoothAction CircleModel Circle ℂ M) (η : SymplecticForm ℂ M)
    (hEff : ψ.IsEffective) (p : M) (hp : ∀ u : Circle, ψ.action u p = p)
    (hη : ∀ u : Circle, Form.pullback (ψ.action u) η.form = η.form) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, (∀ u : Circle, ψ.action u q = q) → q = p := by
  obtain ⟨L,k,e,hep,he0,_heF,_heI,heSrc,heEq,_heD,_hPos⟩ :=
    exists_original_weighted_chart ψ η p hp hη
  have hk := original_effective_local_weight_ne_zero ψ hEff p k e hep heSrc heEq
  have hPrimitive := original_effective_weight_primitive ψ hEff p k hk e hep heSrc heEq
  refine ⟨e.source,e.open_source,hep,?_⟩
  intro q hq hFix
  have hh := heEq (-1) q hq
  rw [hFix (-1)] at hh
  have hchar : (((-1 : Circle)^k : Circle) : ℂ) = -1 := by
    rcases hPrimitive with hk|hk <;> simp [hk]
  change e q = (((-1 : Circle)^k : Circle) : ℂ)*e q at hh
  rw [hchar,neg_one_mul] at hh
  have hzero : e q = 0 := by
    apply Complex.ext
    · have hr := congrArg Complex.re hh
      simp only [Complex.neg_re] at hr
      change (e q).re = 0
      linarith
    · have hi := congrArg Complex.im hh
      simp only [Complex.neg_im] at hi
      change (e q).im = 0
      linarith
  exact e.injOn hq hep (hzero.trans he0.symm)

end CannasHarness.Chapter28EffectiveCirclePrimitiveWeight
