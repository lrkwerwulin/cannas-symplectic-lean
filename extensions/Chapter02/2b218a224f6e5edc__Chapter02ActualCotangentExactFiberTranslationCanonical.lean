import CannasHarness.Chapter02ActualNativeCotangentExactFiberTranslation
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! Cannas §2.4: the literal ambient exact fiber translation preserves
the canonical expression in every actual cotangent chart. Here the
only second derivative used is the symmetric, actual Hessian of the
base potential. This is not a new construction of the old global Form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch02ActualExactFiberTranslation

open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "IP" => 𝓘(ℝ,Phase E)
local notation "D" => Fiber E

theorem exactFiberChartTranslate_fderiv_apply (c : ℝ) {g : E → ℝ} {w : Phase E}
    (hg : ContDiffAt ℝ ∞ g w.1) (u : Phase E) :
    fderiv ℝ (exactFiberChartTranslate c g) w u =
      (u.1,u.2 + c • ((fderiv ℝ (fderiv ℝ g) w.1) u.1)) := by
  let L := fderiv ℝ (fderiv ℝ g) w.1
  have h₁ : HasFDerivAt (fun v : Phase E => v.1) (ContinuousLinearMap.fst ℝ E D) w :=
    hasFDerivAt_fst
  have h₂ : HasFDerivAt (fun v : Phase E => v.2) (ContinuousLinearMap.snd ℝ E D) w :=
    hasFDerivAt_snd
  have hD : HasFDerivAt (fderiv ℝ g) L w.1 :=
    ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h := h₁.prodMk (h₂.add ((hD.comp w h₁).const_smul c))
  exact congrArg (fun F : Phase E →L[ℝ] Phase E => F u) h.fderiv

theorem exactFiberChartTranslate_preserves_canonical (c : ℝ) {g : E → ℝ} {w : Phase E}
    (hg : ContDiffAt ℝ ∞ g w.1) (u v : Phase E) :
    bookCanonical (fderiv ℝ (exactFiberChartTranslate c g) w u)
      (fderiv ℝ (exactFiberChartTranslate c g) w v) = bookCanonical u v := by
  let Q := fderiv ℝ (fderiv ℝ g) w.1
  have hreg : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have hs : (Q v.1) u.1 = (Q u.1) v.1 :=
    (hg.isSymmSndFDerivAt hreg).eq v.1 u.1
  rw [exactFiberChartTranslate_fderiv_apply c hg u,exactFiberChartTranslate_fderiv_apply c hg v]
  change (v.2 u.1 + c • (Q v.1) u.1) - (u.2 v.1 + c • (Q u.1) v.1) =
    v.2 u.1 - u.2 v.1
  rw [hs]
  abel

private theorem actualFiberTranslate_chart_x (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) :
    (cotExtChart a z).1 = chartAt E a z.proj :=
  congrArg Prod.fst ((cotExt_apply a z).trans (cotChart_explicit a z hz))

/-- The true differential on the original total bundle, expressed
through the two genuine tangent-chart derivatives at the source and
translated target points. This is not just the model Hessian. -/
theorem nativeExactFiberTranslate_actual_derivative_chart
    (c : ℝ) (f : M → ℝ) (hf : ContMDiff IE IR ∞ f) (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) :
    (mfderiv IC IP (cotExtChart a) (nativeExactFiberTranslate c f z)).comp
        (mfderiv IC IC (nativeExactFiberTranslate c f) z) =
      (fderiv ℝ (exactFiberChartTranslate c (actualFiberChartPotential a f))
        (cotExtChart a z)).comp (mfderiv IC IP (cotExtChart a) z) := by
  let K : CR → Phase E := cotExtChart a
  let T : CR → CR := nativeExactFiberTranslate c f
  let k : Phase E → Phase E := exactFiberChartTranslate c (actualFiberChartPotential a f)
  have hK₀ : MDifferentiableAt IC IP K z :=
    (nativeExactFiberTranslate_chart_smooth a hz).mdifferentiableAt (by simp)
  have hz' : (T z).proj ∈ (chartAt E a).source := hz
  have hK₁ : MDifferentiableAt IC IP K (T z) :=
    (nativeExactFiberTranslate_chart_smooth a hz').mdifferentiableAt (by simp)
  have hT : MDifferentiableAt IC IC T z :=
    ((nativeExactFiberTranslate_smooth c f hf) z).mdifferentiableAt (by simp)
  have hw : (K z).1 = chartAt E a z.proj := actualFiberTranslate_chart_x a z hz
  have hG : ContDiffAt ℝ ∞ (actualFiberChartPotential a f) (K z).1 := by
    rw [hw]
    exact actualFiberChartPotential_contDiffAt a hf ((chartAt E a).map_source hz)
  have hk : MDifferentiableAt IP IP k (K z) :=
    ((exactFiberChartTranslate_contDiffAt c hG).differentiableAt (by simp)).mdifferentiableAt
  have hp : Continuous (fun u : CR => u.proj) :=
    FiberBundle.continuous_proj (Fiber E) (fun m : M => CotFiber (E := E) m)
  have hGerm : K ∘ T =ᶠ[𝓝 z] k ∘ K := by
    filter_upwards [hp.continuousAt.tendsto.eventually ((chartAt E a).open_source.mem_nhds hz)] with y hy
    exact nativeExactFiberTranslate_in_chart c f hf a y hy
  have hEq : (mfderiv IC IP (K ∘ T) z : Phase E →L[ℝ] Phase E) =
      mfderiv IC IP (k ∘ K) z := hGerm.mfderiv_eq
  have hkm : (mfderiv IP IP k (K z) : Phase E →L[ℝ] Phase E) = fderiv ℝ k (K z) :=
    mfderiv_eq_fderiv
  exact (mfderiv_comp z hK₁ hT).symm.trans
    (hEq.trans ((mfderiv_comp z hk hK₀).trans
      (congrArg (fun L : Phase E →L[ℝ] Phase E => L.comp (mfderiv IC IP K z)) hkm)))

/-- Evaluate the canonical coefficient in the same true chart
before and after the actual smooth fiber translation. All tangent
vectors and differentials are native on the original carrier. -/
theorem nativeExactFiberTranslate_preserves_canonical_in_chart
    (c : ℝ) (f : M → ℝ) (hf : ContMDiff IE IR ∞ f) (a : M) (z : CR)
    (hz : z.proj ∈ (chartAt E a).source) (u v : TangentSpace IC z) :
    bookCanonical
        (mfderiv IC IP (cotExtChart a) (nativeExactFiberTranslate c f z)
          (mfderiv IC IC (nativeExactFiberTranslate c f) z u))
        (mfderiv IC IP (cotExtChart a) (nativeExactFiberTranslate c f z)
          (mfderiv IC IC (nativeExactFiberTranslate c f) z v)) =
      bookCanonical (mfderiv IC IP (cotExtChart a) z u) (mfderiv IC IP (cotExtChart a) z v) := by
  let K : CR → Phase E := cotExtChart a
  let T : CR → CR := nativeExactFiberTranslate c f
  let k : Phase E → Phase E := exactFiberChartTranslate c (actualFiberChartPotential a f)
  have hD := nativeExactFiberTranslate_actual_derivative_chart c f hf a z hz
  have hV (x : Phase E) : mfderiv IC IP K (T z) (mfderiv IC IC T z x) =
      fderiv ℝ k (K z) (mfderiv IC IP K z x) :=
    congrArg (fun L : Phase E →L[ℝ] Phase E => L x) hD
  have hw : (K z).1 = chartAt E a z.proj := actualFiberTranslate_chart_x a z hz
  have hG : ContDiffAt ℝ ∞ (actualFiberChartPotential a f) (K z).1 := by
    rw [hw]
    exact actualFiberChartPotential_contDiffAt a hf ((chartAt E a).map_source hz)
  change bookCanonical (mfderiv IC IP K (T z) (mfderiv IC IC T z u))
    (mfderiv IC IP K (T z) (mfderiv IC IC T z v)) =
    bookCanonical (mfderiv IC IP K z u) (mfderiv IC IP K z v)
  rw [hV u,hV v]
  exact exactFiberChartTranslate_preserves_canonical c hG _ _

/-- One literal nonconstant real potential gives an actual fiber
translation with nonzero shift, so the distinction is not a claim
about just a constant Euclidean matrix expression. -/
def quadraticFiberPotential (x : ℝ) : ℝ := x*x

theorem quadraticFiberPotential_smooth : ContMDiff IR IR ∞ quadraticFiberPotential :=
  (contDiff_id.mul contDiff_id).contMDiff

theorem quadraticFiberPotential_differential (x : ℝ) :
    mfderiv IR IR quadraticFiberPotential x (1 : ℝ) = x+x := by
  have h : HasDerivAt quadraticFiberPotential (x+x) x := by
    change HasDerivAt (fun t : ℝ => t*t) (x+x) x
    simpa only [Pi.mul_def,id_eq,one_mul,mul_one] using
      (hasDerivAt_id x).mul (hasDerivAt_id x)
  have hm : (mfderiv IR IR quadraticFiberPotential x : ℝ →L[ℝ] ℝ) =
      fderiv ℝ quadraticFiberPotential x := mfderiv_eq_fderiv
  exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hm).trans h.deriv

theorem nativeQuadraticFiberTranslate_concrete_shift (z : NativeCot (E := ℝ) (M := ℝ)) :
    (nativeExactFiberTranslate 1 quadraticFiberPotential z).snd (1 : ℝ) =
      z.snd (1 : ℝ) + (z.proj+z.proj) := by
  let p : Fiber ℝ := nativeFiberReadout z
  let d : Fiber ℝ := nativeFiberDifferential (E := ℝ) quadraticFiberPotential z.proj
  change (p + (1 : ℝ) • d : Fiber ℝ) (1 : ℝ) = p (1 : ℝ) + (z.proj+z.proj)
  have hD : d (1 : ℝ) = z.proj+z.proj := quadraticFiberPotential_differential z.proj
  simp only [one_smul,_root_.add_apply,hD]

theorem nativeQuadraticFiberTranslate_not_lift (g : ℝ ≃ₘ⟮IR,IR⟯ ℝ) :
    nativeExactFiberTranslate 1 quadraticFiberPotential ≠
      fun z : NativeCot (E := ℝ) (M := ℝ) =>
        (⟨g z.proj,z.snd.comp (mfderiv IR IR g.symm (g z.proj))⟩ : NativeCot (E := ℝ) (M := ℝ)) := by
  apply nativeExactFiberTranslate_not_lift 1 quadraticFiberPotential (by norm_num) _ g
  refine ⟨1,?_⟩
  intro h
  have h₀ : mfderiv IR IR quadraticFiberPotential 1 (1 : ℝ) = 0 :=
    congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h
  rw [quadraticFiberPotential_differential] at h₀
  norm_num at h₀

#print axioms exactFiberChartTranslate_fderiv_apply
#print axioms exactFiberChartTranslate_preserves_canonical
#print axioms nativeExactFiberTranslate_actual_derivative_chart
#print axioms nativeExactFiberTranslate_preserves_canonical_in_chart
#print axioms quadraticFiberPotential_differential
#print axioms nativeQuadraticFiberTranslate_concrete_shift
#print axioms nativeQuadraticFiberTranslate_not_lift
end CannasHarness.Smooth.Ch02ActualExactFiberTranslation
