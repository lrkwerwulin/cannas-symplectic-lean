import CannasHarness.Chapter28AlternatingPrimitiveBridge
import CannasHarness.NativeInvariantNeighborhood
import NativeDHRelativeSmoothPrimitive

/-! Actual invariant star-shaped shrinking and actual radial Poincare
integral. All orders, the exterior equation, full covector/first jet at
the origin, and exact compact-group equivariance are PROVED. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff Manifold Interval
namespace CannasHarness.Chapter28InvariantRadialPrimitive
open NativeRelativeFormHomotopy
open CannasHarness.Chapter28AlternatingPrimitiveBridge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Domain
variable {G : Type*} [Group G]
/-- Intersection of the actual representation translates of a centered
ball. It is invariant, convex and genuinely open for compact G. -/
def invariantRadialDomain (R : G →* (E ≃L[ℝ] E)) (r : ℝ) : Set E :=
  {x | ∀ g : G, ‖R g x‖ < r}

theorem invariantRadialDomain_zero (R : G →* (E ≃L[ℝ] E)) {r : ℝ} (hr : 0 < r) :
    (0 : E) ∈ invariantRadialDomain R r := by
  intro g
  simpa using hr

theorem invariantRadialDomain_subset_ball (R : G →* (E ≃L[ℝ] E)) (r : ℝ) :
    invariantRadialDomain R r ⊆ ball 0 r := by
  intro x hx
  have h := hx 1
  rw [map_one] at h
  change ‖x‖ < r at h
  exact mem_ball_zero_iff.mpr h

theorem invariantRadialDomain_invariant (R : G →* (E ≃L[ℝ] E)) (r : ℝ) (h : G) (x : E) :
    R h x ∈ invariantRadialDomain R r ↔ x ∈ invariantRadialDomain R r := by
  constructor
  · intro hx g
    have hh := hx (g*h⁻¹)
    have he : R (g*h⁻¹) (R h x) = R g x := by
      change (R (g*h⁻¹) * R h) x = R g x
      rw [← map_mul]
      simp
    rwa [he] at hh
  · intro hx g
    change ‖(R g * R h) x‖ < r
    rw [← map_mul]
    exact hx (g*h)

theorem invariantRadialDomain_homotopyStable (R : G →* (E ≃L[ℝ] E)) (r : ℝ) :
    HomotopyStable (0 : End E) (invariantRadialDomain R r) := by
  intro x hx t ht
  change ∀ g : G, ‖R g (pathMap 0 t x)‖ < r
  intro g
  have he : pathMap (0 : End E) t x = t • x := by simp [pathMap,move]
  rw [he,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg (R g x)) ht.2).trans_lt (hx g)

theorem invariantRadialDomain_convex (R : G →* (E ≃L[ℝ] E)) (r : ℝ) :
    Convex ℝ (invariantRadialDomain R r) := by
  have he : invariantRadialDomain R r = ⋂ g : G, (R g) ⁻¹' ball (0 : E) r := by
    ext x
    simp only [invariantRadialDomain,mem_setOf_eq,mem_iInter,mem_preimage,mem_ball_zero_iff]
  rw [he]
  exact convex_iInter fun g ↦ (convex_ball (0 : E) r).linear_preimage (R g).toLinearMap

variable [TopologicalSpace G] [CompactSpace G]
theorem invariantRadialDomain_isOpen (R : G →* (E ≃L[ℝ] E)) (r : ℝ)
    (hR : Continuous (fun q : G × E ↦ R q.1 q.2)) : IsOpen (invariantRadialDomain R r) := by
  letI : MulAction G E := {
    smul := fun g x ↦ R g x
    one_smul := fun x ↦ by
      change R 1 x = x
      rw [map_one]
      rfl
    mul_smul := fun g h x ↦ by
      change R (g*h) x = R g (R h x)
      rw [map_mul]
      rfl }
  have hh := CannasHarness.NativeInvariantNeighborhood.isOpen_invariantCore hR (isOpen_ball (x := (0 : E)) (ε := r))
  change IsOpen {x : E | ∀ g : G, R g x ∈ ball 0 r} at hh
  simpa only [invariantRadialDomain,mem_ball_zero_iff] using hh
end Domain

local notation "Alt2" => E [⋀^Fin 2]→L[ℝ] ℝ
/-- Actual coefficient difference from its ORIGINAL value at zero. -/
def radialDifference (W : E → Alt2) (x : E) : BilinearForm E :=
  twoToBilin (W x) - twoToBilin (W 0)
/-- The genuine checked radial integral, not a chosen primitive witness. -/
def invariantPrimitive (W : E → Alt2) : E → Dual E := oneForm (radialDifference W) 0

theorem radialDifference_smooth {U : Set E} (W : E → Alt2) (hW : ContDiffOn ℝ ∞ W U) :
    ContDiffOn ℝ ∞ (radialDifference W) U := by
  have hT : ContDiff ℝ ∞ (twoToBilin (F := E)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Alt2) (F := BilinearForm E) (twoToBilin (F := E))
  exact (hT.comp_contDiffOn hW).sub contDiffOn_const

theorem invariantPrimitive_center (W : E → Alt2) : invariantPrimitive W 0 = 0 :=
  oneForm_eq_zero_of_fixed (radialDifference W) 0 0 (by simp)

/-- Actual all-order Poincare equation on any genuine open radial domain. -/
theorem invariantPrimitive_smooth_exact {U : Set E} (hU : IsOpen U)
    (hS : HomotopyStable (0 : End E) U) (W : E → Alt2) (hW : ContDiffOn ℝ ∞ W U)
    (hc : ∀ x ∈ U, extDeriv W x = 0) :
    ContDiffOn ℝ ∞ (invariantPrimitive W) U ∧
      ∀ x ∈ U, ∀ a b : E,
        fderiv ℝ (invariantPrimitive W) x a b - fderiv ℝ (invariantPrimitive W) x b a =
          W x ![a,b] - W 0 ![a,b] := by
  have hB := radialDifference_smooth W hW
  have hAlt (x : E) (_hx : x ∈ U) (a b : E) :
      radialDifference W x a b = -radialDifference W x b a := by
    have h1 := twoToBilin_skew (W x) a b
    have h0 := twoToBilin_skew (W 0) a b
    change twoToBilin (W x) a b - twoToBilin (W 0) a b =
      -(twoToBilin (W x) b a - twoToBilin (W 0) b a)
    linarith only [h1,h0]
  have hClosed (x : E) (hx : x ∈ U) (a b c : E) :
      fderiv ℝ (radialDifference W) x a b c + fderiv ℝ (radialDifference W) x b c a +
        fderiv ℝ (radialDifference W) x c a b = 0 := by
    have hd := ((hW x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (fun y ↦ twoToBilin (W y) - twoToBilin (W 0)) x a b c +
      fderiv ℝ (fun y ↦ twoToBilin (W y) - twoToBilin (W 0)) x b c a +
      fderiv ℝ (fun y ↦ twoToBilin (W y) - twoToBilin (W 0)) x c a b = 0
    erw [fderiv_sub_const (𝕜 := ℝ) (f := fun y : E ↦ twoToBilin (W y)) (x := x) (twoToBilin (W 0))]
    exact twoToBilin_closed_cyclic W hd (hc x hx) a b c
  refine ⟨NativeDHRelativeSmoothPrimitive.contDiffOn_smooth_relative_primitive hU 0 _ hS hB,?_⟩
  intro x hx a b
  have H := fderiv_oneForm_alternationOn (radialDifference W) 0 hU hS
    (hB.of_le (by simp)) hAlt hClosed x hx a b
  simpa [invariantPrimitive,radialDifference,twoToBilin_apply] using H

/-- The true radial primitive has ZERO first jet when the difference is
formed from the actual value at zero; no jet hypothesis is supplied. -/
theorem invariantPrimitive_first_jet {U : Set E} (hU : IsOpen U)
    (hS : HomotopyStable (0 : End E) U) (h0 : (0 : E) ∈ U)
    (W : E → Alt2) (hW : ContDiffOn ℝ ∞ W U) :
    HasFDerivAt (invariantPrimitive W) (0 : E →L[ℝ] Dual E) 0 := by
  have hh := hasFDerivAt_oneFormOn (radialDifference W) 0 hU hS
    ((radialDifference_smooth W hW).of_le (by simp)) 0 h0
  have hD (t : ℝ) : derivativeIntegrand (radialDifference W) 0 0 t = 0 := by
    ext a b
    simp [derivativeIntegrand_apply,pathMap,move,radialDifference]
  change HasFDerivAt (oneForm (radialDifference W) 0) (0 : E →L[ℝ] Dual E) 0
  simpa only [hD,intervalIntegral.integral_zero] using hh

private theorem integrand_zero_pair (B : E → BilinearForm E) (x v : E) (t : ℝ) :
    integrand B 0 x t v = B (t • x) x (t • v) := by simp [integrand,pathMap,move]

/-- Exact invariance of the ACTUAL integral primitive. Neither an invariant
primitive nor averaging of an arbitrary primitive is assumed. -/
theorem invariantPrimitive_equivariant {G : Type*} [Group G]
    (R : G →* (E ≃L[ℝ] E)) {U : Set E} (hS : HomotopyStable (0 : End E) U)
    (h0 : (0 : E) ∈ U) (_hMap : ∀ g, MapsTo (R g) U U)
    (W : E → Alt2) (_hW : ContDiffOn ℝ ∞ W U)
    (hInv : ∀ g x, x ∈ U → ∀ a b : E, W (R g x) ![R g a,R g b] = W x ![a,b])
    (g : G) (x : E) (hx : x ∈ U) (v : E) :
    invariantPrimitive W (R g x) (R g v) = invariantPrimitive W x v := by
  let P : Dual E ≃L[ℝ] Dual E :=
    (R g).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hInt (f : ℝ → Dual E) :
      (∫ t in (0 : ℝ)..1, P (f t)) = P (∫ t in (0 : ℝ)..1, f t) := by
    simp_rw [intervalIntegral, P.integral_comp_comm, P.map_sub]
  have hEq : P (invariantPrimitive W (R g x)) = invariantPrimitive W x := by
    unfold invariantPrimitive oneForm
    rw [← hInt]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have htx : t • x ∈ U := by simpa [pathMap,move] using hS x hx t ht
    have hZero (a b : E) : W 0 ![R g a,R g b] = W 0 ![a,b] := by
      simpa only [map_zero] using hInv g 0 h0 a b
    ext w
    change integrand (radialDifference W) 0 (R g x) t (R g w) =
      integrand (radialDifference W) 0 x t w
    rw [integrand_zero_pair,integrand_zero_pair,← map_smul,← map_smul]
    change twoToBilin (W (R g (t • x))) (R g x) (R g (t • w)) -
        twoToBilin (W 0) (R g x) (R g (t • w)) =
      twoToBilin (W (t • x)) x (t • w) - twoToBilin (W 0) x (t • w)
    simp only [twoToBilin_apply,hInv g (t • x) htx,hZero]
  exact congrArg (fun α : Dual E ↦ α v) hEq

end CannasHarness.Chapter28InvariantRadialPrimitive
