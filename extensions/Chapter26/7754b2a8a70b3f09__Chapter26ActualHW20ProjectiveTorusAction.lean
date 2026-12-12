import CannasHarness.Chapter26ActualHW20UnitaryAffineMoment
import CannasHarness.Chapter25ActualHW19TorusWeightOrbit
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Every original pivot chart is invariant under the actual coordinatewise
product of stock unit circles. Its true action is by phase ratios; the kernel
is precisely the diagonal scalar circle. The symplectic coefficients are
preserved as the actual affine Fubini--Study kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Complex ContinuousLinearMap
open scoped Manifold ContDiff BigOperators Matrix InnerProductSpace ComplexConjugate
open scoped CannasHarness.Smooth.Ch25HW19Weights
namespace CannasHarness.Smooth.Ch26HW20Hopf
open Ch25HW19Weights CannasHarness.Chapter29StandardCircleProductManifold

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "E" => EuclideanSpace ℂ N
local notation "T" => (N → Circle)
local notation "B" => CircleProductModel N
local notation "T'" => (Fin n → Circle)
local notation "B'" => CircleProductModel (Fin n)
local notation "Iᵀ" => 𝓘(ℝ,B)
local notation "Iᵀ'" => 𝓘(ℝ,B')
local notation "Iᴬ" => 𝓘(ℝ,A)
local notation "P" => (Fin n → ℂ)
local notation "Iᴾ" => 𝓘(ℝ,P)
local notation "IP" => inner ℂ

/-- Actual phase ratio along each nonpivot coordinate. -/
def bookProjectivePhase (i : N) : T →* T' where
  toFun g j := g (i.succAbove j) / g i
  map_one' := by
    funext j
    change (1 : Circle) / 1 = 1
    exact div_one _
  map_mul' g h := by
    funext j
    change (g (i.succAbove j) * h (i.succAbove j)) / (g i * h i) =
      g (i.succAbove j) / g i * (h (i.succAbove j) / h i)
    exact mul_div_mul_comm _ _ _ _

theorem bookProjectivePhase_apply (i : N) (g : T) (j : Fin n) :
    bookProjectivePhase i g j = g (i.succAbove j) / g i := rfl

theorem bookProjectivePhase_smooth (i : N) :
    ContMDiff Iᵀ Iᵀ' ∞ (bookProjectivePhase i) := by
  apply standardCircleProduct_contMDiff_of_coords (Fin n) _ _
  intro j
  exact (standardCircleProduct_eval_contMDiff N (i.succAbove j)).mul
    (standardCircleProduct_eval_contMDiff N i).inv

theorem bookProjectivePhase_surjective (i : N) : Surjective (bookProjectivePhase i) := by
  intro g
  let p : T := Fin.insertNth (α := fun _ : N => Circle) i 1 g
  use p
  funext j
  rw [bookProjectivePhase_apply]
  change Fin.insertNth (α := fun _ : N => Circle) i 1 g (i.succAbove j) /
    Fin.insertNth (α := fun _ : N => Circle) i 1 g i = g j
  rw [Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same,div_one]

theorem bookProjectivePhase_mem_ker (i : N) (g : T) :
    g ∈ (bookProjectivePhase i).ker ↔ ∀ j : N, g j = g i := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
    · rfl
    · exact div_eq_one.mp (congrFun h k)
  · intro h
    funext j
    exact div_eq_one.mpr (h (i.succAbove j))

/-- The true effective torus is the group quotient by the common scalar
circle, identified by the displayed pivot phases with the product of n
actual circles; the full input group still has n+1 coordinates. -/
def bookProjectiveEffectiveTorus (i : N) :
    T ⧸ (bookProjectivePhase i).ker ≃* T' :=
  QuotientGroup.quotientKerEquivOfSurjective (bookProjectivePhase i)
    (bookProjectivePhase_surjective i)

private def affineBookToPi : A →L[ℝ] P :=
  (WithLp.linearEquiv 2 ℝ P).toLinearMap.toContinuousLinearMap

private def affineBookFromPi : P →L[ℝ] A :=
  (WithLp.linearEquiv 2 ℝ P).symm.toLinearMap.toContinuousLinearMap

def bookProjectiveTorusLinear (i : N) (g : T) : A →L[ℝ] A :=
  affineBookFromPi.comp ((actualWeightedLinear (fun _ : Fin n => 1)
    (bookProjectivePhase i g)).comp affineBookToPi)

theorem bookProjectiveTorusLinear_apply (i : N) (g : T) (w : A) (j : Fin n) :
    bookProjectiveTorusLinear i g w j = (bookProjectivePhase i g j : ℂ) * w j := by
  change actualWeightedLinear (fun _ : Fin n => 1) (bookProjectivePhase i g) (WithLp.ofLp w) j = _
  rw [actualWeightedLinear_apply,zpow_one]

/-- A native smooth action on each true affine chart (not a real-angle
covering group, and not a substitute projective space). -/
def bookProjectiveTorusAction (i : N) : SmoothAction B T A A where
  action g w := bookProjectiveTorusLinear i g w
  one w := by
    apply PiLp.ext
    intro j
    rw [bookProjectiveTorusLinear_apply,map_one,Pi.one_apply,Circle.coe_one,one_mul]
  mul g h w := by
    apply PiLp.ext
    intro j
    rw [bookProjectiveTorusLinear_apply,bookProjectiveTorusLinear_apply i g,
      bookProjectiveTorusLinear_apply i h,map_mul,Pi.mul_apply,Circle.coe_mul,mul_assoc]
  smooth := by
    have h₁ : ContMDiff (Iᵀ.prod Iᴬ) Iᵀ' ∞
        (fun p : T × A => bookProjectivePhase i p.1) :=
      (bookProjectivePhase_smooth i).comp contMDiff_fst
    have h₂ : ContMDiff (Iᵀ.prod Iᴬ) Iᴾ ∞ (fun p : T × A => affineBookToPi p.2) :=
      affineBookToPi.contDiff.contMDiff.comp contMDiff_snd
    have hd := (actualWeightedTorusAction (fun _ : Fin n => (1:ℤ))).smooth.comp (h₁.prodMk h₂)
    exact affineBookFromPi.contDiff.contMDiff.comp hd

theorem bookProjectiveTorusAction_apply (i : N) (g : T) (w : A) (j : Fin n) :
    (bookProjectiveTorusAction i).action g w j = (bookProjectivePhase i g j : ℂ) * w j :=
  bookProjectiveTorusLinear_apply i g w j

theorem bookProjectiveTorusAction_fixes_everywhere_iff (i : N) (g : T) :
    (∀ w : A, (bookProjectiveTorusAction i).action g w = w) ↔
      g ∈ (bookProjectivePhase i).ker := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    let w : A := WithLp.toLp 2 (fun _ : Fin n => (1 : ℂ))
    funext j
    have hr := congrArg (fun v : A => v j) (h w)
    rw [bookProjectiveTorusAction_apply] at hr
    change (bookProjectivePhase i g j : ℂ) * 1 = 1 at hr
    exact Circle.coe_eq_one.mp (by simpa only [mul_one] using hr)
  · intro h w
    apply PiLp.ext
    intro j
    rw [bookProjectiveTorusAction_apply,h,Pi.one_apply,Circle.coe_one,one_mul]

/-- Literal nonzero homogeneous pivot is preserved by every group element. -/
theorem bookProjectiveTorus_homogeneous_stays (i : N) (g : T) (z : E) (hi : z i ≠ 0) :
    actualWeightedLinear (fun _ : N => (1 : ℤ)) g (WithLp.ofLp z) i ≠ 0 := by
  rw [actualWeightedLinear_apply,zpow_one]
  exact mul_ne_zero (Circle.coe_ne_zero _) hi

/-- The genuine affine action is exactly the original homogeneous action
followed by literal ratios, for any representative of the ray. -/
theorem bookProjectiveTorusAction_matches_homogeneous (i : N) (g : T) (z : E) :
    bookDehomog i (WithLp.toLp 2 (actualWeightedLinear (fun _ : N => (1:ℤ)) g
        (WithLp.ofLp z))) = (bookProjectiveTorusAction i).action g (bookDehomog i z) := by
  apply PiLp.ext
  intro j
  rw [bookDehomog_apply,bookProjectiveTorusAction_apply,bookProjectivePhase_apply,
    Circle.coe_div,bookDehomog_apply]
  change actualWeightedLinear (fun _ : N => (1:ℤ)) g (WithLp.ofLp z) (i.succAbove j) /
    actualWeightedLinear (fun _ : N => (1:ℤ)) g (WithLp.ofLp z) i =
      ((g (i.succAbove j) : ℂ) / (g i : ℂ)) * (z (i.succAbove j) / z i)
  simp only [actualWeightedLinear_apply,zpow_one]
  exact mul_div_mul_comm _ _ _ _

theorem bookProjectiveTorusLinear_preserves_inner (i : N) (g : T) (u v : A) :
    IP (bookProjectiveTorusLinear i g u) (bookProjectiveTorusLinear i g v) = IP u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,Complex.star_def,bookProjectiveTorusLinear_apply]
  apply Finset.sum_congr rfl
  intro j _
  let s := bookProjectivePhase i g j
  change ((s : ℂ) * v j) * conj ((s : ℂ) * u j) = v j * conj (u j)
  rw [map_mul]
  have hs : conj (s : ℂ) * (s : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one]
  calc
    _ = (conj (s : ℂ) * (s : ℂ)) * (v j * conj (u j)) := by ring
    _ = _ := by rw [hs,one_mul]

/-- The whole affine Hermitian tensor compares under the actual affine
derivative, not merely its Hamiltonian contractions. -/
theorem bookProjectiveTorus_preserves_affine_FS (i : N) (g : T) (w u v : A) :
    bookAffineFSKernel ((bookProjectiveTorusAction i).action g w)
      (fderiv ℝ ((bookProjectiveTorusAction i).action g) w u)
      (fderiv ℝ ((bookProjectiveTorusAction i).action g) w v) =
      bookAffineFSKernel w u v := by
  let F := bookProjectiveTorusLinear i g
  change bookAffineFSKernel (F w) (fderiv ℝ F w u) (fderiv ℝ F w v) = _
  rw [F.hasFDerivAt.fderiv]
  have h := congrArg Complex.re (bookProjectiveTorusLinear_preserves_inner i g w w)
  have hn : bookSquareNorm (F w) = bookSquareNorm w :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) (F w)).symm.trans
      (h.trans (inner_self_eq_norm_sq (𝕜 := ℂ) w))
  have hD : bookAffineFSDen (F w) = bookAffineFSDen w := congrArg (fun r : ℝ => r+1) hn
  simp only [bookAffineFSKernel,hD,F,bookProjectiveTorusLinear_preserves_inner]

#print axioms bookProjectivePhase_smooth
#print axioms bookProjectivePhase_mem_ker
#print axioms bookProjectiveEffectiveTorus
#print axioms bookProjectiveTorusAction
#print axioms bookProjectiveTorusAction_fixes_everywhere_iff
#print axioms bookProjectiveTorusAction_matches_homogeneous
#print axioms bookProjectiveTorus_preserves_affine_FS
end CannasHarness.Smooth.Ch26HW20Hopf
