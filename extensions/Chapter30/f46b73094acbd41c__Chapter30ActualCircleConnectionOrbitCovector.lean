import CannasHarness.Chapter30NativeOriginalCircleZeroSlice
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! The actual invariant normalized original circle connection
applied to a group-direction orbit derivative is the actual
left-translation covector. In particular the value is independent
of the choice of the point in the original total space. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {G F Z : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IF" => 𝓘(ℝ,F)

theorem actual_circle_connection_normalized_all_fundamental
    (φ : SmoothAction ℝ G F Z) (α : Form F Z 1)
    (hNorm : ∀ z : Z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (z : Z) (X : ℝ) : Form.eval₁ α z (φ.fundamental X z)=X := by
  let D : ℝ→L[ℝ] F := mfderiv IR IF (fun g : G => φ.action g z) 1
  let L : F→L[ℝ] ℝ := nativeOneCovector (α z)
  have hL (v : F) : L v=Form.eval₁ α z v := nativeOneCovector_eval (E:=F) (α z) v
  have h1 : L (D 1)=1 := (hL _).trans (hNorm z)
  have hX : D X=X • D 1 := calc
    D X=D (X • (1:ℝ)) := by simp
    _=X • D 1 := D.map_smul X (1:ℝ)
  change Form.eval₁ α z (D X)=X
  rw [← hL,hX,map_smul,h1,smul_eq_mul,mul_one]

variable [LieGroup IR ∞ G]

/-- Translate at the actual group point before differentiating the
actual orbit. The normalized connection sees exactly the true
left-translation covector, not an assumed product chart. -/
theorem actual_circle_connection_orbit_covector
    (φ : SmoothAction ℝ G F Z) (α : Form F Z 1)
    (hNorm : ∀ z : Z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v)
    (g : G) (z : Z) (X : ℝ) :
    Form.eval₁ α (φ.action g z)
      ((show ℝ→L[ℝ] F from mfderiv IR IF (fun h : G => φ.action h z) g) X) =
      (show ℝ→L[ℝ] ℝ from mfderiv IR IR (fun h : G => g⁻¹*h) g) X := by
  let o : G→Z := fun h => φ.action h z
  let a : Z→Z := φ.action g
  let l : G→G := fun h => g⁻¹*h
  let k : G→Z := o ∘ l
  have ho : ContMDiff IR IF ∞ o := φ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have ha : ContMDiff IF IF ∞ a := φ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hl : ContMDiff IR IR ∞ l := contMDiff_const.mul contMDiff_id
  have hk : ContMDiff IR IF ∞ k := ho.comp hl
  have hlg : l g=1 := inv_mul_cancel g
  have hkg : k g=z := (congrArg o hlg).trans (φ.one z)
  have hAo : a ∘ k=o := by
    funext h
    change φ.action g (φ.action (g⁻¹*h) z)=φ.action h z
    rw [← φ.mul,mul_inv_cancel_left]
  let T : ℝ→L[ℝ] F := mfderiv IR IF o g
  let D : ℝ→L[ℝ] ℝ := mfderiv IR IR l g
  let L : ℝ→L[ℝ] F := mfderiv IR IF k g
  let A : F→L[ℝ] F := mfderiv IF IF a z
  let O : ℝ→L[ℝ] F := mfderiv IR IF o 1
  let O' : ℝ→L[ℝ] F := mfderiv IR IF o (l g)
  let A' : F→L[ℝ] F := mfderiv IF IF a (k g)
  have hO' : O'=O := congrArg (fun h : G => (show ℝ→L[ℝ] F from mfderiv IR IF o h)) hlg
  have hA' : A'=A := congrArg (fun p : Z => (show F→L[ℝ] F from mfderiv IF IF a p)) hkg
  have hL' : L=O'.comp D := mfderiv_comp g
    (ho.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))
  have hL : L=O.comp D := hL'.trans (congrArg (fun L : ℝ→L[ℝ] F => L.comp D) hO')
  have hT' := mfderiv_comp g (ha.mdifferentiableAt (by simp)) (hk.mdifferentiableAt (by simp))
  rw [hAo] at hT'
  have hT₀ : T=A'.comp L := hT'
  have hT : T=A.comp L := hT₀.trans (congrArg (fun A : F→L[ℝ] F => A.comp L) hA')
  change Form.eval₁ α (φ.action g z) (T X)=D X
  rw [hT,hL]
  exact (hInv g z (O (D X))).trans
    (actual_circle_connection_normalized_all_fundamental φ α hNorm z (D X))

#print axioms actual_circle_connection_normalized_all_fundamental
#print axioms actual_circle_connection_orbit_covector
end CannasHarness.Smooth.Ch30ActualCircleCoupling
