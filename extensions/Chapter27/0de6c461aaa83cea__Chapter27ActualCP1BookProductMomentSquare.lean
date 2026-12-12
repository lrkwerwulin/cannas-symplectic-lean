import CannasHarness.Chapter27ActualCP1BookProductAction
import CannasHarness.Chapter27ActualCPBookMomentSimplex

/-! The exact original product moment image: independently realize both
components in true projective factors, including the four boundary sides. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped Manifold BigOperators
namespace CannasHarness.Smooth.Ch27CPBookPolytope
open Ch21HW16 Ch25HW19 Ch25HW19Weights Ch26HW20Hopf Ch26HW20NativeCP
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch25HW19
open scoped CannasHarness.Smooth.Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

local notation "P" => HW20NativeCP 1
local notation "E" => EuclideanSpace ℂ (Fin 2)

/-- The two evaluations of the actual continuous dual moment map, in
the genuine original radian tangent directions of the coordinate torus. -/
def cpBookProductMomentCoordinates (p : P × P) : ℝ × ℝ :=
  (cpBookProductMoment p (actualNativeRadianTangent (Pi.single 0 1)),
   cpBookProductMoment p (actualNativeRadianTangent (Pi.single 1 1)))

theorem cpBookProductMomentCoordinates_components (p : P × P) :
    cpBookProductMomentCoordinates p =
      (cpBookMomentCoordinates 1 p.1 0,cpBookMomentCoordinates 1 p.2 0) := by
  unfold cpBookProductMomentCoordinates
  apply Prod.ext
  · change cpBookProductMoment p (actualNativeRadianTangent (Pi.single 0 1)) = _
    rw [cpBookProductMoment_radian_formula]
    simp
  · change cpBookProductMoment p (actualNativeRadianTangent (Pi.single 1 1)) = _
    rw [cpBookProductMoment_radian_formula]
    simp

theorem cpBookProductMomentCoordinates_on_rays (z w : E) (hz : z ≠ 0) (hw : w ≠ 0) :
    cpBookProductMomentCoordinates (hw20CPProjection 1 z,hw20CPProjection 1 w) =
      (-(1/2 : ℝ) * Complex.normSq (z 1) / bookSquareNorm z,
       -(1/2 : ℝ) * Complex.normSq (w 1) / bookSquareNorm w) := by
  rw [cpBookProductMomentCoordinates_components]
  exact Prod.ext (cpBookMomentCoordinates_formula 1 z hz 0) (cpBookMomentCoordinates_formula 1 w hw 0)

theorem cpBookCP1_radianMomentImage :
    range (fun p : P => cpBookMomentCoordinates 1 p 0) = Icc (-(1/2 : ℝ)) 0 := by
  apply Subset.antisymm
  · rintro y ⟨p,rfl⟩
    have h := cpBookMomentCoordinates_mem 1 p
    refine ⟨?_,h.1 0⟩
    simpa only [Fin.sum_univ_one] using h.2
  · intro y hy
    let x : Fin 1 → ℝ := fun _ => y
    have h : x ∈ cpBookMomentSimplex 1 := by
      refine ⟨fun _ => hy.2,?_⟩
      change -(1/2 : ℝ) ≤ ∑ i : Fin 1, x i
      rw [Fin.sum_univ_one]
      exact hy.1
    exact ⟨hw20CPProjection 1 (cpBookMomentRealization 1 x),
      congrFun (cpBookMomentRealization_exact 1 x h) 0⟩

/-- Equality, not merely containment: the two canonical lift choices
can be made independently for any pair in the closed square. -/
theorem cpBookProductMomentImage_original :
    range cpBookProductMomentCoordinates =
      Icc (-(1/2 : ℝ)) 0 ×ˢ Icc (-(1/2 : ℝ)) 0 := by
  have he : cpBookProductMomentCoordinates =
      Prod.map (fun p : P => cpBookMomentCoordinates 1 p 0) (fun q : P => cpBookMomentCoordinates 1 q 0) :=
    funext cpBookProductMomentCoordinates_components
  rw [he,Set.range_prodMap,cpBookCP1_radianMomentImage]

/-- The four actual vertices: the cartesian product of the two
two-point sets. This keeps the author’s exact negative signs. -/
theorem cpBookProductMomentImage_convexHull :
    range cpBookProductMomentCoordinates = convexHull ℝ
      (({-(1/2 : ℝ),0} : Set ℝ) ×ˢ ({-(1/2 : ℝ),0} : Set ℝ)) := by
  rw [cpBookProductMomentImage_original,convexHull_prod,convexHull_pair,
    segment_eq_Icc (by norm_num : -(1/2 : ℝ) ≤ 0)]

theorem originalCP1ProductMomentPolytope :
    cpBookProductAction.IsHamiltonian cpBookProductSymplectic ∧
    IsMomentMap cpBookProductAction cpBookProductSymplectic cpBookProductMoment ∧
    range cpBookProductMomentCoordinates = Icc (-(1/2 : ℝ)) 0 ×ˢ Icc (-(1/2 : ℝ)) 0 :=
  ⟨cpBookProduct_isHamiltonian,cpBookProduct_isMomentMap,cpBookProductMomentImage_original⟩

#print axioms cpBookProductMomentCoordinates_on_rays
#print axioms cpBookCP1_radianMomentImage
#print axioms cpBookProductMomentImage_original
#print axioms cpBookProductMomentImage_convexHull
#print axioms originalCP1ProductMomentPolytope
end CannasHarness.Smooth.Ch27CPBookPolytope
