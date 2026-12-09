import CannasHarness.CodexAIGCUnnumbered15SmoothDolbeaultPair

/-! Homework 12 item 3, printed p.96 / PDF104:b005, pullback clause.
On open complex coordinate domains holomorphic pullback preserves type
and commutes with the actual Dolbeault components. No invertibility. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
open Set

namespace CannasHarness.Smooth.Ch16HolomorphicPullback

open Ch15CoordinateExtDeriv Ch15WirtingerBasis

variable {m n k : ℕ}

local notation "X" => Ch15Chart m
local notation "Y" => Ch15Chart n

/-- Ordinary pullback on a coordinate domain using the genuine real
within derivative. -/
def pullbackWithin (F : X → Y) (s : Set X)
    (A : Y → Y [⋀^Fin k]→L[ℝ] ℂ) (x : X) : X [⋀^Fin k]→L[ℝ] ℂ :=
  (A (F x)).compContinuousLinearMap (fderivWithin ℝ F s x)

/-- The r-th bidegree component of the genuine coordinate exterior
derivative, using the actual V36 coordinate projections. -/
def exteriorComponentWithin {i : ℕ} (A : Ch15Chart i → Ch15Chart i [⋀^Fin k]→L[ℝ] ℂ)
    (s : Set (Ch15Chart i)) (x : Ch15Chart i) (r : Fin (k+2)) :
    Ch15Chart i [⋀^Fin (k+1)]→L[ℝ] ℂ :=
  mixedComponent (extDerivWithin A s x) r

/-- The true real differential of a holomorphic map intertwines the
standard complex structures, with no rank or injectivity hypothesis. -/
theorem fderivWithin_intertwines_mulI {F : X → Y} {s : Set X} {x : X}
    (hF : DifferentiableWithinAt ℂ F s x) (hs : UniqueDiffWithinAt ℝ s x)
    (v : X) :
    fderivWithin ℝ F s x (Ch15Wirtinger.mulI v) =
      Ch15Wirtinger.mulI (fderivWithin ℝ F s x v) := by
  rw [← hF.restrictScalars_fderivWithin ℝ hs]
  change fderivWithin ℂ F s x (Complex.I • v) = Complex.I • fderivWithin ℂ F s x v
  exact map_smul _ _ _

/-- Pullback by an intertwining real differential preserves the literal
pointwise type of an arbitrary form. -/
theorem pullback_pointwiseBidegree (D : X →L[ℝ] Y)
    (hD : ∀ v : X, D (Ch15Wirtinger.mulI v) = Ch15Wirtinger.mulI (D v))
    {A : Y [⋀^Fin k]→L[ℝ] ℂ} {p q : ℕ}
    (hA : PointwiseBidegree Ch15Wirtinger.mulI p q A) :
    PointwiseBidegree Ch15Wirtinger.mulI p q (A.compContinuousLinearMap D) :=
  ⟨hA.1, pullback_slotEigen D Ch15Wirtinger.mulI Ch15Wirtinger.mulI hD A _ hA.2⟩

/-- Pullback commutes with every pointwise bidegree projection, by
uniqueness of the finite eigenspace splitting. -/
theorem mixedComponent_pullback (D : X →L[ℝ] Y)
    (hD : ∀ v : X, D (Ch15Wirtinger.mulI v) = Ch15Wirtinger.mulI (D v))
    (A : Y [⋀^Fin k]→L[ℝ] ℂ) (r : Fin (k+1)) :
    mixedComponent (A.compContinuousLinearMap D) r =
      (mixedComponent A r).compContinuousLinearMap D := by
  let L : (Y [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] (X [⋀^Fin k]→L[ℝ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapₗ D
  have hsum : (∑ j, mixedComponent (A.compContinuousLinearMap D) j) =
      ∑ j : Fin (k+1), (mixedComponent A j).compContinuousLinearMap D := by
    rw [← mixedComponent_sum]
    change L A = ∑ j : Fin (k+1), L (mixedComponent A j)
    rw [← map_sum, ← mixedComponent_sum A]
  exact congrFun (pointwiseBidegree_sum_unique Ch15Wirtinger.mulI _ _
    (mixedComponent_bidegree _) (fun j => pullback_pointwiseBidegree D hD
      (mixedComponent_bidegree A j)) hsum) r

/-- Holomorphic pullback commutes with every projection of the exterior
derivative on an open coordinate domain. This applies to distinct
complex dimensions and arbitrary, possibly singular differentials. -/
theorem exteriorComponentWithin_holomorphicPullback
    {F : X → Y} {s : Set X} {t : Set Y} {x : X}
    (hs : IsOpen s) (hx : x ∈ s) (hFt : MapsTo F s t) (hF : ContDiffOn ℂ ∞ F s)
    (A : Y → Y [⋀^Fin k]→L[ℝ] ℂ)
    (hA : DifferentiableWithinAt ℝ A t (F x)) (r : Fin (k+2)) :
    exteriorComponentWithin (pullbackWithin F s A) s x r =
      pullbackWithin F s (fun y => exteriorComponentWithin A t y r) x := by
  have h2 : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ENat) ≤ ⊤ from le_top)
  have hFR : ContDiffWithinAt ℝ ∞ F s x := (hF x hx).restrict_scalars ℝ
  have hbase := extDerivWithin_pullback hA hFR h2 hs.uniqueDiffOn
    (subset_closure (hs.interior_eq.symm ▸ hx)) hx hFt
  have hDc := fderivWithin_intertwines_mulI
    ((hF.differentiableOn (by simp)) x hx) (hs.uniqueDiffOn x hx)
  unfold exteriorComponentWithin pullbackWithin
  rw [hbase, mixedComponent_pullback _ hDc]

/-- In particular, the actual two Dolbeault projections of the exterior
derivative commute with holomorphic pullback. Here p and q are the
input bidegree; the identities actually hold even without purity. -/
theorem del_delBar_holomorphicPullback
    {F : X → Y} {s : Set X} {t : Set Y} {x : X}
    (hs : IsOpen s) (hx : x ∈ s) (hFt : MapsTo F s t) (hF : ContDiffOn ℂ ∞ F s)
    {p q : ℕ} (A : Y → Y [⋀^Fin (p+q)]→L[ℝ] ℂ)
    (hA : DifferentiableWithinAt ℝ A t (F x)) :
    let r₁ : Fin (p+q+2) := ⟨p+1, by omega⟩
    let r₂ : Fin (p+q+2) := ⟨p, by omega⟩
    (exteriorComponentWithin (pullbackWithin F s A) s x r₁ =
      pullbackWithin F s (fun y => exteriorComponentWithin A t y r₁) x) ∧
    (exteriorComponentWithin (pullbackWithin F s A) s x r₂ =
      pullbackWithin F s (fun y => exteriorComponentWithin A t y r₂) x) :=
  ⟨exteriorComponentWithin_holomorphicPullback hs hx hFt hF A hA _,
    exteriorComponentWithin_holomorphicPullback hs hx hFt hF A hA _⟩

#print axioms fderivWithin_intertwines_mulI
#print axioms pullback_pointwiseBidegree
#print axioms mixedComponent_pullback
#print axioms exteriorComponentWithin_holomorphicPullback
#print axioms del_delBar_holomorphicPullback

end CannasHarness.Smooth.Ch16HolomorphicPullback
