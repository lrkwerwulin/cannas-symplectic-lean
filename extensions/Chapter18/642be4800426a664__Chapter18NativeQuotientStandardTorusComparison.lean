import CannasHarness.Chapter18NativePeriodStandardTorusCover
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! A quotient whose actual projection is locally a native
diffeomorphism has the same smooth structure as the standard torus
product whenever its fibres are precisely those of the usual
period-one parametrization. Neither smooth inverse is postulated. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9700000
noncomputable section
open Set Function Filter Topology ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18NativePeriodLattice

open CannasHarness.Chapter29StandardCircleProductManifold
variable {k l : ℕ} {V Q : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Q] [ChartedSpace V Q]
local notation "IB" => 𝓘(ℝ,box k l)
local notation "IQ" => 𝓘(ℝ,V)
local notation "IT" => nativePeriodTorusModel k l
local notation "T" => NativePeriodTorusProduct k l

theorem nativeQuotient_standardTorus_diffeomorphism
    (q : box k l → Q) (hq : Surjective q) (hloc : IsLocalDiffeomorph IB IQ ∞ q)
    (hrel : ∀ x y : box k l, q x = q y ↔ IsIntegerBlock (x-y)) :
    letI := standardCircleProductChartedSpace (Fin k)
    ∃ e : Q ≃ₘ^∞⟮IQ,IT⟯ T, ∀ x : box k l, e (q x) = nativePeriodTorusParameter x := by
  classical
  letI := standardCircleProductChartedSpace (Fin k)
  let F : box k l → T := nativePeriodTorusParameter
  let sQ : Q → box k l := fun z => (hq z).choose
  have hQ : RightInverse sQ q := fun z => (hq z).choose_spec
  have hFs : Surjective F := by
    intro z
    obtain ⟨j,_,hj⟩ := nativePeriodTorusParameter_smooth_rightInverseAt z
    exact ⟨j z,hj z⟩
  let sT : T → box k l := fun z => (hFs z).choose
  have hT : RightInverse sT F := fun z => (hFs z).choose_spec
  have hre (x y : box k l) : q x = q y ↔ F x = F y :=
    (hrel x y).trans (nativePeriodTorusParameter_fibres x y).symm
  let desc : Q → T := F ∘ sQ
  let asc : T → Q := q ∘ sT
  have hto (x : box k l) : desc (q x) = F x := (hre _ _).mp (hQ (q x))
  have hfrom (x : box k l) : asc (F x) = q x := (hre _ _).mpr (hT (F x))
  let e : Q ≃ T := {
    toFun := desc, invFun := asc
    left_inv := by
      intro z
      change asc (F (sQ z)) = z
      rw [hfrom,hQ]
    right_inv := by
      intro z
      change desc (q (sT z)) = z
      rw [hto,hT] }
  refine ⟨⟨e,?_,?_⟩,hto⟩
  · intro z
    let x := sQ z
    have hx : q x = z := hQ z
    let h := hloc x
    have he : desc =ᶠ[𝓝 (q x)] F ∘ h.localInverse := by
      filter_upwards [h.localInverse_eventuallyEq_right] with w hw
      have hu := hto (h.localInverse w)
      change q (h.localInverse w) = w at hw
      rw [hw] at hu
      exact hu
    change ContMDiffAt IQ IT ∞ desc z
    rw [←hx]
    exact (nativePeriodTorusParameter_contMDiff.contMDiffAt.comp (q x)
      h.localInverse_contMDiffAt).congr_of_eventuallyEq he
  · intro z
    obtain ⟨a,ha,hav⟩ := nativePeriodTorusParameter_smooth_rightInverseAt z
    have he : asc = q ∘ a := by
      funext w
      change q (sT w) = q (a w)
      apply (hre _ _).mpr
      exact (hT w).trans (hav w).symm
    change ContMDiffAt IT IQ ∞ asc z
    rw [he]
    exact hloc.contMDiff.contMDiffAt.comp z ha

#print axioms nativeQuotient_standardTorus_diffeomorphism
end CannasHarness.Smooth.Ch18NativePeriodLattice
