import CannasHarness.Chapter22ActualHW17ConstantRankLocalGraph
import CannasHarness.Chapter22ActualHW17CoadjointOrbitConstantRank
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! A real constant-rank chart and graph for the genuine coadjoint orbit
map around every original group element. No constant-rank, adapted chart,
or orbit-local graph is supplied as an assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold Topology ContDiff
open Set Function
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "J" => 𝓘(ℝ,E)
local notation "JD" => 𝓘(ℝ,D)

def coadjointOrbitInChart (ξ : D) (g : G) (x : E) : D :=
  actualCoadjoint I ((extChartAt I g).symm x) ξ

theorem coadjointOrbitInChart_smooth (ξ : D) (g : G) :
    ContDiffOn ℝ ∞ (coadjointOrbitInChart I ξ g) (extChartAt I g).target := by
  intro x hx
  have hs := (contMDiffWithinAt_extChartAt_symm_target (I := I) (n := ∞) g hx).contMDiffAt
    ((isOpen_extChartAt_target g).mem_nhds hx)
  have h := (actualCoadjointOrbit_smooth (G := G) I ξ).contMDiffAt (x := (extChartAt I g).symm x)
  exact (h.comp x hs).contDiffAt.contDiffWithinAt

theorem coadjointOrbitInChart_rank (ξ : D) (g : G) (x : E) (hx : x ∈ (extChartAt I g).target) :
    Module.finrank ℝ (ConstantRank.rangeAt (coadjointOrbitInChart I ξ g) x) =
      Module.finrank ℝ (ActualCoadjointRangeAt I ξ (1 : G)) := by
  let χ := extChartAt I g
  let y := χ.symm x
  let A : E →L[ℝ] D := mfderiv I JD (fun z : G => actualCoadjoint I z ξ) y
  let B : E →L[ℝ] E := mfderiv J I χ.symm x
  let C : E →L[ℝ] E := mfderiv I J χ y
  have hsur : B.comp C = ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hx
    rwa [I.range_eq_univ,mfderivWithin_univ] at h
  have hinj : C.comp B = ContinuousLinearMap.id ℝ E := by
    have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hx
    rwa [I.range_eq_univ,mfderivWithin_univ] at h
  let S := ContinuousLinearEquiv.equivOfInverse' B C hsur hinj
  have hs : MDifferentiableAt J I χ.symm x :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := I) (n := ∞) g hx).contMDiffAt
      ((isOpen_extChartAt_target g).mem_nhds hx)).mdifferentiableAt (by simp)
  have hO : MDifferentiableAt I JD (fun z : G => actualCoadjoint I z ξ) y :=
    (actualCoadjointOrbit_smooth (G := G) I ξ).contMDiffAt.mdifferentiableAt (by simp)
  have hd : fderiv ℝ (coadjointOrbitInChart I ξ g) x = A.comp B := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x hO hs
  change Module.finrank ℝ (LinearMap.range (fderiv ℝ (coadjointOrbitInChart I ξ g) x).toLinearMap) = _
  rw [hd]
  have hr := ConstantRank.linearRangeRank_of_actual_coordinate_equivs S
    (ContinuousLinearEquiv.refl ℝ D) A
  change Module.finrank ℝ (LinearMap.range (A.comp B).toLinearMap) =
    Module.finrank ℝ (ActualCoadjointRangeAt I ξ y) at hr
  exact hr.trans (actualCoadjointOrbit_constant_rank I ξ y)

variable [FiniteDimensional ℝ E]

local instance coadjointNativeDual_finiteDimensional : FiniteDimensional ℝ D :=
  (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] D).finiteDimensional

/-- The actual local graph in the genuine extended chart of any original
group point, from the true constant rank of the orbit map. -/
theorem coadjointOrbit_nativeLocalGraph (ξ : D) (g : G) :
    Nonempty (ConstantRank.LocalRankGraph (coadjointOrbitInChart I ξ g)
      (extChartAt I g).target ((extChartAt I g) g)) := by
  apply ConstantRank.actualFiniteDimensionalConstantRankGraph
    (isOpen_extChartAt_target (I := I) g) (mem_extChartAt_target g)
    (coadjointOrbitInChart_smooth I ξ g)
  intro x hx
  exact (coadjointOrbitInChart_rank I ξ g x hx).trans
    (coadjointOrbitInChart_rank I ξ g ((extChartAt I g) g) (mem_extChartAt_target g)).symm

#print axioms coadjointOrbitInChart_smooth
#print axioms coadjointOrbitInChart_rank
#print axioms coadjointOrbit_nativeLocalGraph
end CannasHarness.Smooth.Ch22HW17.NativeGroup
