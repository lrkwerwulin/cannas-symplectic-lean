import CannasHarness.Chapter22ActualHW17NativeAdjointAction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The actual multiplication germ in a single extended Lie-group chart,
and the derivative identity coming from right-translation after conjugation.
All coordinate comparisons are restricted to the true chart target. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter ChartedSpace
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H)

local notation "χ" => extChartAt I (1 : G)
local notation "a" => (extChartAt I (1 : G)) (1 : G)
local notation "J" => 𝓘(ℝ,E)
local notation "V" => (E →L[ℝ] E)

def actualProductInChart (p : E × E) : E :=
  χ ((χ).symm p.1 * (χ).symm p.2)

def actualLeftPartial (u : E) : V :=
  fderiv ℝ (fun v => actualProductInChart (G := G) I (u,v)) a

def actualRightPartial (u : E) : V :=
  fderiv ℝ (fun v => actualProductInChart (G := G) I (v,u)) a

def actualAdjointInChart (u : E) : V := actualAdjoint I ((χ).symm u)

theorem actualGroupChartBase : (χ).symm a = (1 : G) :=
  (χ).left_inv (mem_extChartAt_source (I := I) (1 : G))

variable [LieGroup I ∞ G] [I.Boundaryless]

omit [LieGroup I ∞ G] in
theorem actualGroupChartSymm_smoothAtBase :
    ContMDiffAt J I ∞ (χ).symm a :=
  (contMDiffWithinAt_extChartAt_symm_target_self (I := I) (n := ∞) (1 : G)).contMDiffAt
    ((isOpen_extChartAt_target (I := I) (1 : G)).mem_nhds (mem_extChartAt_target (1 : G)))

theorem actualGroupChartSymm_derivativeAtBase :
    mfderiv J I (χ).symm a = ContinuousLinearMap.id ℝ E := by
  have h := mfderivWithin_range_extChartAt_symm (I := I) (x := (1 : G))
  rwa [I.range_eq_univ,mfderivWithin_univ] at h

theorem actualProductInChart_smoothAtBase :
    ContDiffAt ℝ ∞ (actualProductInChart (G := G) I) (a,a) := by
  have hs := actualGroupChartSymm_smoothAtBase (G := G) I
  have hL : ContMDiffAt ((J).prod J) I ∞ (fun p : E × E => (χ).symm p.1) (a,a) :=
    hs.comp (a,a) contMDiffAt_fst
  have hR : ContMDiffAt ((J).prod J) I ∞ (fun p : E × E => (χ).symm p.2) (a,a) :=
    hs.comp (a,a) contMDiffAt_snd
  have hC : ContMDiffAt I J ∞ χ (1 : G) := contMDiffAt_extChartAt
  have hh := hC.comp_of_eq (hL.mul hR)
    (show (χ).symm a * (χ).symm a = (1 : G) by rw [actualGroupChartBase I,mul_one])
  change ContMDiffAt ((J).prod J) J ∞ (actualProductInChart (G := G) I) (a,a) at hh
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hh
  exact hh.contDiffAt

/-- Change-of-coordinates derivative with the same base chart at source and
target; at the chart center the inverse-chart derivative is the identity. -/
theorem actualChartDerivativeOfMap {f : G → G}
    (hf : MDifferentiableAt I I f 1) (hy : f 1 ∈ (χ).source) :
    fderiv ℝ (fun v => χ (f ((χ).symm v))) a =
      (mfderiv I J χ (f 1)).comp (mfderiv I I f 1) := by
  have h0 := actualGroupChartBase (G := G) I
  have hS : MDifferentiableAt J I (χ).symm a :=
    (actualGroupChartSymm_smoothAtBase (G := G) I).mdifferentiableAt (by simp)
  have hC : MDifferentiableAt I J χ (f 1) :=
    mdifferentiableAt_extChartAt (by simpa using hy)
  have d1 := mfderiv_comp_of_eq hf hS h0
  have d2 := mfderiv_comp_of_eq hC (hf.comp_of_eq a hS h0) (congrArg f h0)
  change fderiv ℝ (χ ∘ (f ∘ (χ).symm)) a = _
  rw [← mfderiv_eq_fderiv,d2,d1,actualGroupChartSymm_derivativeAtBase]
  let G1 (z : G) : V := mfderiv I J χ (f z)
  let G2 (z : G) : V := mfderiv I I f z
  change (G1 ((χ).symm a)).comp ((G2 ((χ).symm a)).comp (ContinuousLinearMap.id ℝ E)) =
    (G1 1).comp (G2 1)
  rw [h0,ContinuousLinearMap.comp_id]

theorem actualLeftPartial_eq_mfderiv (u : E) (hu : u ∈ (χ).target) :
    actualLeftPartial (G := G) I u =
      (mfderiv I J χ ((χ).symm u)).comp
        (mfderiv I I (fun g : G => (χ).symm u * g) 1) := by
  have hs : (χ).symm u ∈ (χ).source := (χ).map_target hu
  have hf : MDifferentiableAt I I (fun g : G => (χ).symm u * g) 1 :=
    (contMDiff_mul_left (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have h := actualChartDerivativeOfMap I hf (show (χ).symm u * 1 ∈ (χ).source by simpa using hs)
  rw [mul_one] at h
  simpa only [actualLeftPartial,actualProductInChart] using h

theorem actualRightPartial_eq_mfderiv (u : E) (hu : u ∈ (χ).target) :
    actualRightPartial (G := G) I u =
      (mfderiv I J χ ((χ).symm u)).comp
        (mfderiv I I (fun g : G => g * (χ).symm u) 1) := by
  have hs : (χ).symm u ∈ (χ).source := (χ).map_target hu
  have hf : MDifferentiableAt I I (fun g : G => g * (χ).symm u) 1 :=
    (contMDiff_mul_right (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have h := actualChartDerivativeOfMap I hf (show 1 * (χ).symm u ∈ (χ).source by simpa using hs)
  rw [one_mul] at h
  simpa only [actualRightPartial,actualProductInChart] using h

theorem actualLeftPartial_atBase :
    actualLeftPartial (G := G) I a = ContinuousLinearMap.id ℝ E := by
  rw [actualLeftPartial_eq_mfderiv I a (mem_extChartAt_target (1 : G)),
    actualGroupChartBase I,mfderiv_extChartAt_self]
  have h : (fun g : G => 1*g) = id := by funext g; simp
  rw [h,mfderiv_id]
  rfl

theorem actualRightPartial_atBase :
    actualRightPartial (G := G) I a = ContinuousLinearMap.id ℝ E := by
  rw [actualRightPartial_eq_mfderiv I a (mem_extChartAt_target (1 : G)),
    actualGroupChartBase I,mfderiv_extChartAt_self]
  have h : (fun g : G => g*1) = id := by funext g; simp
  rw [h,mfderiv_id]
  rfl

omit [LieGroup I ∞ G] [I.Boundaryless] in
theorem actualAdjointInChart_atBase :
    actualAdjointInChart (G := G) I a = ContinuousLinearMap.id ℝ E := by
  rw [actualAdjointInChart,actualGroupChartBase,actualAdjoint_one]

/-- The exact chart operator identity obtained from
`R_g ∘ conjugation_g = L_g`. -/
theorem actualLeftPartial_eq_right_comp_adjoint (u : E) (hu : u ∈ (χ).target) :
    actualLeftPartial (G := G) I u =
      (actualRightPartial (G := G) I u).comp (actualAdjointInChart (G := G) I u) := by
  let g := (χ).symm u
  let Rg : G → G := fun h => h*g
  let Lg : G → G := fun h => g*h
  have hr : MDifferentiableAt I I Rg (1 : G) :=
    (contMDiff_mul_right (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hc : MDifferentiableAt I I (actualConjugation g) 1 :=
    (actualConjugation_smooth I g).contMDiffAt.mdifferentiableAt (by simp)
  have hcompose : Rg ∘ actualConjugation g = Lg := by
    funext v
    simp [Rg,Lg,actualConjugation,mul_assoc]
  have hmc := mfderiv_comp_of_eq hr hc (actualConjugation_one g)
  rw [hcompose,actualConjugation_one] at hmc
  rw [actualLeftPartial_eq_mfderiv I u hu,actualRightPartial_eq_mfderiv I u hu]
  change (mfderiv I J χ g).comp (mfderiv I I Lg 1) =
    ((mfderiv I J χ g).comp (mfderiv I I Rg 1)).comp (mfderiv I I (actualConjugation g) 1)
  rw [hmc]
  rfl

/-- Actual operator derivative in the same chart, identifying its source
direction with the genuine tangent at the group identity. -/
theorem actualAdjointInChart_fderiv :
    fderiv ℝ (actualAdjointInChart (G := G) I) a =
      mfderiv I 𝓘(ℝ,V) (actualAdjoint (G := G) I) 1 := by
  have hd : MDifferentiableAt I 𝓘(ℝ,V) (actualAdjoint (G := G) I) (1 : G) :=
    (actualAdjoint_smooth (G := G) I).contMDiffAt.mdifferentiableAt (by simp)
  have hs : MDifferentiableAt J I (χ).symm a :=
    (actualGroupChartSymm_smoothAtBase (G := G) I).mdifferentiableAt (by simp)
  have hh := mfderiv_comp_of_eq hd hs (actualGroupChartBase (G := G) I)
  rw [actualGroupChartBase,actualGroupChartSymm_derivativeAtBase] at hh
  rw [← mfderiv_eq_fderiv]
  exact hh.trans (ContinuousLinearMap.comp_id _)

#print axioms actualProductInChart_smoothAtBase
#print axioms actualChartDerivativeOfMap
#print axioms actualLeftPartial_eq_right_comp_adjoint
#print axioms actualAdjointInChart_fderiv
end CannasHarness.Smooth.Ch22HW17.NativeGroup
