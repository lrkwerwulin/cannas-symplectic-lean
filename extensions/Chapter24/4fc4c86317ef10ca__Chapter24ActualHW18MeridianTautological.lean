import CannasHarness.Chapter24ActualHW18MeridianSmoothCoordinates

/-! Pull the original tautological covector back along the literal fixed-j
meridian section. There is no assumed comparison with the reduced form. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter Bundle
namespace CannasHarness.Smooth.Ch24HW18

local instance ch24MeridianFormFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "I" => 𝓡 2
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JY" => 𝓘(ℝ,ℝ × ℝ)
local notation "JP" => ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)

theorem axialHeightSubtype_hasMFDeriv (z : AxialHeightDomain) :
    HasMFDerivAt JR JR (Subtype.val : AxialHeightDomain → ℝ) z (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  change HasFDerivWithinAt ((Subtype.val : AxialHeightDomain → ℝ) ∘ (chartAt ℝ z).symm)
      (ContinuousLinearMap.id ℝ ℝ) (range JR) z.val
  have he := (AxialHeightDomain.chartAt_subtype_val_symm_eventuallyEq (H := ℝ) (x := z)).symm
  change ((Subtype.val : AxialHeightDomain → ℝ) ∘ (chartAt ℝ z).symm)
    =ᶠ[𝓝 z.val] (id : ℝ → ℝ) at he
  exact ((hasFDerivAt_id z.val).congr_of_eventuallyEq he).hasFDerivWithinAt

theorem meridianHeightTangent (t : AxialHeightDomain) (a : ℝ) :
    meridianFibreCoordinates t (mfderiv JR I bandMeridian t a) = (0,a) := by
  have hB : MDifferentiableAt JR I bandMeridian t :=
    bandMeridian_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hY : MDifferentiableAt I JY sphereYZ (bandMeridian t) :=
    sphereYZ_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have h : mfderiv JR JY (sphereYZ ∘ bandMeridian) t =
      (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ) := by
    have hg : sphereYZ ∘ bandMeridian = (fun u : AxialHeightDomain => ((0 : ℝ),u.val)) := rfl
    rw [hg,modelWithCornersSelf_prod,← chartedSpaceSelf_prod]
    have h0 : MDifferentiableAt JR JR (fun _ : AxialHeightDomain => (0 : ℝ)) t :=
      mdifferentiableAt_const
    have hZ := mfderiv_prodMk h0 (axialHeightSubtype_hasMFDeriv t).mdifferentiableAt
    rw [mfderiv_const,(axialHeightSubtype_hasMFDeriv t).mfderiv] at hZ
    exact hZ
  have ht := mfderiv_comp t hY hB
  rw [h,sphereYZ_mfderiv] at ht
  have hT := congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => L a) ht
  exact hT.symm

/-- The canonical Liouville pairing with the actual bundle projection. -/
def nativePendulumTautological (p : Phase) : Model × DualModel →L[ℝ] ℝ :=
  p.snd.comp (mfderiv PhaseI I (fun p : Phase => p.proj) p)

theorem actualMeridianPullbackTautological (j : ℝ) (p : AxialHeightDomain × ℝ)
    (v : ℝ × ℝ) :
    nativePendulumTautological (meridianCotangentPoint p.1 j p.2)
      (mfderiv JP PhaseI (fun x : AxialHeightDomain × ℝ => meridianCotangentPoint x.1 j x.2) p v)
      = p.2 * v.1 := by
  let K : AxialHeightDomain × ℝ → Phase := fun x => meridianCotangentPoint x.1 j x.2
  let P : Phase → Sphere := fun p => p.proj
  let Q : AxialHeightDomain × ℝ → AxialHeightDomain := Prod.fst
  have hP : MDifferentiableAt PhaseI I P (K p) :=
    actualPhaseProjection_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hK : MDifferentiableAt JP PhaseI K p :=
    (meridianCotangentPoint_smooth j).contMDiffAt.mdifferentiableAt (by simp)
  have hb : MDifferentiableAt JR I bandMeridian p.1 :=
    bandMeridian_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hq : MDifferentiableAt JP JR Q p := mdifferentiableAt_fst
  have hEq : P ∘ K = bandMeridian ∘ Q := rfl
  have ht := mfderiv_comp p hP hK
  have hh := mfderiv_comp p hb hq
  rw [hEq,hh] at ht
  have hin := congrArg (fun L : ℝ × ℝ →L[ℝ] Model => L v) ht
  change mfderiv JR I bandMeridian p.1 (mfderiv JP JR Q p v) =
      mfderiv PhaseI I P (K p) (mfderiv JP PhaseI K p v) at hin
  rw [show mfderiv JP JR Q p = ContinuousLinearMap.fst ℝ ℝ ℝ from mfderiv_fst] at hin
  change (K p).snd (mfderiv PhaseI I P (K p) (mfderiv JP PhaseI K p v)) = p.2 * v.1
  rw [← hin]
  change (((j / axialRadius p.1.val) • ContinuousLinearMap.fst ℝ ℝ ℝ +
     p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp (meridianFibreCoordinates p.1))
      (mfderiv JR I bandMeridian p.1 v.1) = p.2 * v.1
  rw [ContinuousLinearMap.comp_apply,meridianHeightTangent]
  change (j / axialRadius p.1.val) * 0 + p.2 * v.1 = p.2 * v.1
  ring

#print axioms axialHeightSubtype_hasMFDeriv
#print axioms meridianHeightTangent
#print axioms actualMeridianPullbackTautological
end CannasHarness.Smooth.Ch24HW18
