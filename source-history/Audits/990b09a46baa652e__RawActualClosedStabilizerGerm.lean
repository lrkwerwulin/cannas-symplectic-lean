import CannasHarness.Chapter28ActualClosedStabilizerIdentityGerm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.RawActualClosedStabilizerGerm
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualClosedStabilizerIdentityGerm

private abbrev T := Unit→Circle
local notation "D" => CircleProductModel Unit
local notation "Iᴛ" => 𝓘(ℝ,D)
local notation "Iᴄ" => 𝓘(ℝ,ℂ)
local instance rawAtlas : ChartedSpace D T := standardCircleProductChartedSpace Unit
private def phase (g:T) : ℂ := (g ():ℂ)
private def flip : T := fun _↦ -(1:Circle)

private theorem rawPhaseSmooth : ContMDiff Iᴛ Iᴄ ∞ phase :=
  (contDiff_apply ℝ ℂ ()).contMDiff.comp (standardCircleProduct_complex_coe_contMDiff Unit)

private def rawSquareAction : SmoothAction D T ℂ ℂ where
  action g x := phase g*phase g*x
  one x := by simp [phase]
  mul g h x := by
    change ((g ()*h ():Circle):ℂ)*((g ()*h ():Circle):ℂ)*x =
      (g ():ℂ)*(g ():ℂ)*((h ():ℂ)*(h ():ℂ)*x)
    simp only [Circle.coe_mul]
    ring
  smooth := by
    have h : ContMDiff ((Iᴄ).prod Iᴄ) Iᴄ ∞ (fun q:ℂ × ℂ ↦q.1*q.1*q.2) := by
      rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact ((contDiff_fst.mul contDiff_fst).mul contDiff_snd).contMDiff
    exact h.comp ((rawPhaseSmooth.comp contMDiff_fst).prodMk contMDiff_snd)

private theorem flip_ne_one : flip≠(1:T) := by
  intro h
  have he : (-1:ℂ)=1 := congrArg phase h
  norm_num at he

private theorem rawFlipIdentity : rawSquareAction.action flip=id := by
  funext z
  change (-1:ℂ)*(-1)*z=z
  norm_num

/-- A stock action with the actual finite two-point original
stabilizer at 1. The compact subgroup proof does not replace it
by a connected product of circles at this point. -/
theorem raw_sq_at_one_has_exact_two_element_stabilizer (g:T) :
    g∈rawSquareAction.stabilizer (1:ℂ) ↔ g=1 ∨ g=flip := by
  constructor
  · intro hg
    change phase g*phase g*(1:ℂ)=1 at hg
    have hh : phase g*phase g=1 := by simpa only [mul_one] using hg
    have hh' : (phase g-1)*(phase g+1)=0 := by
      calc
        (phase g-1)*(phase g+1)=phase g*phase g-1 := by ring
        _=0 := sub_eq_zero.mpr hh
    rcases mul_eq_zero.mp hh' with h|h
    · left
      funext u
      cases u
      apply Subtype.ext
      exact sub_eq_zero.mp h
    · right
      funext u
      cases u
      apply Subtype.ext
      change phase g=(-1:ℂ)
      calc
        phase g=(phase g+1)-1 := by ring
        _=-1 := by rw [h,zero_sub]
  · rintro (rfl|rfl)
    · exact rawSquareAction.one 1
    · exact congrFun rawFlipIdentity 1

/-- The nonidentity element here actually has identity native jet
at 1. The actual generic closed-subgroup identity germ applies to
the original genuinely finite example, without a stock mark of its
two-point stabilizer. -/
theorem raw_sq_nonidentity_gives_actual_fixed_germ :
    flip≠(1:T) ∧
    (mfderiv Iᴄ Iᴄ (rawSquareAction.action flip) (1:ℂ):ℂ→L[ℝ]ℂ)=ContinuousLinearMap.id ℝ ℂ ∧
    rawSquareAction.action flip=ᶠ[𝓝 (1:ℂ)] id := by
  have h : (mfderiv Iᴄ Iᴄ (rawSquareAction.action flip) (1:ℂ):ℂ→L[ℝ]ℂ)=ContinuousLinearMap.id ℝ ℂ := by
    rw [rawFlipIdentity,mfderiv_id]
    rfl
  exact ⟨flip_ne_one,h,actualClosedStockIdentityJet_eventuallyEq
    rawSquareAction 1 ⟨flip,congrFun rawFlipIdentity 1⟩ h⟩

#print axioms raw_sq_at_one_has_exact_two_element_stabilizer
#print axioms raw_sq_nonidentity_gives_actual_fixed_germ
end CannasHarness.RawActualClosedStabilizerGerm
