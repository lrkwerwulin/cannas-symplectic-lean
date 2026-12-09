import CannasHarness.CodexAIGCChapter25LocalPairing

/-! §25.3, physical PDF166:b008,b010–011, printed p.158.
The strictly positive native local volume integral for the Atiyah–Bott test, using
nondegeneracy of the coefficient pairing, not its positive definiteness.
No assertion of principal-bundle extension
or compact-manifold integration. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace CannasHarness.Smooth.Ch25IntegratedWedge
open Ch25InvariantWedge

local notation "X" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

open MeasureTheory

theorem pairedWedge_local_integral_pos
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (κ : D →L[ℝ] D →L[ℝ] ℝ)
    (hκ : ∀ x, (∀ y, κ x y = 0) → x = 0)
    (a : LieValuedOneForm X X D) (p : X)
    {U : Set X} (hU : IsOpen U) (hp : p ∈ U)
    (ha : ContinuousOn (show X → X →L[ℝ] D from a) U)
    (hn : (show X →L[ℝ] D from a p) ≠ 0) :
    ∃ b : LieValuedOneForm X X D,
      ContDiff ℝ ∞ (show X → X →L[ℝ] D from b) ∧
      HasCompactSupport (show X → X →L[ℝ] D from b) ∧
      tsupport (show X → X →L[ℝ] D from b) ⊆ U ∧
      Integrable (fun x => Form.eval₂ (pairedWedge κ a b) x e₀ e₁) volume ∧
      0 < ∫ x in U, Form.eval₂ (pairedWedge κ a b) x e₀ e₁ ∂volume := by
  obtain ⟨b,hb,hcomp,hsub,hnn,hpos⟩ := pairedWedge_local_smooth_bump_test κ hκ a p
    ((ha p hp).continuousAt (hU.mem_nhds hp)) hn (hU.mem_nhds hp)
  let f : X → ℝ := fun x => Form.eval₂ (pairedWedge κ a b) x e₀ e₁
  have hzero {x : X} (hx : x ∉ Function.support (show X → X →L[ℝ] D from b)) : f x = 0 := by
    have hz : (show X →L[ℝ] D from b x) = 0 := Function.notMem_support.mp hx
    change Form.eval₂ (pairedWedge κ a b) x e₀ e₁ = 0
    rw [pairedWedge_eval]
    have h₀ : b x e₀ = 0 := DFunLike.congr_fun hz e₀
    have h₁ : b x e₁ = 0 := DFunLike.congr_fun hz e₁
    rw [h₀,h₁,map_zero,map_zero,sub_zero]
  have hs : Function.support f ⊆ Function.support (show X → X →L[ℝ] D from b) :=
    fun x hx => not_imp_not.mp (fun hy => Function.notMem_support.mpr (hzero hy)) hx
  have hts : tsupport f ⊆ tsupport (show X → X →L[ℝ] D from b) := closure_mono hs
  have hfcomp : HasCompactSupport f := hcomp.of_isClosed_subset isClosed_closure hts
  have hfU : ContinuousOn f U := by
    have hA (v : X) : ContinuousOn (fun x => (show X →L[ℝ] D from a x) v) U :=
      ha.clm_apply continuousOn_const
    have hB (v : X) : ContinuousOn (fun x => (show X →L[ℝ] D from b x) v) U :=
      hb.continuous.continuousOn.clm_apply continuousOn_const
    have hm := (κ.continuous.continuousOn.comp (hA e₀) (mapsTo_univ _ _)).clm_apply (hB e₁)
    have hn' := (κ.continuous.continuousOn.comp (hA e₁) (mapsTo_univ _ _)).clm_apply (hB e₀)
    apply (hm.sub hn').congr
    intro x _
    exact pairedWedge_eval κ a b x e₀ e₁
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact (hfU x hx).continuousAt (hU.mem_nhds hx)
    · have hx' : x ∉ tsupport f := fun h => hx (hsub (hts h))
      apply continuousAt_const.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show x ∈ (tsupport f)ᶜ from hx')] with y hy
      exact Function.notMem_support.mp (fun hh => hy (subset_closure hh))
  refine ⟨b,hb,hcomp,hsub,hcont.integrable_of_hasCompactSupport hfcomp,?_⟩
  change 0 < ∫ x in U, f x ∂volume
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := f)
    (fun x hx => Function.notMem_support.mp (fun hy => hx (hsub (hts (subset_closure hy)))))]
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hfcomp hnn hpos.ne'

#print axioms pairedWedge_local_integral_pos
end CannasHarness.Smooth.Ch25IntegratedWedge
