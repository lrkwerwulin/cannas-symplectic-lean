import CannasHarness.Chapter11ViterboActualEuclideanCollarPrimitive
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-! Extend the differential of a true smooth collar profile by zero,
derive its smoothness and symmetry on the actual ambient space, and
integrate the resulting global exact form. The additive constant is
chosen so the new height literally agrees with the original collar
profile on the whole connected wider tube. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter Topology
open scoped ContDiff

namespace CannasHarness.Smooth.Ch11ViterboActualGlobalizedCollarProfile
open Ch11ViterboActualEuclideanCollarPrimitive
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_viterbo_globalizes_collar_profile_from_derivative_support
    (ψ : E→ℝ) {V K : Set E} (hV : IsOpen V) (hConn : IsPreconnected V)
    (hK : IsClosed K) (hSub : K⊆V) (hψ : ContDiffOn ℝ ∞ ψ V)
    (hSupport : ∀x∈V,x∉K→fderiv ℝ ψ x=0) :
    ∃ g : E→ℝ,ContDiff ℝ ∞ g ∧ EqOn g ψ V ∧
      (∀x∉K,fderiv ℝ g x=0) ∧ EqOn (fderiv ℝ g) (fderiv ℝ ψ) V := by
  classical
  let A : E→E→L[ℝ]ℝ := fun x=>if x∈V then fderiv ℝ ψ x else 0
  have hOpenA (x : E) (hx : x∈V) : A=ᶠ[𝓝 x] fderiv ℝ ψ := by
    have hh : ∀ᶠ y in 𝓝 x,y∈V := hV.mem_nhds hx
    filter_upwards [hh] with y hy
    exact if_pos hy
  have hOffA (x : E) (hx : x∉K) : A=ᶠ[𝓝 x] (fun _=>0) := by
    have hh : ∀ᶠ y in 𝓝 x,y∉K := hK.isOpen_compl.mem_nhds hx
    filter_upwards [hh] with y hy
    by_cases hz : y∈V
    · exact (if_pos hz).trans (hSupport y hz hy)
    · exact if_neg hz
  have hAD : ContDiff ℝ ∞ A := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈V
    · have hd : ContDiffAt ℝ ∞ (fderiv ℝ ψ) x :=
        ((hψ.fderiv_of_isOpen hV (by rw [ENat.coe_top_add_one])) x hx).contDiffAt (hV.mem_nhds hx)
      exact hd.congr_of_eventuallyEq (hOpenA x hx)
    · exact contDiff_const.contDiffAt.congr_of_eventuallyEq (hOffA x (fun h=>hx (hSub h)))
  have hASym (x u v : E) : fderiv ℝ A x u v=fderiv ℝ A x v u := by
    by_cases hx : x∈V
    · have hψx : ContDiffAt ℝ ∞ ψ x := (hψ x hx).contDiffAt (hV.mem_nhds hx)
      have hs : IsSymmSndFDerivAt ℝ ψ x := hψx.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr le_top)
      rw [(hOpenA x hx).fderiv_eq]
      exact hs u v
    · have hd := (hOffA x (fun h=>hx (hSub h))).fderiv_eq (𝕜:=ℝ)
      rw [hd,fderiv_fun_const]
      rfl
  obtain ⟨f,hf,hfD⟩ := actual_viterbo_global_smooth_primitive_for_symmetric_covector A hAD hASym
  have hEq : EqOn (fderiv ℝ f) (fderiv ℝ ψ) V := fun x hx=>
    (hfD x).fderiv.trans (if_pos hx)
  obtain ⟨c,hc⟩ := hV.exists_eq_add_of_fderiv_eq hConn (hf.differentiable (by simp)).differentiableOn
    (hψ.differentiableOn (by simp)) hEq
  let g : E→ℝ := fun x=>f x-c
  refine ⟨g,hf.sub contDiff_const,?_,?_,?_⟩
  · intro x hx
    change f x-c=ψ x
    rw [hc hx,add_sub_cancel_right]
  · intro x hx
    have hd : HasFDerivAt g (A x) x := (hfD x).sub_const c
    rw [hd.fderiv]
    exact (hOffA x hx).eq_of_nhds
  · intro x hx
    have hd : HasFDerivAt g (A x) x := (hfD x).sub_const c
    exact hd.fderiv.trans (if_pos hx)

#print axioms actual_viterbo_globalizes_collar_profile_from_derivative_support
end CannasHarness.Smooth.Ch11ViterboActualGlobalizedCollarProfile

