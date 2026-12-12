import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Basic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NativeImmersionCriterion
variable {EA EB EC HA HB HC A B C : Type*}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HA] [TopologicalSpace HB] [TopologicalSpace HC]
  {IA : ModelWithCorners ℝ EA HA} {IB : ModelWithCorners ℝ EB HB} {IC : ModelWithCorners ℝ EC HC}
  [TopologicalSpace A] [ChartedSpace HA A] [TopologicalSpace B] [ChartedSpace HB B]
  [TopologicalSpace C] [ChartedSpace HC C]

/-- A locally constructed smooth left inverse into a genuine
diffeomorphic model forces injectivity of the actual native differential.
The final geometric application constructs every such local map. -/
theorem injective_mfderiv_of_local_retraction
    (e : A ≃ₘ⟮IA,IC⟯ C) (f : A → B) (hf : ContMDiff IA IB ∞ f)
    (hLocal : ∀ x : A, ∃ g : B → C, ContMDiffAt IB IC ∞ g (f x) ∧
      g ∘ f =ᶠ[𝓝 x] (e : A → C)) :
    ∀ x : A, Function.Injective (mfderiv IA IB f x) := by
  intro x
  obtain ⟨g,hg,hEq⟩ := hLocal x
  have hd := mfderiv_comp x (hg.mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp))
  have hE : (show EA →L[ℝ] EC from mfderiv IA IC e x)=
      (show EB →L[ℝ] EC from mfderiv IB IC g (f x)).comp
        (show EA →L[ℝ] EB from mfderiv IA IB f x) :=
    hEq.mfderiv_eq.symm.trans hd
  have hId := mfderiv_comp x (e.symm.contMDiffAt.mdifferentiableAt (by simp))
    (e.contMDiffAt.mdifferentiableAt (by simp))
  have hfun : (e.symm : C → A) ∘ e=id := funext e.left_inv
  rw [hfun,mfderiv_id] at hId
  let Df : EA →L[ℝ] EB := mfderiv IA IB f x
  let De : EA →L[ℝ] EC := mfderiv IA IC e x
  let Dg : EB →L[ℝ] EC := mfderiv IB IC g (f x)
  let Di : EC →L[ℝ] EA := mfderiv IC IA e.symm (e x)
  have hE' : De=Dg.comp Df := hE
  have hId' : ContinuousLinearMap.id ℝ EA=Di.comp De := hId
  change Function.Injective Df
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro v hv
  change v=0
  have hv0 : Df v=0 := hv
  have he0 : De v=0 :=
    (congrArg (fun L : EA →L[ℝ] EC => L v) hE').trans
      ((congrArg Dg hv0).trans Dg.map_zero)
  have h := congrArg (fun L : EA →L[ℝ] EA => L v) hId'
  exact h.trans ((congrArg Di he0).trans Di.map_zero)

#print axioms injective_mfderiv_of_local_retraction
end CannasHarness.Smooth.Ch09NativeImmersionCriterion
