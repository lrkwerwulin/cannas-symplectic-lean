import CannasHarness.Chapter18ActualOpenRestrictionNativeChart
import CannasHarness.Chapter18ActualCompactBandEndpointMixedForm
import CannasHarness.Chapter27NativeSmoothClosedPullback

/-! Preserve the actual integrable system when passing to an original
open submanifold. The symplectic form is the literal pullback, the
Hamiltonians are literal restrictions, and the field is the very same
original vector in each inherited tangent space, with proved smoothness. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch27NativePullback
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
theorem actualOpenInclusion_form_eval (Ω : Form E M 2) (W : Opens M) (x : W) (u v : E) :
    Form.eval₂ (Form.pullback (E := E) (F := E) (Subtype.val : W→M) Ω) x u v =
      Form.eval₂ Ω x.val u v := by
  rw [actualCompactPeriod_pullback_eval₂]
  let L : E→L[ℝ]E := mfderiv IM IM (Subtype.val : W→M) x
  have hL : L=ContinuousLinearMap.id ℝ E := actualOpenInclusion_mfderiv_identity W x
  change Form.eval₂ Ω x.val (L u) (L v) = _
  rw [hL]
  rfl

def actualOpenRestrictedSymplecticForm (Ω : SymplecticForm E M) (W : Opens M) : SymplecticForm E W where
  form := Form.pullback (E := E) (F := E) (Subtype.val : W→M) Ω.form
  isSymplectic := by
    have hIncl : ContMDiff IM IM ∞ (Subtype.val : W→M) := contMDiff_subtype_val
    refine ⟨native_pullback_smooth _ hIncl _ Ω.isSymplectic.1,
      native_pullback_closed _ hIncl _ Ω.isSymplectic.1 Ω.isSymplectic.2.1,?_⟩
    intro x u hu
    apply Ω.isSymplectic.2.2 x.val u
    intro v
    exact (actualOpenInclusion_form_eval Ω.form W x u v).symm.trans (hu v)

/-- Smooth restriction via the actual inverse differential of the
open inclusion. Its point value is exactly the old ambient vector. -/
def actualOpenRestrictedSmoothField (V : SmoothVectorField E M) (W : Opens M) (x₀ : W) :
    SmoothVectorField E W where
  atPoint x := V.atPoint x.val
  smooth := by
    let e := actualOpenInclusion_nativePartialDiffeomorph (E:=E) W x₀
    let g := e.invFun
    let Z : W→TangentBundle IM M := fun x => ⟨x.val,V.atPoint x.val⟩
    have hZ : ContMDiff IM (IM).tangent ∞ Z := V.smooth.comp contMDiff_subtype_val
    have hg : ContMDiffOn IM IM ∞ g (W:Set M) := e.contMDiffOn_invFun
    let T := tangentMapWithin IM IM g (W:Set M)
    have hT := hg.contMDiffOn_tangentMapWithin (m := ∞) (by rw [ENat.coe_top_add_one])
      (W.isOpen.uniqueMDiffOn (I := IM))
    have hSm : ContMDiff IM (IM).tangent ∞ (T ∘ Z) :=
      hT.comp_contMDiff hZ (fun x => x.property)
    have hEq : T ∘ Z = fun x : W => (⟨x,V.atPoint x.val⟩ : TangentBundle IM W) := by
      funext x
      have hG : g x.val=x := e.left_inv (show x∈(univ:Set W) from mem_univ x)
      let L : E→L[ℝ]E := mfderivWithin IM IM g (W:Set M) x.val
      have hL : L=ContinuousLinearMap.id ℝ E := by
        change (show E→L[ℝ]E from mfderivWithin IM IM g (W:Set M) x.val) = _
        rw [mfderivWithin_of_isOpen W.isOpen x.property]
        exact actualOpenInclusion_nativeInverse_mfderiv_identity W x₀ x
      change (⟨g x.val,L (V.atPoint x.val)⟩ : TangentBundle IM W) =
        ⟨x,V.atPoint x.val⟩
      rw [hL,hG]
      rfl
    rw [←hEq]
    exact hSm

namespace ActualJointHamiltonianData
variable {n : ℕ} (H : ActualJointHamiltonianData n E M)

def actualOpenRestriction (W : Opens M) (x₀ : W) : ActualJointHamiltonianData n E W := by
  let Ω := actualOpenRestrictedSymplecticForm H.form W
  let V : Fin n→SmoothVectorField E W := fun i => actualOpenRestrictedSmoothField (H.field i) W x₀
  let f : Fin n→W→ℝ := fun i => H.f i ∘ Subtype.val
  have hf (i : Fin n) : ContMDiff IM IR ∞ (f i) := (H.hamiltonian i).1.comp contMDiff_subtype_val
  have hHam (i : Fin n) : IsHamiltonianVectorField Ω (f i) (V i) := by
    refine ⟨hf i,?_⟩
    intro x u
    have hD := mfderiv_comp x ((H.hamiltonian i).1.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0))
    have he : (show E→L[ℝ]ℝ from mfderiv IM IR (f i) x) =
        mfderiv IM IR (H.f i) x.val := by
      change _ = (mfderiv IM IR (H.f i) x.val).comp
          (show E→L[ℝ]E from mfderiv IM IM (Subtype.val : W→M) x) at hD
      rw [actualOpenInclusion_mfderiv_identity W x,ContinuousLinearMap.comp_id] at hD
      exact hD
    have hS := actualOpenInclusion_form_eval H.form.form W x ((H.field i).atPoint x.val) u
    exact hS.trans (((H.hamiltonian i).2 x.val u).trans
      (DFunLike.congr_fun he u).symm)
  refine ⟨Ω,f,V,hHam,?_⟩
  intro x i j
  have hi := actualJointHamiltonianVector_unique Ω (f i) x _ ((hHam i).2 x)
  have hj := actualJointHamiltonianVector_unique Ω (f j) x _ ((hHam j).2 x)
  unfold actualJointPoissonValue
  rw [←hi,←hj]
  have h := actualOpenInclusion_form_eval H.form.form W x ((H.field i).atPoint x.val) ((H.field j).atPoint x.val)
  change _ = 0
  refine h.trans ?_
  rw [H.field_original i x.val,H.field_original j x.val]
  exact H.involution x.val i j

theorem actualOpenRestriction_integralMap_eq (W : Opens M) (x₀ : W) :
    actualJointIntegralMap (H.actualOpenRestriction W x₀).f =
      actualJointIntegralMap H.f ∘ (Subtype.val : W→M) := rfl

theorem actualOpenRestriction_mfderiv_integralMap_eq (W : Opens M) (x₀ q : W) :
    (show E→L[ℝ](Fin n→ℝ) from mfderiv IM 𝓘(ℝ,Fin n→ℝ)
      (actualJointIntegralMap (H.actualOpenRestriction W x₀).f) q) =
      mfderiv IM 𝓘(ℝ,Fin n→ℝ) (actualJointIntegralMap H.f) q.val := by
  rw [H.actualOpenRestriction_integralMap_eq]
  have hF := actualJointIntegralMap_smooth H.f (fun i => (H.hamiltonian i).1)
  have hD := mfderiv_comp q (hF.mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiableAt (by simp : (∞:WithTop ℕ∞)≠0))
  change (show E→L[ℝ](Fin n→ℝ) from
      mfderiv IM 𝓘(ℝ,Fin n→ℝ) (actualJointIntegralMap H.f ∘ (Subtype.val : W→M)) q) =
    (mfderiv IM 𝓘(ℝ,Fin n→ℝ) (actualJointIntegralMap H.f) q.val).comp
      (show E→L[ℝ]E from mfderiv IM IM (Subtype.val : W→M) q) at hD
  rw [actualOpenInclusion_mfderiv_identity W q,ContinuousLinearMap.comp_id] at hD
  exact hD

end ActualJointHamiltonianData

#print axioms actualOpenRestrictedSymplecticForm
#print axioms actualOpenRestrictedSmoothField
#print axioms ActualJointHamiltonianData.actualOpenRestriction
#print axioms ActualJointHamiltonianData.actualOpenRestriction_mfderiv_integralMap_eq
end CannasHarness.Smooth.Ch18JointRegular
