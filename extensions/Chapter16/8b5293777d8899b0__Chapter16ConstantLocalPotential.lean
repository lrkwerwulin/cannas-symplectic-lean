import CannasHarness.Chapter16ConstantLevi
import CannasHarness.Chapter13RawTwoFormPairing

/-! Constructive genuine constant-coefficient subcase of Cannas16.5.
For an actual constant real(1,1)-form Ω and actual constant complex structure
A, the explicit quadratic ρ(x)=Ω(x,Ax) has the exact native potential Ω.
This is not arbitrary variable-coefficient local potential existence. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch16ConstantLocalPotential
open Ch16ConstantLevi Ch13RawTwoFormPairing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def metricBilin (A : E →L[ℝ] E) (W : E [⋀^Fin 2]→L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip A).comp (twoFormFlat W)

theorem metricBilin_apply (A : E →L[ℝ] E) (W : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    metricBilin A W u v = W ![u,A v] := twoFormFlat_apply W u (A v)

def quadraticPotential (A : E →L[ℝ] E) (W : E [⋀^Fin 2]→L[ℝ] ℝ) (x : E) : ℝ :=
  metricBilin A W x x

theorem quadraticPotential_formula (A : E →L[ℝ] E) (W : E [⋀^Fin 2]→L[ℝ] ℝ) (x : E) :
    quadraticPotential A W x = W ![x,A x] := metricBilin_apply A W x x

theorem quadraticPotential_smooth (A : E →L[ℝ] E) (W : E [⋀^Fin 2]→L[ℝ] ℝ) :
    ContDiff ℝ ∞ (quadraticPotential A W) := (metricBilin A W).contDiff.clm_apply contDiff_id

theorem metricBilin_symmetric (A : E →L[ℝ] E) (hA : ∀ v, A (A v) = -v)
    (W : E [⋀^Fin 2]→L[ℝ] ℝ) (hW : ∀ u v, W ![A u,A v] = W ![u,v]) (u v : E) :
    metricBilin A W u v = metricBilin A W v u := by
  have hn (a b : E) : W ![a,-b] = -W ![a,b] := by
    rw [← asBilinear_apply W a (-b),← asBilinear_apply W a b,map_neg]
  have h := hW u (A v)
  rw [hA,hn] at h
  rw [metricBilin_apply,metricBilin_apply]
  exact h.symm.trans (twoForm_swap W v (A u)).symm

/-- True native Hessian of the explicit potential, not a Hessian premise. -/
theorem quadraticPotential_hessian (A : E →L[ℝ] E) (hA : ∀ v, A (A v) = -v)
    (W : E [⋀^Fin 2]→L[ℝ] ℝ) (hW : ∀ u v, W ![A u,A v] = W ![u,v]) (x : E) :
    fderiv ℝ (fderiv ℝ (quadraticPotential A W)) x = (2 : ℝ) • metricBilin A W := by
  let B := metricBilin A W
  have hSym : B.flip = B := by
    ext u v
    exact metricBilin_symmetric A hA W hW v u
  have hd (x : E) : HasFDerivAt (quadraticPotential A W) ((2 : ℝ) • B x) x := by
    have h := B.hasFDerivAt.clm_apply (hasFDerivAt_id x)
    have heq : (B x).comp (ContinuousLinearMap.id ℝ E) + B.flip x = (2 : ℝ) • B x := by
      rw [hSym]
      ext v
      change B x v + B x v = 2 * B x v
      ring
    change HasFDerivAt (quadraticPotential A W) ((B x).comp (ContinuousLinearMap.id ℝ E) + B.flip x) x at h
    rw [heq] at h
    exact h
  have hD : fderiv ℝ (quadraticPotential A W) = fun x => (2 : ℝ) • B x := funext fun x => (hd x).fderiv
  rw [hD]
  change fderiv ℝ ((2 : ℝ) • B) x = (2 : ℝ) • B
  exact ((2 : ℝ) • B).fderiv

/-- Actual globally defined native potential on the constant model. No
positivity assumption; arbitrary constant real(1,1)-forms are included. -/
theorem constant_form_potential (A : E →L[ℝ] E) (hA : ∀ v, A (A v) = -v)
    (W : E [⋀^Fin 2]→L[ℝ] ℝ) (hW : ∀ u v, W ![A u,A v] = W ![u,v]) :
    potentialForm (constantJ A hA) (quadraticPotential A W) = (fun _ : E => W) := by
  funext x
  ext vs
  let u := vs 0
  let v := vs 1
  have hvs : vs = ![u,v] := by funext j; fin_cases j <;> rfl
  rw [hvs]
  change Form.eval₂ (potentialForm (constantJ A hA) (quadraticPotential A W)) x u v = W ![u,v]
  rw [potential_pair A hA _ x (quadraticPotential_smooth A W).contDiffAt,
    quadraticPotential_hessian A hA W hW]
  change (1/4 : ℝ) * (-(2 * metricBilin A W u (A v)) + 2 * metricBilin A W v (A u)) = W ![u,v]
  rw [metricBilin_apply,metricBilin_apply,hA,hA]
  have hn (a b : E) : W ![a,-b] = -W ![a,b] := by
    rw [← asBilinear_apply W a (-b),← asBilinear_apply W a b,map_neg]
  rw [hn,hn,twoForm_swap W v u]
  ring

/-- Exact original16.5 statement specialized ONLY to constant forms and
constant J on the actual normed model. No original numbered completion. -/
theorem constant_model_localKahlerPotentialStatement (A : E →L[ℝ] E)
    (hA : ∀ v, A (A v) = -v) (W : E [⋀^Fin 2]→L[ℝ] ℝ) :
    localKahlerPotentialStatement (constantJ A hA) (fun _ : E => W) := by
  intro _ _ _ hW p
  have hW' (u v : E) : W ![A u,A v] = W ![u,v] := hW 0 u v
  refine ⟨univ,isOpen_univ,mem_univ p,quadraticPotential A W,?_ ,?_⟩
  · exact (quadraticPotential_smooth A W).contDiffOn.contMDiffOn
  · intro q _
    exact (congrFun (constant_form_potential A hA W hW') q).symm

#print axioms quadraticPotential_smooth
#print axioms quadraticPotential_hessian
#print axioms constant_form_potential
#print axioms constant_model_localKahlerPotentialStatement
end CannasHarness.Smooth.Ch16ConstantLocalPotential
