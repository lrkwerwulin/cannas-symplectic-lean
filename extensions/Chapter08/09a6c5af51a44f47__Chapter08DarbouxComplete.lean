import CannasHarness.Chapter08NativeLinearDarboux
import CannasHarness.Chapter08NativeConstantDarbouxChart
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08DarbouxComplete
open Ch13RawTwoFormPairing Ch08NativeLinearDarboux Ch08NativeConstantDarbouxChart
variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE"=>𝓘(ℝ,E)

/-- The actual inverse native differential transports the true
constant pullback equation back to the original symplectic tensor. -/
theorem inverse_constant_tensor (w : SymplecticForm E M) (A : TwoForm E)
    (r : PartialDiffeomorph IE IE E M ∞)
    (hPB:∀y∈r.source,Form.pullback (E := E) r w.form y=A)
    (x : M) (hx:x∈r.target) (u v : E) :
    Form.eval₂ w.form x u v=A ![mfderiv IE IE r.invFun x u,mfderiv IE IE r.invFun x v] := by
  let y:=r.invFun x
  let D : E→L[ℝ]E:=mfderiv IE IE r y
  let Di : E→L[ℝ]E:=mfderiv IE IE r.invFun x
  have hy:y∈r.source:=r.toPartialEquiv.map_target hx
  have hR:r y=x:=r.toPartialEquiv.right_inv hx
  have hDiff:r.toOpenPartialHomeomorph.MDifferentiable IE IE:=
    ⟨r.mdifferentiableOn (by simp),r.symm.mdifferentiableOn (by simp)⟩
  have hInv:D.comp Di=ContinuousLinearMap.id ℝ E:=hDiff.comp_symm_deriv hx
  have hTensor:=hPB y hy
  change ((fun q : M=>(show TwoForm E from w.form q)) (r y)).compContinuousLinearMap D=A at hTensor
  rw [hR] at hTensor
  have he:=congrArg (fun T : TwoForm E=>T ![Di u,Di v]) hTensor
  have hvec:(fun i : Fin 2=>D (![Di u,Di v] i))=![u,v]:=by
    funext i
    fin_cases i
    · exact congrArg (fun C:E→L[ℝ]E=>C u) hInv
    · exact congrArg (fun C:E→L[ℝ]E=>C v) hInv
  change (show TwoForm E from w.form x) (fun i : Fin 2=>D (![Di u,Di v] i))=A ![Di u,Di v] at he
  rw [hvec] at he
  exact he

/-- A constructed genuine global smooth affine change centers the
actual local Moser coordinate and standardizes its constant tensor. -/
def centeredLinear (L : E≃L[ℝ]E) (q : E) : E≃ₘ⟮IE,IE⟯E where
  toEquiv:={
    toFun:=fun x=>L (x-q)
    invFun:=fun y=>L.symm y+q
    left_inv:=by intro x;simp
    right_inv:=by intro y;simp }
  contMDiff_toFun:=(L.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
  contMDiff_invFun:=(L.symm.contDiff.add contDiff_const).contMDiff

omit [FiniteDimensional ℝ E] in
theorem centeredLinear_derivative (L : E≃L[ℝ]E) (q x : E) :
    (mfderiv IE IE (centeredLinear L q) x : E→L[ℝ]E)=L.toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv]
  exact ((L.toContinuousLinearMap.hasFDerivAt).comp x
    ((hasFDerivAt_id x).sub_const q)).fderiv

/-- Cannas ORIGINAL Theorem8.1 (Darboux). Actual native two-way smooth
centered coordinates with the literal standard sum dx_i wedge dy_i.
All coordinates, constant symplectic tensor, singleton relative-Moser
correction, genuine inverse, linear basis and normalization are built
from the ORIGINAL smooth symplectic form. Dimension zero is included;
no global Hausdorff, compactness, or countability premise is added. -/
theorem darboux_theorem_8_1 {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (DarbouxModel n) X] [IsManifold 𝓘(ℝ,DarbouxModel n) ∞ X]
    (w : SymplecticForm (DarbouxModel n) X) : darbouxStatement w := by
  intro p
  let E:=DarbouxModel n
  obtain ⟨A,hnd,r,hsrc,hcenter,hPB⟩:=actual_constant_chart w p
  obtain ⟨L,hL⟩:=actual_linear_darboux n A hnd
  let b:=centeredLinear L ((chartAt E p) p)
  let e:=r.symm.trans b.toPartialDiffeomorph
  have hpTarget:p∈r.target:=by
    have h:=r.toPartialEquiv.map_source hsrc
    rwa [hcenter] at h
  have heSource:p∈e.source:=⟨hpTarget,mem_univ _⟩
  have hInvCenter:r.invFun p=(chartAt E p) p:=by
    exact (congrArg r.invFun hcenter).symm.trans (r.toPartialEquiv.left_inv hsrc)
  have heCenter:e p=0:=by
    change L (r.invFun p-(chartAt E p) p)=0
    rw [hInvCenter,sub_self,L.map_zero]
  refine ⟨e.toOpenPartialHomeomorph,heSource,heCenter,e.contMDiffOn_toFun,e.contMDiffOn_invFun,?_⟩
  intro x hx u v
  change x∈r.target ∧ r.invFun x∈(univ:Set E) at hx
  have hd:(mfderiv 𝓘(ℝ,DarbouxModel n) 𝓘(ℝ,DarbouxModel n) e x : E→L[ℝ]E)=L.toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ,DarbouxModel n) 𝓘(ℝ,DarbouxModel n) r.invFun x):=by
    have h:=mfderiv_comp x (b.contMDiff.mdifferentiableAt (by simp))
      (r.symm.mdifferentiableAt (by simp) hx.1)
    rw [centeredLinear_derivative] at h
    exact h
  change Form.eval₂ w.form x u v=standardFormValue
    ((mfderiv 𝓘(ℝ,DarbouxModel n) 𝓘(ℝ,DarbouxModel n) e x : E→L[ℝ]E) u) ((mfderiv 𝓘(ℝ,DarbouxModel n) 𝓘(ℝ,DarbouxModel n) e x : E→L[ℝ]E) v)
  rw [hd]
  exact (inverse_constant_tensor w A r hPB x hx.1 u v).trans (hL _ _)

#print axioms inverse_constant_tensor
#print axioms centeredLinear_derivative
#print axioms darboux_theorem_8_1
end CannasHarness.Smooth.Ch08DarbouxComplete
