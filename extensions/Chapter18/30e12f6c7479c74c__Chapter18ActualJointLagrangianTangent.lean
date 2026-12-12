import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! §18.4, original sign: i_{X_f}ω=df. On the exact tangent fiber,
the inverse of the original nondegenerate form applied to the dual
of the actual joint derivative has range the true kernel. The actual
Hamiltonian vectors span it if the functions commute; no action,
chosen Lagrangian complement, or geometric orbit data are assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 4600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function ContinuousLinearMap
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

private def leftRepresented : Module.Dual ℝ E ≃ₗ[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap.trans
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).toLinearEquiv

/-- The linear map of left contraction formed from the actual original
two-form at the original point. -/
def pointSymplecticLeftDual (w : SymplecticForm E M) (p : M) :
    E →ₗ[ℝ] Module.Dual ℝ E :=
  leftRepresented.symm.toLinearMap.comp
    (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p).curryLeft.toLinearMap

theorem pointSymplecticLeftDual_eval (w : SymplecticForm E M) (p : M) (u v : E) :
    pointSymplecticLeftDual w p u v = Form.eval₂ w.form p u v := by
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p
  have h := congrArg (fun z : E [⋀^Fin 1]→L[ℝ] ℝ => z ![v])
    ((leftRepresented (E := E)).apply_symm_apply (W.curryLeft u))
  exact h

/-- Nondegeneracy and finite dimension prove honest pointwise
invertibility into the whole native dual. -/
def pointSymplecticLeftDualEquiv (w : SymplecticForm E M) (p : M) :
    E ≃ₗ[ℝ] Module.Dual ℝ E := by
  let L := pointSymplecticLeftDual w p
  have hi : Injective L := by
    intro u v huv
    apply sub_eq_zero.mp
    apply w.isSymplectic.2.2 p
    intro z
    have hz : L (u-v) = 0 := by rw [map_sub,huv,sub_self]
    exact (pointSymplecticLeftDual_eval w p (u-v) z).symm.trans
      (DFunLike.congr_fun hz z)
  exact L.linearEquivOfInjective hi (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm

/-- The actual Hamiltonian tangent vector of the named scalar function.
Inverting the genuine original form gives the same positive contraction
definition as §18.1, without a supplied model field. -/
def actualJointHamiltonianVector (w : SymplecticForm E M) (f : M → ℝ) (p : M) : E :=
  (pointSymplecticLeftDualEquiv w p).symm
    (mfderiv IM IR f p : E →L[ℝ] ℝ).toLinearMap

theorem actualJointHamiltonianVector_eval (w : SymplecticForm E M) (f : M → ℝ) (p : M) (v : E) :
    Form.eval₂ w.form p (actualJointHamiltonianVector (E := E) w f p) v = (mfderiv IM IR f p : E →L[ℝ] ℝ) v := by
  have h := (pointSymplecticLeftDualEquiv w p).apply_symm_apply
    (mfderiv IM IR f p : E →L[ℝ] ℝ).toLinearMap
  exact (pointSymplecticLeftDual_eval w p (actualJointHamiltonianVector (E := E) w f p) v).symm.trans
    (DFunLike.congr_fun h v)

theorem actualJointHamiltonianVector_unique (w : SymplecticForm E M) (f : M → ℝ) (p : M)
    (u : E) (hu : ∀ v : E, Form.eval₂ w.form p u v = (mfderiv IM IR f p : E →L[ℝ] ℝ) v) :
    u = actualJointHamiltonianVector (E := E) w f p := by
  let A := pointSymplecticLeftDualEquiv w p
  apply A.injective
  apply LinearMap.ext
  intro v
  have he : (pointSymplecticLeftDual w p u) v =
      (pointSymplecticLeftDual w p (actualJointHamiltonianVector (E := E) w f p)) v :=
    (pointSymplecticLeftDual_eval w p u v).trans ((hu v).trans
      ((actualJointHamiltonianVector_eval w f p v).symm.trans
        (pointSymplecticLeftDual_eval w p (actualJointHamiltonianVector (E := E) w f p) v).symm))
  exact he

/-- Original Definition 18.5 evaluated on the unique actual native
Hamiltonian directions, with the original contraction sign. -/
def actualJointPoissonValue (w : SymplecticForm E M) (f g : M → ℝ) (p : M) : ℝ :=
  Form.eval₂ w.form p (actualJointHamiltonianVector (E := E) w f p) (actualJointHamiltonianVector (E := E) w g p)

section coords
variable {n : ℕ}
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Y)

/-- The original ordered joint integral map (with the genuine standard
real finite product, linearly equivalent to EuclideanSpace). -/
def actualJointIntegralMap (f : Fin n → M → ℝ) : M → Y := fun p i => f i p

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualJointIntegralMap_smooth (f : Fin n → M → ℝ)
    (hf : ∀ i, ContMDiff IM IR ∞ (f i)) :
    ContMDiff IM IY ∞ (actualJointIntegralMap f) :=
  contMDiff_pi_space.mpr hf

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualJointIntegralMap_diffEval (f : Fin n → M → ℝ)
    (hf : ∀ i, ContMDiff IM IR ∞ (f i)) (p : M) (u : E) (i : Fin n) :
    ((mfderiv IM IY (actualJointIntegralMap f) p : E →L[ℝ] Y) u) i =
      (mfderiv IM IR (f i) p : E →L[ℝ] ℝ) u := by
  let l : Y →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hL : HasMFDerivAt IY IR l (actualJointIntegralMap f p) l := l.hasFDerivAt.hasMFDerivAt
  have hF := ((actualJointIntegralMap_smooth f hf).mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
  have hd := (hL.comp p hF).mfderiv
  exact (DFunLike.congr_fun hd u).symm

/-- At an original regular point, the actual tangent kernel is exactly
the span of the genuine Hamiltonian vectors, and the original form
vanishes on this entire kernel. The zero bracket is only needed at
the point under discussion. -/
theorem actualJointIntegral_kernel_span_isotropic (w : SymplecticForm E M)
    (f : Fin n → M → ℝ) (hf : ∀ i, ContMDiff IM IR ∞ (f i)) (p : M)
    (hDim : Module.finrank ℝ E = 2 * n)
    (hreg : Surjective (mfderiv IM IY (actualJointIntegralMap f) p))
    (hInvol : ∀ i j, actualJointPoissonValue w (f i) (f j) p = 0) :
    let D : E →L[ℝ] Y := mfderiv IM IY (actualJointIntegralMap f) p
    Submodule.span ℝ (range (fun i : Fin n => actualJointHamiltonianVector (E := E) w (f i) p)) = D.ker ∧
      ∀ (u v : E), D u = 0 → D v = 0 → Form.eval₂ w.form p u v = 0 := by
  let D : E →L[ℝ] Y := mfderiv IM IY (actualJointIntegralMap f) p
  let Cin := pointSymplecticLeftDualEquiv w p
  let B : Module.Dual ℝ Y →ₗ[ℝ] E := Cin.symm.toLinearMap.comp D.toLinearMap.dualMap
  let b := (Pi.basisFun ℝ (Fin n)).dualBasis
  have hB : Injective B := Cin.symm.injective.comp (LinearMap.dualMap_injective_of_surjective hreg)
  have hEq (a : Module.Dual ℝ Y) (z : E) :
      Form.eval₂ w.form p (B a) z = a (D z) := by
    have h := Cin.apply_symm_apply (D.toLinearMap.dualMap a)
    exact (pointSymplecticLeftDual_eval w p (B a) z).symm.trans (DFunLike.congr_fun h z)
  have hBasis (i : Fin n) : B (b i) = actualJointHamiltonianVector (E := E) w (f i) p := by
    apply actualJointHamiltonianVector_unique
    intro v
    rw [hEq]
    have hC : b i (D v) = (D v) i :=
      (Module.Basis.dualBasis_apply _ _ _).trans (Pi.basisFun_repr ℝ (Fin n) (D v) i)
    exact hC.trans (actualJointIntegralMap_diffEval f hf p v i)
  have hK : D.toLinearMap.comp B = 0 := by
    apply b.ext
    intro i
    change D (B (b i)) = 0
    rw [hBasis]
    funext j
    exact (actualJointIntegralMap_diffEval f hf p (actualJointHamiltonianVector (E := E) w (f i) p) j).trans
      ((actualJointHamiltonianVector_eval w (f j) p (actualJointHamiltonianVector (E := E) w (f i) p)).symm.trans
        (hInvol j i))
  have hSub : B.range ≤ D.ker := by
    rintro _ ⟨a,rfl⟩
    exact DFunLike.congr_fun hK a
  have hFD : Module.finrank ℝ Y = n := by simp
  have hBr : Module.finrank ℝ B.range = n :=
    (LinearEquiv.ofInjective B hB).finrank_eq.symm.trans
      ((Subspace.dual_finrank_eq (K := ℝ) (V := Y)).trans hFD)
  have hDr : Module.finrank ℝ D.ker = n := by
    have h := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
    rw [LinearMap.range_eq_top.mpr hreg,finrank_top,hFD,hDim,two_mul] at h
    exact Nat.add_left_cancel h
  have hR : B.range = D.ker := Submodule.eq_of_le_of_finrank_eq hSub (hBr.trans hDr.symm)
  have hFam : (fun i : Fin n => actualJointHamiltonianVector (E := E) w (f i) p) = B ∘ b :=
    funext (fun i => (hBasis i).symm)
  refine ⟨?_,?_⟩
  · rw [hFam,Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,hR]
  · intro u v hu hv
    have hc : u ∈ B.range := hR.symm ▸ hu
    obtain ⟨a,rfl⟩ := hc
    rw [hEq,hv,map_zero]

end coords

#print axioms pointSymplecticLeftDualEquiv
#print axioms actualJointHamiltonianVector_eval
#print axioms actualJointHamiltonianVector_unique
#print axioms actualJointIntegralMap_diffEval
#print axioms actualJointIntegral_kernel_span_isotropic
end CannasHarness.Smooth.Ch18JointRegular
