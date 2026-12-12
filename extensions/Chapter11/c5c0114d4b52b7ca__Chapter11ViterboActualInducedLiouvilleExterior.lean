import CannasHarness.Chapter10GrayNativeContactCoordinates
import CannasHarness.Chapter16LocalExteriorCalculus
import CannasHarness.Chapter27NativeSmoothClosedPullback
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! For the literal contact-type potential i_V ω, a conformally
symplectic derivative of V gives the native exterior derivative
ω, not an assumed identity for an unrelated contact covector.
The original embedded hypersurface receives the exact pullback. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 430000
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualInducedLiouvilleExterior
open Ch10GrayNativeContactCoordinates Ch16LocalExteriorCalculus Ch27NativePullback
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "IE" => 𝓘(ℝ,E)

def actualViterboNativeLiouvillePotential (J : E→L[ℝ]E) (V : E→E) : Form E E 1 :=
  fun x=>(unbundleOne (E:=E)).symm (innerSL ℝ (J (V x)))

theorem actual_viterbo_native_liouville_potential_eval
    (J : E→L[ℝ]E) (V : E→E) (x u : E) :
    Form.eval₁ (actualViterboNativeLiouvillePotential J V) x u=inner ℝ (J (V x)) u := by
  change (show Alt1 E from actualViterboNativeLiouvillePotential J V x) ![u]=_
  rw [←unbundleOne_apply (E:=E)]
  exact congrArg (fun v : Dual E=>v u) ((unbundleOne (E:=E)).apply_symm_apply _)

theorem actual_viterbo_native_liouville_potential_smooth
    (J : E→L[ℝ]E) (V : E→E) (hV : ContDiff ℝ ∞ V) :
    Form.IsSmooth (actualViterboNativeLiouvillePotential J V) := by
  let B : E→L[ℝ]Alt1 E :=
    (unbundleOne (E:=E)).symm.toContinuousLinearMap.comp ((innerSL ℝ).comp J)
  intro p
  rw [inChart_model]
  exact (B.contDiff.comp hV).contDiffOn

theorem actual_viterbo_orthogonal_complex_structure_inner_skew
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖) (u v : E) :
    inner ℝ (J u) v=-inner ℝ u (J v) := by
  let A : E→ₗᵢ[ℝ]E := ⟨J.toLinearMap,hJi⟩
  have h := A.inner_map_map (J u) v
  change inner ℝ (J (J u)) (J v)=inner ℝ (J u) v at h
  rw [hJ,inner_neg_left] at h
  exact h.symm

theorem actual_viterbo_native_liouville_exterior_is_original_twoform
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (V : E→E) (hV : ContDiff ℝ ∞ V) (x : E)
    (hConf : ∀u v,inner ℝ (J (fderiv ℝ V x u)) v+
      inner ℝ (J u) (fderiv ℝ V x v)=inner ℝ (J u) v) (u v : E) :
    Form.eval₂ (Form.exteriorDerivative (actualViterboNativeLiouvillePotential J V)) x u v=
      inner ℝ (J u) v := by
  let A : E→Alt1 E := actualViterboNativeLiouvillePotential J V
  let B : E→L[ℝ]Dual E := (innerSL ℝ).comp J
  let C : E→L[ℝ]Alt1 E := (unbundleOne (E:=E)).symm.toContinuousLinearMap.comp B
  have hCS : ContDiff ℝ ∞ (C∘V) := C.contDiff.comp hV
  have hA : DifferentiableAt ℝ (show E→Alt1 E from A) x := hCS.differentiable (by simp) x
  have hFn : (fun y=>unbundleOne (E:=E) (A y))=B∘V := by
    funext y
    change (unbundleOne (E:=E)) ((unbundleOne (E:=E)).symm (B (V y)))=B (V y)
    exact (unbundleOne (E:=E)).apply_symm_apply _
  have hD : fderiv ℝ (B∘V) x=B.comp (fderiv ℝ V x) :=
    (B.hasFDerivAt.comp x (hV.differentiable (by simp) x).hasFDerivAt).fderiv
  change Form.exteriorDerivative (show Form E E 1 from A) x ![u,v]=_
  rw [exteriorDerivative_model]
  change extDeriv A x ![u,v]=_
  rw [←dCoordinate_unbundleOne_eq_extDeriv A hA u v,hFn,dCoordinate,hD]
  change inner ℝ (J (fderiv ℝ V x u)) v-inner ℝ (J (fderiv ℝ V x v)) u=_
  rw [actual_viterbo_orthogonal_complex_structure_inner_skew J hJ hJi (fderiv ℝ V x v) u,
    real_inner_comm (J u) (fderiv ℝ V x v),sub_neg_eq_add]
  exact hConf u v

variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
  [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
local notation "IM" => 𝓘(ℝ,F)

theorem actual_viterbo_induced_contact_exterior_native_pullback
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (V : E→E) (hV : ContDiff ℝ ∞ V) (i : M→E) (hi : ContMDiff IM IE ∞ i)
    (p : M)
    (hConf : ∀u v,inner ℝ (J (fderiv ℝ V (i p) u)) v+
      inner ℝ (J u) (fderiv ℝ V (i p) v)=inner ℝ (J u) v) (u v : F) :
    Form.eval₂ (Form.exteriorDerivative (Form.pullback i (actualViterboNativeLiouvillePotential J V))) p u v=
      inner ℝ (J (mfderiv IM IE i p u)) (mfderiv IM IE i p v) := by
  let D : F→L[ℝ]E := mfderiv IM IE i p
  let A := actualViterboNativeLiouvillePotential J V
  have h := exteriorDerivative_pullback_onOpen i isOpen_univ hi.contMDiffOn A
    (actual_viterbo_native_liouville_potential_smooth J V hV) p (mem_univ p)
  change Form.exteriorDerivative (Form.pullback i A) p ![u,v]=_
  rw [h]
  change Form.exteriorDerivative A (i p) (fun k=>D (![u,v] k))=_
  have hu : (fun k : Fin 2=>D (![u,v] k))=![D u,D v] := by
    funext k
    fin_cases k <;> rfl
  rw [hu]
  exact actual_viterbo_native_liouville_exterior_is_original_twoform J hJ hJi V hV
    (i p) hConf (D u) (D v)

#print axioms actual_viterbo_native_liouville_potential_smooth
#print axioms actual_viterbo_native_liouville_exterior_is_original_twoform
#print axioms actual_viterbo_induced_contact_exterior_native_pullback
end CannasHarness.Smooth.Ch11ViterboActualInducedLiouvilleExterior
