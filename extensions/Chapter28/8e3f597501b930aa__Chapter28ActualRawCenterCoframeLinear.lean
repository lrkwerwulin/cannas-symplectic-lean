import CannasHarness.Chapter28ActualRawSliceAxisWeights
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
open scoped BigOperators
namespace CannasHarness.Chapter28ActualRawCenterCoframeLinear
open CannasHarness.Chapter28ActualRawSliceAxisWeights

variable {I J D Y:Type} [Fintype I] [DecidableEq I] [Fintype J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
local notation "W" => (I→ℂ)
local notation "Z" => ((D×Y)×W)

def actualRawAngleIn : D→ₗ[ℝ]Z :=
  (LinearMap.inl ℝ (D×Y) W).comp (LinearMap.inl ℝ D Y)

def actualRawFreeIn : Y→ₗ[ℝ]Z :=
  (LinearMap.inl ℝ (D×Y) W).comp (LinearMap.inr ℝ D Y)

def actualRawSliceIn : W→ₗ[ℝ]Z := LinearMap.inr ℝ (D×Y) W

/-- The actual center symplectic pairing readout on the true free
angular basis, with the sign used by the original Hamiltonian law. -/
def actualRawCenterFreeRead (b:Basis J ℝ D) (Ω:BilinForm ℝ Z) : Y→ₗ[ℝ](J→ℝ) :=
  LinearMap.pi (fun j↦(Ω (actualRawAngleIn (Y:=Y) (I:=I) (b j))).comp actualRawFreeIn)

/-- Nondegeneracy plus isotropy of the original orbit tangent and
the exact complex-axis orthogonality force surjectivity of this
literal free map. Equal dimensions then give the actual coframe,
not a dimension-selected linear equivalence unrelated to Ω. -/
theorem exists_actualRawCenterFreeCoframe
    (b:Basis J ℝ D) (Ω:BilinForm ℝ Z) (hAlt:Ω.IsAlt) (hN:Ω.Nondegenerate)
    (hAngular:∀u v:D,Ω (actualRawAngleIn u) (actualRawAngleIn v)=0)
    (hAxes:∀(i:I)(z:ℂ)(u:D),Ω (actualRawCenterAxis i z) (actualRawAngleIn u)=0)
    (hDim:finrank ℝ Y=Fintype.card J) :
    ∃ P:Y≃L[ℝ](J→ℝ),∀y:Y,∀j:J,P y j=Ω (actualRawAngleIn (b j)) (actualRawFreeIn y) := by
  classical
  let a : D→ₗ[ℝ]Z := actualRawAngleIn
  let r : Y→ₗ[ℝ]Z := actualRawFreeIn
  let s : W→ₗ[ℝ]Z := actualRawSliceIn
  let ev : Z→ₗ[ℝ]D := (LinearMap.fst ℝ D Y).comp (LinearMap.fst ℝ (D×Y) W)
  let f := actualRawCenterFreeRead b Ω
  have hO (u:D) (w:W) : Ω (a u) (s w)=0 := by
    have hw : w=∑i:I,(Pi.single i (w i):W) := by
      funext j
      simp only [Finset.sum_apply,Pi.single_apply]
      simp
    rw [hw,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hi : s (Pi.single i (w i))=actualRawCenterAxis i (w i) := rfl
    rw [hi]
    exact neg_eq_zero.mp ((hAlt.neg_eq (a u) (actualRawCenterAxis i (w i))).trans (hAxes i (w i) u))
  have hs : Surjective f := by
    intro z
    let k := b.constr ℝ z
    obtain ⟨v,hv⟩ := (Ω.toDual hN).surjective (-k.comp ev)
    refine ⟨v.1.2,funext fun j↦?_⟩
    let u := b j
    have hν : Ω v (a u)= -z j := by
      have h := congrArg (fun q:Module.Dual ℝ Z↦q (a u)) hv
      change Ω v (a u)= -k u at h
      rw [show k u=z j from b.constr_basis ℝ z j] at h
      exact h
    have hR : Ω (a u) v=z j := by
      have h := (hAlt.neg_eq (a u) v).trans hν
      exact neg_injective h
    have he : v=a v.1.1+r v.1.2+s v.2 := by
      apply Prod.ext
      · apply Prod.ext
        · change v.1.1=v.1.1+0+0; simp
        · change v.1.2=0+v.1.2+0; simp
      · change v.2=0+0+v.2; simp
    have hRead : Ω (a u) v=Ω (a u) (r v.1.2) := by
      calc
        Ω (a u) v=Ω (a u) (a v.1.1+r v.1.2+s v.2) := congrArg _ he
        _=Ω (a u) (r v.1.2) := by rw [map_add,map_add,hAngular,hO,zero_add,add_zero]
    exact hRead.symm.trans hR
  have hf : finrank ℝ Y=finrank ℝ (J→ℝ) := hDim.trans (Module.finrank_pi ℝ).symm
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf (f:=f)).mpr hs
  let P := (LinearEquiv.ofBijective f ⟨hi,hs⟩).toContinuousLinearEquiv
  exact ⟨P,fun _ _↦rfl⟩

#print axioms exists_actualRawCenterFreeCoframe
end CannasHarness.Chapter28ActualRawCenterCoframeLinear
