import CannasHarness.Chapter28ActualCommonRealSelfAdjoint
import CannasHarness.Chapter28NativeHermitianCoreFromCompatible
import Mathlib.Algebra.Ring.Commute

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualUnitaryRealSelfAdjointParts
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28ActualCommonRealSelfAdjoint

variable {H E:Type} [CommGroup H] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same original compatible real pairing, as a bilinear form. -/
def actualCompatibleCoreBilin (P:NativeCompatibleHermitianData E) : BilinForm ℝ E :=
  P.B.comp LinearMap.id P.J

theorem actualCompatibleCoreBilin_apply (P:NativeCompatibleHermitianData E) (x y:E) :
    actualCompatibleCoreBilin P x y=P.B x (P.J y) := rfl

theorem actualCompatibleCoreBilin_J_skew (P:NativeCompatibleHermitianData E) (x y:E) :
    actualCompatibleCoreBilin P (P.J x) y= -actualCompatibleCoreBilin P x (P.J y) := by
  change P.B (P.J x) (P.J y)= -P.B x (P.J (P.J y))
  rw [nativeCompatible_J_preserves,P.square_neg,map_neg,neg_neg]

theorem actualCompatibleCoreBilin_preserves (P:NativeCompatibleHermitianData E)
    (R:E≃ₗ[ℝ]E) (hB:∀x y:E,P.B (R x) (R y)=P.B x y)
    (hJ:∀x:E,R (P.J x)=P.J (R x)) (x y:E) :
    actualCompatibleCoreBilin P (R x) (R y)=actualCompatibleCoreBilin P x y := by
  change P.B (R x) (P.J (R y))=P.B x (P.J y)
  rw [←hJ,hB]

/-- Twice the real and imaginary spectral parts of the actual
complex-linear unitary action, as real linear operators. The second
part is J times the difference inverse-minus-forward. -/
def actualUnitaryRealParts (P:NativeCompatibleHermitianData E) (R:H→*(E≃ₗ[ℝ]E)) :
    H⊕H → E→ₗ[ℝ]E
  | Sum.inl h => (R h).toLinearMap+(R h⁻¹).toLinearMap
  | Sum.inr h => P.J*((R h⁻¹).toLinearMap-(R h).toLinearMap)

theorem actualUnitaryRealParts_compose
    (P:NativeCompatibleHermitianData E) (R:H→*(E≃ₗ[ℝ]E))
    (hJ:∀(h:H)(x:E),R h (P.J x)=P.J (R h x)) :
    ∀i j:H⊕H,Commute (actualUnitaryRealParts P R i) (actualUnitaryRealParts P R j) := by
  let A (h:H) := (R h).toLinearMap
  have hA (h k:H) : Commute (A h) (A k) := by
    apply LinearMap.ext
    intro x
    change R h (R k x)=R k (R h x)
    calc
      _=R (h*k) x := by rw [map_mul];rfl
      _=R (k*h) x := by rw [mul_comm h k]
      _=R k (R h x) := by rw [map_mul];rfl
  have hAJ (h:H) : Commute (A h) P.J := LinearMap.ext (hJ h)
  intro i j
  cases i with
  | inl h =>
    cases j with
    | inl k =>
      exact ((hA h k).add_left (hA h⁻¹ k)).add_right ((hA h k⁻¹).add_left (hA h⁻¹ k⁻¹))
    | inr k =>
      exact ((hAJ h).add_left (hAJ h⁻¹)).mul_right
        (((hA h k⁻¹).add_left (hA h⁻¹ k⁻¹)).sub_right ((hA h k).add_left (hA h⁻¹ k)))
  | inr h =>
    cases j with
    | inl k =>
      exact (((hAJ k).symm).add_right (hAJ k⁻¹).symm).mul_left
        (((hA h⁻¹ k).add_right (hA h⁻¹ k⁻¹)).sub_left ((hA h k).add_right (hA h k⁻¹)))
    | inr k =>
      have h1 : Commute P.J (A k⁻¹-A k) := (hAJ k⁻¹).symm.sub_right (hAJ k).symm
      have h2 : Commute (A h⁻¹-A h) P.J := (hAJ h⁻¹).sub_left (hAJ h)
      have h3 : Commute (A h⁻¹-A h) (A k⁻¹-A k) :=
        ((hA h⁻¹ k⁻¹).sub_right (hA h⁻¹ k)).sub_left ((hA h k⁻¹).sub_right (hA h k))
      exact ((Commute.refl P.J).mul_right h1).mul_left (h2.mul_right h3)

/-- Both real operators are genuinely self-adjoint for the actual
positive compatible metric. The inverse unitary action supplies
the adjoint of the forward action. -/
theorem actualUnitaryRealParts_selfAdjoint
    (P:NativeCompatibleHermitianData E) (R:H→*(E≃ₗ[ℝ]E))
    (hB:∀(h:H)(x y:E),P.B (R h x) (R h y)=P.B x y)
    (hJ:∀(h:H)(x:E),R h (P.J x)=P.J (R h x))
    (i:H⊕H) (x y:E) :
    actualCompatibleCoreBilin P (actualUnitaryRealParts P R i x) y=
      actualCompatibleCoreBilin P x (actualUnitaryRealParts P R i y) := by
  let g := actualCompatibleCoreBilin P
  have hAdj (h:H) (v w:E) : g (R h v) w=g v (R h⁻¹ w) := by
    have hi : R h (R h⁻¹ w)=w := by
      rw [←LinearEquiv.mul_apply,←map_mul,mul_inv_cancel,map_one]
      rfl
    calc
      g (R h v) w=g (R h v) (R h (R h⁻¹ w)) := by rw [hi]
      _=g v (R h⁻¹ w) := actualCompatibleCoreBilin_preserves P (R h) (hB h) (hJ h) _ _
  cases i with
  | inl h =>
      change g (R h x+R h⁻¹ x) y=g x (R h y+R h⁻¹ y)
      simp only [map_add,LinearMap.add_apply,hAdj,inv_inv]
      exact add_comm _ _
  | inr h =>
      change g (P.J (R h⁻¹ x-R h x)) y=g x (P.J (R h⁻¹ y-R h y))
      have hSk (u v:E) : g (P.J u) v= -g u (P.J v) := actualCompatibleCoreBilin_J_skew P u v
      rw [hSk]
      simp only [map_sub,LinearMap.sub_apply,hAdj,inv_inv,hJ]
      ring

/-- The two true eigenvalue equations give an actual complex
eigenvector for each original unitary operator on the very same
real vector. Nothing is claimed about eigenvalues being distinct. -/
theorem actualUnitaryRealParts_complexEigenvector
    (P:NativeCompatibleHermitianData E) (R:H→*(E≃ₗ[ℝ]E))
    (v:E) (h:ActualCommonRealEigenvector (actualUnitaryRealParts P R) v) :
    letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
    ∀k:H,∃z:ℂ,R k v=z • v := by
  letI : Module ℂ E := nativeJComplexModule P.J P.square_neg
  intro k
  obtain ⟨a,ha⟩ := h (Sum.inl k)
  obtain ⟨b,hb⟩ := h (Sum.inr k)
  change R k v+R k⁻¹ v=a • v at ha
  change P.J (R k⁻¹ v-R k v)=b • v at hb
  have hh := congrArg P.J hb
  rw [P.square_neg,map_smul,neg_sub] at hh
  let z : ℂ := ⟨a/2,b/2⟩
  refine ⟨z,?_⟩
  rw [nativeJComplex_smul_formula]
  change R k v=(a/2) • v+(b/2) • P.J v
  have h2 : (2:ℝ) • R k v=a • v+b • P.J v := by
    rw [←ha,←hh,two_smul]
    abel
  have ha₂ : (1/2:ℝ)*a=a/2 := by ring
  have hb₂ : (1/2:ℝ)*b=b/2 := by ring
  calc
    R k v=(1/2:ℝ) • ((2:ℝ) • R k v) := by
      rw [smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul]
    _=(a/2) • v+(b/2) • P.J v := by rw [h2,smul_add,smul_smul,smul_smul,ha₂,hb₂]

#print axioms actualUnitaryRealParts_compose
#print axioms actualUnitaryRealParts_selfAdjoint
#print axioms actualUnitaryRealParts_complexEigenvector
end CannasHarness.Chapter28ActualUnitaryRealSelfAdjointParts
